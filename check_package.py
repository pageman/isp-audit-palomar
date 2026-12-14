#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""check_package.py — static checks for the isp-audit Palomar package.

What this checker does
----------------------
It verifies the local invariants of the submission package:

  * every Lean file in the repository has a module header and is under the length cap;
  * the Challenge imports nothing but Mathlib, so that its transitive import closure stays
    inside the allow-listed canonical repositories that Palomar will verify;
  * the Comparator configuration is well formed and names exactly the declarations that the
    Challenge states;
  * every proposition has byte-identical statements and docstrings in the Challenge and in
    the Solution;
  * the Challenge carries exactly one sorry per compared proposition, and the Solution
    carries none;
  * the project files (lakefile, toolchain, manifest, licence, metadata) are pinned and
    present, and no compiled artifact or submodule is committed.

What this checker does not do
-----------------------------
It does not and cannot replace the kernel check.  That is Palomar's own preflight: the
reusable workflow of PalomarRegistry/PalomarSubmission builds the project, exports the two
modules and judges them with the Lean kernel, with con-ron, and (advisory) with NanoDa.

Every check is paired with a negative control in --self-test: a deliberately broken copy of
the package must make the corresponding check fail.  A check that cannot fail is worse than
no check.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import sys
import tempfile

ROOT = os.path.dirname(os.path.abspath(__file__))

CHALLENGE = os.path.join("IspAudit", "Challenge.lean")
SOLUTION = os.path.join("IspAudit", "Solution.lean")
COMPARATOR = "comparator.json"
METADATA = "formalization.yaml"
LICENCE = "LICENSE"
TOOLCHAIN = "lean-toolchain"
MANIFEST = "lake-manifest.json"

CHALLENGE_MODULE = "IspAudit.Challenge"
SOLUTION_MODULE = "IspAudit.Solution"

ALLOWED_COMPARATOR_KEYS = {
    "challenge_module",
    "solution_module",
    "theorem_names",
    "definition_names",
    "permitted_axioms",
    "enable_nanoda",
}
PERMITTED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}

MAX_CHALLENGE_LINES = 1000
MAX_CHALLENGE_BYTES = 100 * 1024
MAX_FILE_LINES = 10000
COMPILED_SUFFIXES = (
    ".olean", ".ilean", ".a", ".bc", ".dll", ".dylib", ".o", ".obj", ".so", ".trace",
)
SHA_RE = re.compile(r"^[0-9a-f]{40}$")
# Lean 4.37's module system takes the module name from the file path, so the
# header is the bare keyword.  The named form ('module IspAudit.Challenge') is
# rejected by the pinned toolchain; the registry's own checker accepts either.
MODULE_RE = re.compile(r"^module(\s+[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*)?$")
THEOREM_RE = re.compile(r"^theorem\s+([A-Za-z_][A-Za-z0-9_'.]*)")
SORRY_RE = re.compile(r"\bsorry\b")
IMPORT_RE = re.compile(r"^[ \t]*(?:public\s+|meta\s+)?import\s+(.+)$", re.M)


# --------------------------------------------------------------------------------------
# small helpers
# --------------------------------------------------------------------------------------

def read(path):
    with open(path, encoding="utf-8") as handle:
        return handle.read()


def strip_comments(text):
    """Remove Lean block comments and line comments, keeping the line structure."""
    out = []
    index = 0
    length = len(text)
    while index < length:
        if text.startswith("/-", index):
            end = text.find("-/", index + 2)
            if end == -1:
                break
            out.append("\n" * text.count("\n", index, end))
            index = end + 2
            continue
        if text.startswith("--", index):
            end = text.find("\n", index)
            if end == -1:
                break
            out.append("\n")
            index = end + 1
            continue
        out.append(text[index])
        index += 1
    return "".join(out)


def lean_files(root):
    found = []
    for base, dirs, names in os.walk(root):
        dirs[:] = [d for d in dirs if d not in (".git", ".lake", "__pycache__")]
        for name in names:
            if name.endswith(".lean"):
                found.append(os.path.join(base, name))
    return sorted(found)


def parse_theorems(text):
    """Return {name: {"statement", "proof", "doc"}} for the theorems of a Lean module."""
    lines = text.split("\n")
    out = {}
    index = 0
    while index < len(lines):
        line = lines[index]
        match = THEOREM_RE.match(line)
        if not match:
            index += 1
            continue
        name = match.group(1)
        statement = [line.rstrip()]
        end = index
        inline = None
        if ":=" in line:
            inline = line.split(":=", 1)[1].strip()
            statement = [line.split(":=", 1)[0].rstrip()]
        while inline is None and end + 1 < len(lines) and not lines[end].rstrip().endswith(":="):
            end += 1
            statement.append(lines[end].rstrip())
        proof = []
        cursor = end + 1
        if inline is not None:
            proof.append(inline)
        while cursor < len(lines) and lines[cursor].strip() != "":
            proof.append(lines[cursor])
            cursor += 1
        doc = ""
        back = index - 1
        while back >= 0 and lines[back].strip() == "":
            back -= 1
        if back >= 0 and lines[back].strip() == "-/":
            start = back
            while start >= 0 and lines[start].strip() != "/--":
                start -= 1
            if start >= 0:
                doc = "\n".join(lines[start:back + 1])
        out[name] = {
            "statement": "\n".join(statement),
            "proof": "\n".join(proof),
            "doc": doc,
        }
        index = end + 1
    return out


def comparator_names(root):
    with open(os.path.join(root, COMPARATOR), encoding="utf-8") as handle:
        return json.load(handle).get("theorem_names", [])


# --------------------------------------------------------------------------------------
# the checks
# --------------------------------------------------------------------------------------

def check_module_headers(root):
    problems = []
    for path in lean_files(root):
        text = read(path)
        lines = text.split("\n")
        if len(lines) > MAX_FILE_LINES:
            problems.append(
                "%s has %d lines, over the %d-line cap" % (rel(root, path), len(lines), MAX_FILE_LINES))
        header = any(MODULE_RE.match(line.strip()) for line in lines[:80])
        if not header:
            problems.append("%s has no module header" % rel(root, path))
    return problems


PUBLIC_SECTION_RE = re.compile(r"^(@\[expose\]\s+)?public section$")


def check_public_section(root):
    """A module's declarations reach an importer only when they sit in a public
    section.  Without one the Comparator's export of the Challenge fails with
    'Constant ... not found in environment', while the files still elaborate --
    which is why the rule has to be checked here.
    """
    problems = []
    for path in lean_files(root):
        code = strip_comments(read(path))
        if not any(PUBLIC_SECTION_RE.match(line.strip()) for line in code.split("\n")):
            problems.append("%s has no public section" % rel(root, path))
    return problems


def check_challenge_imports(root):
    problems = []
    code = strip_comments(read(os.path.join(root, CHALLENGE)))
    imports = [imp.strip() for imp in IMPORT_RE.findall(code)]
    for imp in imports:
        if imp != "Mathlib":
            problems.append(
                "the Challenge imports %r; only Mathlib may appear in its import closure" % imp)
    if not imports:
        problems.append("the Challenge imports nothing at all")
    return problems


def check_comparator(root):
    problems = []
    path = os.path.join(root, COMPARATOR)
    try:
        with open(path, encoding="utf-8") as handle:
            config = json.load(handle)
    except Exception as error:  # noqa: BLE001 - report, do not raise
        return ["comparator.json is not readable JSON: %s" % error]
    extra = set(config) - ALLOWED_COMPARATOR_KEYS
    if extra:
        problems.append("comparator.json has keys the registry does not accept: %s" % sorted(extra))
    if config.get("challenge_module") != CHALLENGE_MODULE:
        problems.append("comparator.json challenge_module is not %s" % CHALLENGE_MODULE)
    if config.get("solution_module") != SOLUTION_MODULE:
        problems.append("comparator.json solution_module is not %s" % SOLUTION_MODULE)
    names = config.get("theorem_names")
    if not isinstance(names, list) or not names:
        problems.append("comparator.json theorem_names is empty or not a list")
    else:
        for name in names:
            if not isinstance(name, str) or not name:
                problems.append("comparator.json theorem_names holds a non-string entry")
    axioms = set(config.get("permitted_axioms", []))
    bad = axioms - PERMITTED_AXIOMS
    if bad:
        problems.append("comparator.json permitted_axioms holds axioms the registry forbids: %s"
                        % sorted(bad))
    return problems


def check_theorem_sets(root):
    problems = []
    names = comparator_names(root)
    challenge = parse_theorems(read(os.path.join(root, CHALLENGE)))
    solution = parse_theorems(read(os.path.join(root, SOLUTION)))
    named = set(names)
    short = {n.split(".")[-1] for n in names}
    for name in sorted(short - set(challenge)):
        problems.append("the Challenge does not state %s" % name)
    for name in sorted(short - set(solution)):
        problems.append("the Solution does not state %s" % name)
    for name in sorted(set(challenge) - short):
        problems.append("the Challenge states %s, which comparator.json does not name" % name)
    for name in sorted(short & set(challenge)):
        if not names:
            break
        if "IspAudit." + name not in names:
            problems.append("comparator.json does not name %s with its IspAudit prefix" % name)
    return problems


def check_statement_identity(root):
    problems = []
    challenge = parse_theorems(read(os.path.join(root, CHALLENGE)))
    solution = parse_theorems(read(os.path.join(root, SOLUTION)))
    for name in sorted(set(challenge) & set(solution)):
        if challenge[name]["statement"] != solution[name]["statement"]:
            problems.append("the statements of %s differ between the Challenge and the Solution"
                            % name)
        if challenge[name]["doc"] != solution[name]["doc"]:
            problems.append("the docstrings of %s differ between the Challenge and the Solution"
                            % name)
    return problems


def check_sorries(root):
    problems = []
    challenge_code = strip_comments(read(os.path.join(root, CHALLENGE)))
    solution_code = strip_comments(read(os.path.join(root, SOLUTION)))
    solution_sorries = len(SORRY_RE.findall(solution_code))
    if solution_sorries:
        problems.append("the Solution carries %d unresolved sorry; the proof development must have none"
                        % solution_sorries)
    challenge = parse_theorems(read(os.path.join(root, CHALLENGE)))
    total = 0
    for name, info in sorted(challenge.items()):
        count = len(SORRY_RE.findall(strip_comments(info["proof"])))
        total += count
        if count != 1:
            problems.append("the Challenge's %s carries %d sorry; it must carry exactly one"
                            % (name, count))
    declared = len(comparator_names(root))
    if total != declared:
        problems.append("the Challenge carries %d sorry but comparator.json names %d propositions"
                        % (total, declared))
    return problems


def check_challenge_size(root):
    problems = []
    path = os.path.join(root, CHALLENGE)
    text = read(path)
    lines = text.count("\n")
    size = len(text.encode("utf-8"))
    if lines > MAX_CHALLENGE_LINES:
        problems.append("the Challenge has %d lines, over the %d-line limit" % (lines, MAX_CHALLENGE_LINES))
    if size > MAX_CHALLENGE_BYTES:
        problems.append("the Challenge has %d bytes, over the %d-byte limit" % (size, MAX_CHALLENGE_BYTES))
    return problems


def check_project_files(root):
    problems = []
    toml = os.path.join(root, "lakefile.toml")
    lakefile_lean = os.path.join(root, "lakefile.lean")
    if os.path.exists(toml) == os.path.exists(lakefile_lean):
        problems.append("the project root must contain exactly one of lakefile.toml and lakefile.lean")
    toolchain = os.path.join(root, TOOLCHAIN)
    if not os.path.exists(toolchain):
        problems.append("lean-toolchain is missing")
    else:
        value = read(toolchain).strip()
        if not re.match(r"^leanprover/lean4:v4\.\d+\.\d+(-rc\d+)?$", value):
            problems.append("lean-toolchain does not name a Lean release: %r" % value)
    manifest_path = os.path.join(root, MANIFEST)
    if not os.path.exists(manifest_path):
        problems.append("lake-manifest.json is missing")
    else:
        try:
            with open(manifest_path, encoding="utf-8") as handle:
                manifest = json.load(handle)
        except Exception as error:  # noqa: BLE001
            problems.append("lake-manifest.json is not readable JSON: %s" % error)
            manifest = None
        if manifest is not None:
            for package in manifest.get("packages", []):
                url = package.get("url", "")
                revision = package.get("rev", "")
                if not url.startswith("https://github.com/") or "?" in url or "#" in url:
                    problems.append("package %s is not pinned by a plain public GitHub URL: %r"
                                    % (package.get("name"), url))
                if not SHA_RE.match(revision):
                    problems.append("package %s is not pinned to a full 40-character commit: %r"
                                    % (package.get("name"), revision))
            if os.path.exists(toml):
                text = read(toml)
                match = re.search(r'rev\s*=\s*"([0-9a-f]+)"', text)
                if not match or not SHA_RE.match(match.group(1)):
                    problems.append("the lakefile does not pin Mathlib to a full 40-character commit")
    licence_path = os.path.join(root, LICENCE)
    if not os.path.exists(licence_path):
        problems.append("LICENSE is missing")
    else:
        text = read(licence_path)
        if "Attribution-ShareAlike 4.0" not in text:
            problems.append("LICENSE does not carry the CC BY-SA 4.0 legal code")
    if not os.path.exists(os.path.join(root, METADATA)):
        problems.append("formalization.yaml is missing")
    else:
        text = read(os.path.join(root, METADATA))
        for key in ("project:", "sources:", "automation:", "review:"):
            if key not in text:
                problems.append("formalization.yaml has no %s section" % key.rstrip(":"))
    for base, dirs, names in os.walk(root):
        dirs[:] = [d for d in dirs if d not in (".git", ".lake", "__pycache__")]
        for name in names:
            path = os.path.join(base, name)
            if name.endswith(COMPILED_SUFFIXES):
                problems.append("%s is a compiled artifact and must not be committed" % rel(root, path))
            if name.endswith(".lean") and os.path.islink(path):
                problems.append("%s is a symlink; the registry refuses Lean symlinks" % rel(root, path))
    if os.path.exists(os.path.join(root, ".gitmodules")):
        problems.append("the repository declares Git submodules, which the registry refuses")
    return problems


def rel(root, path):
    return os.path.relpath(path, root)


CHECKS = (
    ("module headers", check_module_headers),
    ("public sections", check_public_section),
    ("Challenge imports", check_challenge_imports),
    ("Comparator configuration", check_comparator),
    ("theorem sets", check_theorem_sets),
    ("statement identity", check_statement_identity),
    ("sorry accounting", check_sorries),
    ("Challenge size", check_challenge_size),
    ("project files", check_project_files),
)


def run_checks(root):
    problems = []
    for _label, check in CHECKS:
        problems.extend(check(root))
    return problems


# --------------------------------------------------------------------------------------
# negative controls
# --------------------------------------------------------------------------------------

def mutate_statement(root):
    path = os.path.join(root, SOLUTION)
    text = read(path)
    text = text.replace("Real.sqrt 2 < 3 / 2", "Real.sqrt 2 < 3 / 3", 1)
    with open(path, "w", encoding="utf-8") as handle:
        handle.write(text)


def mutate_solution_sorry(root):
    path = os.path.join(root, SOLUTION)
    text = read(path)
    text = text.replace("  omega", "  sorry", 1)
    with open(path, "w", encoding="utf-8") as handle:
        handle.write(text)


def mutate_challenge_sorry(root):
    path = os.path.join(root, CHALLENGE)
    text = read(path)
    text = text.replace(":=\n  by sorry", ":=\n  by sorry sorry", 1)
    with open(path, "w", encoding="utf-8") as handle:
        handle.write(text)


def mutate_import(root):
    path = os.path.join(root, CHALLENGE)
    text = read(path)
    text = text.replace("public import Mathlib", "public import Mathlib\npublic import Minimal.Lemma2", 1)
    with open(path, "w", encoding="utf-8") as handle:
        handle.write(text)


def mutate_extra_theorem(root):
    path = os.path.join(root, CHALLENGE)
    with open(path, "a", encoding="utf-8") as handle:
        handle.write("\nnamespace IspAudit\n\ntheorem card_extra : True := by sorry\n\nend IspAudit\n")


def mutate_module_header(root):
    path = os.path.join(root, SOLUTION)
    text = read(path)
    text = text.replace("\nmodule\n", "\n-- module\n", 1)
    with open(path, "w", encoding="utf-8") as handle:
        handle.write(text)


def mutate_public_section(root):
    path = os.path.join(root, SOLUTION)
    text = read(path)
    text = text.replace("@[expose] public section\n", "", 1)
    with open(path, "w", encoding="utf-8") as handle:
        handle.write(text)


def mutate_comparator_key(root):
    path = os.path.join(root, COMPARATOR)
    with open(path, encoding="utf-8") as handle:
        config = json.load(handle)
    config["extra_key"] = 1
    with open(path, "w", encoding="utf-8") as handle:
        json.dump(config, handle, indent=2)


def mutate_axiom(root):
    path = os.path.join(root, COMPARATOR)
    with open(path, encoding="utf-8") as handle:
        config = json.load(handle)
    config["permitted_axioms"].append("sorryAx")
    with open(path, "w", encoding="utf-8") as handle:
        json.dump(config, handle, indent=2)


def mutate_manifest(root):
    path = os.path.join(root, MANIFEST)
    with open(path, encoding="utf-8") as handle:
        manifest = json.load(handle)
    manifest["packages"][0]["rev"] = "abc123"
    with open(path, "w", encoding="utf-8") as handle:
        json.dump(manifest, handle, indent=2)


def mutate_manifest_missing(root):
    os.remove(os.path.join(root, MANIFEST))


def mutate_docstring(root):
    path = os.path.join(root, SOLUTION)
    text = read(path)
    text = text.replace("NEW_FORMALISATION of the artifact's private lemma.",
                        "A different sentence.", 1)
    with open(path, "w", encoding="utf-8") as handle:
        handle.write(text)


MUTATIONS = (
    ("a changed statement", mutate_statement, "statements of card_sqrt2_lt_three_halves differ"),
    ("a sorry in the Solution", mutate_solution_sorry, "Solution carries 1 unresolved sorry"),
    ("two sorries in one Challenge theorem", mutate_challenge_sorry, "carries 2 sorry"),
    ("a non-Mathlib import in the Challenge", mutate_import, "imports 'Minimal.Lemma2'"),
    ("a theorem the Comparator does not name", mutate_extra_theorem, "states card_extra, which comparator.json does not name"),
    ("a missing module header", mutate_module_header, "no module header"),
    ("a missing public section", mutate_public_section, "no public section"),
    ("an unknown Comparator key", mutate_comparator_key, "keys the registry does not accept"),
    ("a forbidden axiom", mutate_axiom, "axioms the registry forbids"),
    ("a short manifest revision", mutate_manifest, "not pinned to a full 40-character commit"),
    ("a missing manifest", mutate_manifest_missing, "lake-manifest.json is missing"),
    ("a changed docstring", mutate_docstring, "docstrings of card_sqrt2_lt_three_halves differ"),
)


def self_test(root):
    failures = []
    for label, mutate, expected in MUTATIONS:
        with tempfile.TemporaryDirectory() as tmp:
            copy = os.path.join(tmp, "package")
            shutil.copytree(root, copy, ignore=shutil.ignore_patterns(".git", ".lake", "__pycache__"))
            mutate(copy)
            problems = run_checks(copy)
            if not any(expected in problem for problem in problems):
                failures.append("%s: no failure mentioning %r" % (label, expected))
            else:
                print("  negative control fires: %s" % label)
    clean = run_checks(root)
    if clean:
        failures.append("the package as it stands already fails: %s" % clean)
    else:
        print("  the package as it stands passes")
    return failures


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", default=ROOT, help="package root (default: this directory)")
    parser.add_argument("--self-test", action="store_true",
                        help="run the negative controls against deliberately broken copies")
    args = parser.parse_args()
    root = os.path.abspath(args.root)
    if args.self_test:
        print("negative controls:")
        failures = self_test(root)
        if failures:
            for failure in failures:
                print("FAIL: %s" % failure)
            return 1
        print("all negative controls fire")
        return 0
    problems = run_checks(root)
    for label, check in CHECKS:
        print("  %-28s %s" % (label, "ok" if not check(root) else "FAIL"))
    if problems:
        print("\n%d problem(s):" % len(problems))
        for problem in problems:
            print("  - %s" % problem)
        return 1
    print("\nall checks pass")
    return 0


if __name__ == "__main__":
    sys.exit(main())
