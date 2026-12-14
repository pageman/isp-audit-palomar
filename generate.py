#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Generate the Palomar Challenge/Solution pair and its Comparator configuration.

Both Lean files are emitted from this single table of propositions, so the statements and
docstrings are byte-identical by construction.  The Challenge keeps `sorry` in place of each
proof; the Solution carries the proof carried over from the audit bundle's cards.
"""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))

# --------------------------------------------------------------------------------------
# The propositions.  Each entry is (name, docstring, binders-and-type, proof).
# The statement text is copied verbatim from the audit bundle's cards:
#   cards/Card_D1_1.lean, cards/Card_D3_1.lean, cards/Card_D5_1.lean
# at commit f7e79f99c4ebd8bb3c9589c522440ce8e6b5d439 of
# https://github.com/pageman/formalization-audit-isp
# --------------------------------------------------------------------------------------

PROPS = [
    (
        "card_sqrt2_lt_three_halves",
        "`√2 < 3/2`, i.e. `2√2 < 3`.\n\n"
        "The numerical fact on which §5 of the audited paper rests.  The audited artifact proves the "
        "same bound as a private lemma; here it is stated on its own, so that the numerical leaf can "
        "be checked without taking the artifact on trust.\n\n"
        "NEW_FORMALISATION of the artifact's private lemma.",
        " : Real.sqrt 2 < 3 / 2",
        [
            "  rw [show (3 / 2 : ℝ) = Real.sqrt ((3 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]",
            "  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)",
        ],
    ),
    (
        "card_reach_margin",
        "§5 of the audited paper, *Fibers*: the inequality `7/8 − √2/4 > ½` that the Reach "
        "hypothesis needs, with slack `(3 − 2√2)/8 ≈ 0.0214`.\n\n"
        "Equivalently `2√2 < 3`, so this is the paper's own numerical leaf, verified.",
        " : (7 / 8 : ℝ) - Real.sqrt 2 / 4 > 1 / 2",
        [
            "  have h := card_sqrt2_lt_three_halves",
            "  nlinarith",
        ],
    ),
    (
        "card_reach_margin_stable",
        "*Stability of the Fibers step.*  If the projection-error constant is `ε` instead of the "
        "paper's `1/8`, the Reach hypothesis `‖V⁻ₙVˢv‖ > ½` still holds whenever "
        "`ε·(1 + 2√2) < ½`.\n\n"
        "This is the derivation: `‖a‖ ≥ 1 − ε`; the Chebyshev threshold is `θ = 2ε`, so that at "
        "most a quarter of the sign strings are bad; for a good `s`, `‖V⁻ₙVˢv‖ ≥ ‖a‖ − √2·‖Vˢv − a‖ "
        "> 1 − ε − 2√2·ε`.\n\n"
        "NEW_FORMALISATION: the paper states the case `ε = 1/8` only.",
        " (ε : ℝ) (hcond : ε * (1 + 2 * Real.sqrt 2) < 1 / 2) :\n"
        "    1 - ε - 2 * Real.sqrt 2 * ε > 1 / 2",
        [
            "  nlinarith",
        ],
    ),
    (
        "card_reach_margin_exact",
        "*The range is exact.*  The condition of the previous proposition is not merely sufficient: "
        "it is equivalent to the conclusion of the Fibers step.\n\n"
        "The admissible range of the constant is therefore exactly `ε < 1/(2 + 4√2) ≈ 0.130612`, and "
        "the paper's `ε = 1/8` sits at about 96% of that boundary (relative slack ≈ 4.5%).\n\n"
        "NEW_FORMALISATION.",
        " (ε : ℝ) :\n"
        "    (1 - ε - 2 * Real.sqrt 2 * ε > 1 / 2) ↔ (ε * (1 + 2 * Real.sqrt 2) < 1 / 2)",
        [
            "  constructor",
            "  · intro h",
            "    nlinarith",
            "  · intro h",
            "    nlinarith",
        ],
    ),
    (
        "card_paper_epsilon_ok",
        "The paper's own constant `ε = 1/8` satisfies the condition of the Fibers step, so the "
        "audited paper's numerical leaf is certified, and the slack is quantified by the previous "
        "proposition.",
        " : (1 / 8 : ℝ) * (1 + 2 * Real.sqrt 2) < 1 / 2",
        [
            "  have h := card_sqrt2_lt_three_halves",
            "  nlinarith",
        ],
    ),
    (
        "card_reach_needs_two_q_le_d",
        "The inequality the audited paper's *proof* of Reach needs, written in the audited "
        "artifact's indexing.\n\n"
        "The paper's proof uses `Q − d² ≥ d² + d` with `Q = d·D`, i.e. `D ≥ 2d + 1`.  In the "
        "artifact's indexing (the paper's `d` is the artifact's `q`; the paper's `D` is the "
        "artifact's `d + 1`; the new block has dimension `Q = q·(d+1)`) this reads\n\n"
        "    `q·(d+1) − q² ≥ q² + q`   ⟺   `2q ≤ d`,\n\n"
        "which is exactly the bound the artifact's Lemma 3.1 supplies.\n\n"
        "NEW_FORMALISATION: the paper states only `D ≥ 3`, and the artifact's statement of its "
        "Lemma 3.2 announces only `2 ≤ d`.",
        " (q d : ℝ) (hq : 0 < q) :\n"
        "    ((q : ℝ) * ((d : ℝ) + 1) - (q : ℝ) ^ 2 ≥ (q : ℝ) ^ 2 + (q : ℝ)) ↔ (2 * (q : ℝ) ≤ (d : ℝ))",
        [
            "  constructor",
            "  · intro h",
            "    nlinarith",
            "  · intro h",
            "    have hb : (0 : ℝ) ≤ (d : ℝ) - 2 * (q : ℝ) := by linarith",
            "    have h' : (0 : ℝ) ≤ (q : ℝ) * ((d : ℝ) - 2 * (q : ℝ)) := mul_nonneg (le_of_lt hq) hb",
            "    nlinarith",
        ],
    ),
    (
        "card_control_lemma32_statement_is_insufficient",
        "Negative control: the audited artifact's *statement* of its Lemma 3.2 — which announces "
        "only `2 ≤ d`, that is, the paper's `D ≥ 3` — does not license the paper's proof of "
        "Reach.\n\n"
        "The proof-critical inequality fails for `q = 3, d = 2`, so the statement really is weaker "
        "than the proof needs, and the remark is not cosmetic.\n\n"
        "NEW_FORMALISATION.",
        " : ¬ (∀ q d : ℝ, 0 < q → 2 ≤ d →\n"
        "        ((q : ℝ) * ((d : ℝ) + 1) - (q : ℝ) ^ 2 ≥ (q : ℝ) ^ 2 + (q : ℝ)))",
        [
            "  intro h",
            "  have hcontra := h 3 2 (by norm_num) (by norm_num)",
            "  norm_num at hcontra",
        ],
    ),
    (
        "card_lemma31_bound_in_paper_indexing",
        "The artifact's `2q ≤ d` is exactly the paper's `D ≥ 2d + 1` once the two indexing "
        "conventions are translated (`d` = paper's `d` = artifact's `q`; `D` = artifact's `d + 1`).\n\n"
        "NEW_FORMALISATION.",
        " (q : ℕ) (d : ℕ) (hd : 2 * q ≤ d) :\n"
        "    2 * q + 1 ≤ d + 1",
        [
            "  omega",
        ],
    ),
    (
        "card_control_2delta_is_not_delta",
        "Negative control: the audited artifact's Limit step yields `µ/4 ≤ 2δ_N` where the audited "
        "paper has `µ/4 ≤ δ_N`.\n\n"
        "The factor 2 is real — the stronger bound does not follow — although it is harmless for the "
        "contradiction, because `µ/4 ≤ 2δ_N` still forces `δ_N ≥ µ/8` and `δ_N → 0`.\n\n"
        "NEW_FORMALISATION.",
        " : ¬ (∀ (μ δ : ℝ), 0 < μ → μ / 4 ≤ 2 * δ → μ / 4 ≤ δ)",
        [
            "  intro h",
            "  have hcontra := h (1 : ℝ) (1 / 5) (by norm_num) (by norm_num)",
            "  norm_num at hcontra",
        ],
    ),
    (
        "card_control_approximate_does_not_force_exact",
        "Negative control: an *approximate* identity does not entail an *exact* one.\n\n"
        "There is an operator on a one-dimensional space which satisfies the analogue of the "
        "compression estimate `‖Tpaper v − Tn v‖ ≤ 2 τ ‖v‖` and fails the identity, so the gap "
        "between the audited paper's operator (pinned by an exact identity on the dense union) and "
        "the audited artifact's operator (pinned only up to `2τₙ₊₁‖v‖`) is real, and the transfer "
        "step is not a tautology.\n\n"
        "The statement is over `ℝ` rather than `ℂ` because the interface estimate is field-agnostic; "
        "the point is logical.\n\n"
        "NEW_FORMALISATION.",
        " : ∃ (Tpaper : ℝ →L[ℝ] ℝ) (Tn : ℝ →L[ℝ] ℝ) (τ : ℝ),\n"
        "      (∀ (v : ℝ), ‖Tpaper v - Tn v‖ ≤ 2 * τ * ‖v‖) ∧\n"
        "      ¬ (∀ (v : ℝ), Tpaper v = Tn v)",
        [
            "  have hest : ∀ (v : ℝ),",
            "      ‖((3 : ℝ) • ContinuousLinearMap.id ℝ ℝ) v - (ContinuousLinearMap.id ℝ ℝ) v‖",
            "        ≤ 2 * (1 : ℝ) * ‖v‖ := by",
            "    intro v",
            "    have h2 : ‖3 * v - v‖ = 2 * ‖v‖ := by",
            "      have heq : 3 * v - v = 2 * v := by ring",
            "      rw [heq, norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]",
            "    rw [show ((3 : ℝ) • ContinuousLinearMap.id ℝ ℝ) v = 3 * v by simp [smul_apply],",
            "      show (ContinuousLinearMap.id ℝ ℝ) v = v by rfl, h2]",
            "    linarith",
            "  have hne : ¬ (∀ (v : ℝ), ((3 : ℝ) • ContinuousLinearMap.id ℝ ℝ) v",
            "      = (ContinuousLinearMap.id ℝ ℝ) v) := by",
            "    intro h",
            "    have hcontra := h 1",
            "    simp [smul_apply] at hcontra",
            "  exact ⟨(3 : ℝ) • ContinuousLinearMap.id ℝ ℝ, ContinuousLinearMap.id ℝ ℝ, (1 : ℝ), hest, hne⟩",
        ],
    ),
]

HEADER_CHALLENGE = """/- IspAudit/Challenge.lean — the audited propositions, stated for the Palomar Comparator.

   Every declaration here is a proposition of the audit bundle
   (https://github.com/pageman/formalization-audit-isp, `cards/Card_D1_1.lean`,
   `cards/Card_D3_1.lean`, `cards/Card_D5_1.lean`, at commit
   f7e79f99c4ebd8bb3c9589c522440ce8e6b5d439), with its proof replaced by `sorry`.  The companion
   file `IspAudit/Solution.lean` states the same propositions with the same types and proves them.

   The statements use Mathlib's vocabulary only.  That is a requirement of the registry, not a
   stylistic choice: Palomar verifies that the Challenge transitively imports nothing outside Lean
   core and the allow-listed canonical repositories (mathlib4, Tau Ceti, CSLib), so a statement
   that named the audited artifact's own definitions could not be audited by a reader who has not
   taken that artifact on trust.  The propositions of the audit bundle that do name those
   definitions are therefore not part of this submission; see README.md, "What is not in this
   submission", for the list and for the reason in each case.

   The statements and their docstrings are byte-identical to those in `IspAudit/Solution.lean`.
   `check_package.py` checks that identity, that this file carries exactly one `sorry` per
   compared theorem, that the Solution carries none, and that this file's only import is Mathlib. -/
"""

HEADER_SOLUTION = """/- IspAudit/Solution.lean — the audited propositions, proved.

   The statements and docstrings are byte-identical to those in `IspAudit/Challenge.lean`; the
   proofs are carried over from the audit bundle's cards
   (https://github.com/pageman/formalization-audit-isp, `cards/Card_D1_1.lean`,
   `cards/Card_D3_1.lean`, `cards/Card_D5_1.lean`, at commit
   f7e79f99c4ebd8bb3c9589c522440ce8e6b5d439).  The only change is that the three cards are
   flattened into one module, so that the compared declarations carry the names the Comparator
   records; the statements, proofs and comments are unchanged.

   This file imports Mathlib only, and so does the Challenge.  The proofs of these ten
   propositions need nothing else. -/
"""


def render_proof(proof, is_challenge):
    if is_challenge:
        return ["  by sorry"]
    return ["  by"] + proof


def render_file(header, is_challenge):
    out = [header]
    # Lean 4.37's module system: the header is the bare keyword, the module name
    # comes from the file path, and a module's declarations are only visible to
    # importers when they sit in a public section.  Mathlib writes exactly this.
    out.append("module")
    out.append("")
    out.append("public import Mathlib")
    out.append("")
    out.append("open Polynomial Module Filter Topology")
    out.append("open scoped InnerProductSpace BigOperators")
    out.append("")
    out.append("@[expose] public section")
    out.append("")
    out.append("noncomputable section")
    out.append("")
    out.append("namespace IspAudit")
    out.append("")
    for name, doc, stmt, proof in PROPS:
        out.append("/--")
        for line in doc.split("\n"):
            out.append(("  " + line).rstrip())
        out.append("-/")
        out.append("theorem %s%s :=" % (name, stmt))
        out.extend(render_proof(proof, is_challenge))
        out.append("")
    out.append("end IspAudit")
    out.append("")
    return "\n".join(out)


def main():
    challenge = render_file(HEADER_CHALLENGE, True)
    solution = render_file(HEADER_SOLUTION, False)
    os.makedirs(os.path.join(HERE, "IspAudit"), exist_ok=True)
    with open(os.path.join(HERE, "IspAudit", "Challenge.lean"), "w", encoding="utf-8") as fh:
        fh.write(challenge)
    with open(os.path.join(HERE, "IspAudit", "Solution.lean"), "w", encoding="utf-8") as fh:
        fh.write(solution)
    config = {
        "challenge_module": "IspAudit.Challenge",
        "solution_module": "IspAudit.Solution",
        "theorem_names": ["IspAudit.%s" % p[0] for p in PROPS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    with open(os.path.join(HERE, "comparator.json"), "w", encoding="utf-8") as fh:
        json.dump(config, fh, indent=2, ensure_ascii=False)
        fh.write("\n")
    print("wrote Challenge.lean (%d lines), Solution.lean (%d lines), comparator.json (%d theorems)"
          % (challenge.count("\n"), solution.count("\n"), len(config["theorem_names"])))


if __name__ == "__main__":
    main()