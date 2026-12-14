# isp-audit

Ten propositions from the audit of a claimed counterexample to the invariant subspace problem on
ℓ², stated in Mathlib's vocabulary, proved in Lean 4, and offered to the
[Palomar](https://palomar-registry.org) registry as a Challenge/Solution pair.

## What is audited

* **The paper** — Mathur and Gupta, *A bounded operator on ℓ² without non-trivial closed
  invariant subspaces*, arXiv:2612.12033.
* **The artifact** — Anthropic's Lean 4 formalization `anthropics/formal-math`, directory
  `isp-hilbert-spaces`, at commit `6bb031d7ecd6f25331359cd20e5d4333f389da9b` (Apache-2.0).
* **The audit** — the `formalization-audit-isp` bundle, cards `Card_D1_1.lean`,
  `Card_D3_1.lean`, `Card_D5_1.lean`, at commit
  `f7e79f99c4ebd8bb3c9589c522440ce8e6b5d439`; Zenodo record
  [10.5281/zenodo.25176953](https://doi.org/10.5281/zenodo.25176953).

This repository holds **only the propositions that can be stated without the audited artifact's
own definitions**: ten of the twenty propositions of those three cards. The other ten are not
here, for a registry reason that is stated below rather than left silent.

## The propositions

| # | declaration | what it records |
|---|---|---|
| 1 | `IspAudit.card_sqrt2_lt_three_halves` | `√2 < 3/2` — the numerical fact §5 rests on |
| 2 | `IspAudit.card_reach_margin` | the paper's leaf `7/8 − √2/4 > ½`, with slack `(3 − 2√2)/8` |
| 3 | `IspAudit.card_reach_margin_stable` | the Fibers step survives for any `ε` with `ε·(1 + 2√2) < ½` |
| 4 | `IspAudit.card_reach_margin_exact` | that range is exact: `ε < 1/(2 + 4√2) ≈ 0.130612` |
| 5 | `IspAudit.card_paper_epsilon_ok` | the paper's `ε = 1/8` satisfies it |
| 6 | `IspAudit.card_reach_needs_two_q_le_d` | the inequality the paper's proof of Reach needs is `2q ≤ d` |
| 7 | `IspAudit.card_control_lemma32_statement_is_insufficient` | the artifact's *statement* of Lemma 3.2 does not license that proof (`q = 3, d = 2`) |
| 8 | `IspAudit.card_lemma31_bound_in_paper_indexing` | the artifact's `2q ≤ d` is the paper's `D ≥ 2d + 1` |
| 9 | `IspAudit.card_control_2delta_is_not_delta` | the factor 2 in the artifact's limit step is real |
| 10 | `IspAudit.card_control_approximate_does_not_force_exact` | an approximate operator identity does not entail an exact one |

Propositions 7, 9 and 10 are *negative controls*: they are the part of the audit that shows the
audit's own claims are not tautologies.

## Why the statements use Mathlib's vocabulary only

Palomar decides what a Challenge may depend on **mechanically**, not by policy prose. Its
verifier computes the Challenge's transitive source closure and requires every file in it to be
Lean core, or a file of an allow-listed canonical repository — mathlib4, Tau Ceti, CSLib — at
the pinned revision, whose bytes the verifier checks itself. A file of the submitted project that
the Challenge imports is not in that set: the verifier refuses it with
`challenge.untrusted_imports` and prints the remedy "remove the untrusted Challenge imports or
move the trusted statement into the submitted project".

A Challenge whose statements named the audited artifact's definitions would therefore pull the
artifact's own code into the trust boundary of the statement — the one thing the rule exists to
prevent — and would make the registry entry a claim about that artifact rather than a
proposition in its own right.

## What is not in this submission, and why

Ten of the audit bundle's twenty card propositions name the audited artifact's definitions
(`IspMinimal.Tower`, `IsBlock`, `Pw`, `Alg2`, `I1`, `proj`, the polynomial map `C`, and
so on). They cannot be stated here without importing that code into the Challenge's closure, so
they are not part of this submission.

They are not dropped. They are in the audit bundle, in the Zenodo record, and in the paper. What
this repository adds is the ten propositions a reader can check without taking either the
artifact, or a port of it, on trust.

One of the ten excluded is `card_multipliers_supply_the_bound`. Its *statement* could be
rewritten in Mathlib's vocabulary (the artifact's `C z` is `1 − z·X`), but its *proof* must
come from the artifact's `exists_multipliers`, so it belongs to the same artifact-dependent
increment as the others.

## What this submission does not claim

* It does not claim the audited paper's theorem, and it does not refute it.
* It does not claim that the audited artifact is wrong. Two of the ten propositions are negative
  controls that keep the audit honest: one shows that a stated bound is genuinely weaker than
  the proof that uses it, the other shows that the artifact's factor 2 is a real difference from
  the paper rather than a transcription slip.
* It is not a solution of the invariant subspace problem, and the registry's own rules would
  refuse a submission that pretended to be one.
* The registry's editorial review is a filter, not an endorsement.

## Files

| file | what it is |
|---|---|
| `IspAudit/Challenge.lean` | the ten propositions, each with `sorry` in place of its proof |
| `IspAudit/Solution.lean` | the same ten propositions, proved |
| `comparator.json` | the Comparator configuration the registry judges against |
| `formalization.yaml` | the self-reporting metadata standard (v0.4) |
| `generate.py` | emits both Lean files from one table of propositions, so that their statements and docstrings are identical by construction |
| `check_package.py` | the static checker, with negative controls |
| `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` | the project pin: Mathlib at `bcc06535…`, Lean `v4.37.0-rc2` |
| `PALOMAR_SUBMISSION.md` | the intake, preflight and registration runbook |
| `LICENSE`, `NOTICE` | CC BY-SA 4.0, and the credits |

Every Lean file here carries the **bare** `module` keyword and an `@[expose] public section`. Both
are required by Lean 4.37's module system, and both were found by building the package at its own
pin, not by reading about it:

* the header is the bare keyword — the module name comes from the file path, so `IspAudit/Challenge.lean`
  *is* the module `IspAudit.Challenge`; the named form (`module IspAudit.Challenge`) is a syntax error
  at this toolchain ("unexpected identifier; expected command"). The registry's own header check
  (`scripts/source_requirements.py`, `has_module_header`) accepts the keyword either way, so only the
  bare form is usable;
* the declarations sit in a **public section** — in this module system a module's declarations are
  not visible to an importer unless they are in a public section. Without it the files still
  elaborate, the build succeeds, and the Comparator then fails at the export:
  `Constant IspAudit.card_sqrt2_lt_three_halves not found in environment`. Mathlib writes
  `@[expose] public section` in every file for the same reason.

`check_package.py` now checks both, each with a negative control.

## Checking it yourself

~~~bash
python3 check_package.py --self-test     # the local invariants, with negative controls
lake env lean IspAudit/Challenge.lean     # the statements elaborate
lake env lean IspAudit/Solution.lean      # the proofs elaborate
lake check                                # the kernel's own check
~~~

The local checker is not a substitute for the kernel. The authoritative check is Palomar's own
preflight, which builds the project, exports both modules and judges them with the Lean kernel,
with con-ron, and (advisory) with NanoDa. The workflow
`.github/workflows/palomar-preflight.yml` calls that workflow directly, pinned to
PalomarSubmission commit `e54accd4d2753bddebc7a485cad6f6ca73ec6df5`.

## Provenance, licence, AI systems

The propositions and their proofs come from the audit bundle's cards; the statements are
transcribed unchanged, and the proof development carries no `sorry`. This material is licensed
under CC BY-SA 4.0 (`LICENSE`); the audited paper and the audited artifact are the subject of
the audit, are neither imported nor redistributed here, and keep their own terms.

The AI systems **MiniMax (M3)** and **Google's Gemini (Neon)** produced the transcription, the
first drafts of the prose, and the negative controls, under human supervision. They are not
contributors and they are not the author of the mathematics. The human author is responsible for
every statement, proof and claim.
