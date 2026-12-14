/- IspAudit/Solution.lean — the audited propositions, proved.

   The statements and docstrings are byte-identical to those in `IspAudit/Challenge.lean`; the
   proofs are carried over from the audit bundle's cards
   (https://github.com/pageman/formalization-audit-isp, `cards/Card_D1_1.lean`,
   `cards/Card_D3_1.lean`, `cards/Card_D5_1.lean`, at commit
   f7e79f99c4ebd8bb3c9589c522440ce8e6b5d439).  The only change is that the three cards are
   flattened into one module, so that the compared declarations carry the names the Comparator
   records; the statements, proofs and comments are unchanged.

   This file imports Mathlib only, and so does the Challenge.  The proofs of these ten
   propositions need nothing else. -/

module

public import Mathlib

open Polynomial Module Filter Topology
open scoped InnerProductSpace BigOperators

@[expose] public section

noncomputable section

namespace IspAudit

/--
  `√2 < 3/2`, i.e. `2√2 < 3`.

  The numerical fact on which §5 of the audited paper rests.  The audited artifact proves the same bound as a private lemma; here it is stated on its own, so that the numerical leaf can be checked without taking the artifact on trust.

  NEW_FORMALISATION of the artifact's private lemma.
-/
theorem card_sqrt2_lt_three_halves : Real.sqrt 2 < 3 / 2 :=
  by
  rw [show (3 / 2 : ℝ) = Real.sqrt ((3 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/--
  §5 of the audited paper, *Fibers*: the inequality `7/8 − √2/4 > ½` that the Reach hypothesis needs, with slack `(3 − 2√2)/8 ≈ 0.0214`.

  Equivalently `2√2 < 3`, so this is the paper's own numerical leaf, verified.
-/
theorem card_reach_margin : (7 / 8 : ℝ) - Real.sqrt 2 / 4 > 1 / 2 :=
  by
  have h := card_sqrt2_lt_three_halves
  nlinarith

/--
  *Stability of the Fibers step.*  If the projection-error constant is `ε` instead of the paper's `1/8`, the Reach hypothesis `‖V⁻ₙVˢv‖ > ½` still holds whenever `ε·(1 + 2√2) < ½`.

  This is the derivation: `‖a‖ ≥ 1 − ε`; the Chebyshev threshold is `θ = 2ε`, so that at most a quarter of the sign strings are bad; for a good `s`, `‖V⁻ₙVˢv‖ ≥ ‖a‖ − √2·‖Vˢv − a‖ > 1 − ε − 2√2·ε`.

  NEW_FORMALISATION: the paper states the case `ε = 1/8` only.
-/
theorem card_reach_margin_stable (ε : ℝ) (hcond : ε * (1 + 2 * Real.sqrt 2) < 1 / 2) :
    1 - ε - 2 * Real.sqrt 2 * ε > 1 / 2 :=
  by
  nlinarith

/--
  *The range is exact.*  The condition of the previous proposition is not merely sufficient: it is equivalent to the conclusion of the Fibers step.

  The admissible range of the constant is therefore exactly `ε < 1/(2 + 4√2) ≈ 0.130612`, and the paper's `ε = 1/8` sits at about 96% of that boundary (relative slack ≈ 4.5%).

  NEW_FORMALISATION.
-/
theorem card_reach_margin_exact (ε : ℝ) :
    (1 - ε - 2 * Real.sqrt 2 * ε > 1 / 2) ↔ (ε * (1 + 2 * Real.sqrt 2) < 1 / 2) :=
  by
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/--
  The paper's own constant `ε = 1/8` satisfies the condition of the Fibers step, so the audited paper's numerical leaf is certified, and the slack is quantified by the previous proposition.
-/
theorem card_paper_epsilon_ok : (1 / 8 : ℝ) * (1 + 2 * Real.sqrt 2) < 1 / 2 :=
  by
  have h := card_sqrt2_lt_three_halves
  nlinarith

/--
  The inequality the audited paper's *proof* of Reach needs, written in the audited artifact's indexing.

  The paper's proof uses `Q − d² ≥ d² + d` with `Q = d·D`, i.e. `D ≥ 2d + 1`.  In the artifact's indexing (the paper's `d` is the artifact's `q`; the paper's `D` is the artifact's `d + 1`; the new block has dimension `Q = q·(d+1)`) this reads

      `q·(d+1) − q² ≥ q² + q`   ⟺   `2q ≤ d`,

  which is exactly the bound the artifact's Lemma 3.1 supplies.

  NEW_FORMALISATION: the paper states only `D ≥ 3`, and the artifact's statement of its Lemma 3.2 announces only `2 ≤ d`.
-/
theorem card_reach_needs_two_q_le_d (q d : ℝ) (hq : 0 < q) :
    ((q : ℝ) * ((d : ℝ) + 1) - (q : ℝ) ^ 2 ≥ (q : ℝ) ^ 2 + (q : ℝ)) ↔ (2 * (q : ℝ) ≤ (d : ℝ)) :=
  by
  constructor
  · intro h
    nlinarith
  · intro h
    have hb : (0 : ℝ) ≤ (d : ℝ) - 2 * (q : ℝ) := by linarith
    have h' : (0 : ℝ) ≤ (q : ℝ) * ((d : ℝ) - 2 * (q : ℝ)) := mul_nonneg (le_of_lt hq) hb
    nlinarith

/--
  Negative control: the audited artifact's *statement* of its Lemma 3.2 — which announces only `2 ≤ d`, that is, the paper's `D ≥ 3` — does not license the paper's proof of Reach.

  The proof-critical inequality fails for `q = 3, d = 2`, so the statement really is weaker than the proof needs, and the remark is not cosmetic.

  NEW_FORMALISATION.
-/
theorem card_control_lemma32_statement_is_insufficient : ¬ (∀ q d : ℝ, 0 < q → 2 ≤ d →
        ((q : ℝ) * ((d : ℝ) + 1) - (q : ℝ) ^ 2 ≥ (q : ℝ) ^ 2 + (q : ℝ))) :=
  by
  intro h
  have hcontra := h 3 2 (by norm_num) (by norm_num)
  norm_num at hcontra

/--
  The artifact's `2q ≤ d` is exactly the paper's `D ≥ 2d + 1` once the two indexing conventions are translated (`d` = paper's `d` = artifact's `q`; `D` = artifact's `d + 1`).

  NEW_FORMALISATION.
-/
theorem card_lemma31_bound_in_paper_indexing (q : ℕ) (d : ℕ) (hd : 2 * q ≤ d) :
    2 * q + 1 ≤ d + 1 :=
  by
  omega

/--
  Negative control: the audited artifact's Limit step yields `µ/4 ≤ 2δ_N` where the audited paper has `µ/4 ≤ δ_N`.

  The factor 2 is real — the stronger bound does not follow — although it is harmless for the contradiction, because `µ/4 ≤ 2δ_N` still forces `δ_N ≥ µ/8` and `δ_N → 0`.

  NEW_FORMALISATION.
-/
theorem card_control_2delta_is_not_delta : ¬ (∀ (μ δ : ℝ), 0 < μ → μ / 4 ≤ 2 * δ → μ / 4 ≤ δ) :=
  by
  intro h
  have hcontra := h (1 : ℝ) (1 / 5) (by norm_num) (by norm_num)
  norm_num at hcontra

/--
  Negative control: an *approximate* identity does not entail an *exact* one.

  There is an operator on a one-dimensional space which satisfies the analogue of the compression estimate `‖Tpaper v − Tn v‖ ≤ 2 τ ‖v‖` and fails the identity, so the gap between the audited paper's operator (pinned by an exact identity on the dense union) and the audited artifact's operator (pinned only up to `2τₙ₊₁‖v‖`) is real, and the transfer step is not a tautology.

  The statement is over `ℝ` rather than `ℂ` because the interface estimate is field-agnostic; the point is logical.

  NEW_FORMALISATION.
-/
theorem card_control_approximate_does_not_force_exact : ∃ (Tpaper : ℝ →L[ℝ] ℝ) (Tn : ℝ →L[ℝ] ℝ) (τ : ℝ),
      (∀ (v : ℝ), ‖Tpaper v - Tn v‖ ≤ 2 * τ * ‖v‖) ∧
      ¬ (∀ (v : ℝ), Tpaper v = Tn v) :=
  by
  have hest : ∀ (v : ℝ),
      ‖((3 : ℝ) • ContinuousLinearMap.id ℝ ℝ) v - (ContinuousLinearMap.id ℝ ℝ) v‖
        ≤ 2 * (1 : ℝ) * ‖v‖ := by
    intro v
    have h2 : ‖3 * v - v‖ = 2 * ‖v‖ := by
      have heq : 3 * v - v = 2 * v := by ring
      rw [heq, norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    rw [show ((3 : ℝ) • ContinuousLinearMap.id ℝ ℝ) v = 3 * v by simp [smul_apply],
      show (ContinuousLinearMap.id ℝ ℝ) v = v by rfl, h2]
    linarith
  have hne : ¬ (∀ (v : ℝ), ((3 : ℝ) • ContinuousLinearMap.id ℝ ℝ) v
      = (ContinuousLinearMap.id ℝ ℝ) v) := by
    intro h
    have hcontra := h 1
    simp [smul_apply] at hcontra
  exact ⟨(3 : ℝ) • ContinuousLinearMap.id ℝ ℝ, ContinuousLinearMap.id ℝ ℝ, (1 : ℝ), hest, hne⟩

end IspAudit
