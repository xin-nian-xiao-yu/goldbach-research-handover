import WindowChecks.LongWindowRightHalf
import Conjectures.Cuts.Taskae971b73dde6b5019af37380

theorem rightLongWindow : RightLongWindow :=
  original_long_window_proof Conjectures.Cuts.Taskae971b73dde6b5019af37380

abbrev CutFirstPremise : Prop :=
∀ (x2 : ℝ), (0 : ℝ) < x2 → ∀ (x4 : ℕ), ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x2) ≤ (↑x8 : ℝ) → (↑{x12 ∈ Finset.Icc (x7 - x8) x7 | Even x12 ∧ ¬(0 : ℕ) < {x13 ∈ Finset.range (x12 + (1 : ℕ)) | Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card}.card : ℝ) ≤ x5 * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x4

abbrev RightMidWindow : Prop :=
∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ), ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((1 / 18 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑x6 : ℝ) ^ (1 / 16 : ℝ) ≤ (↑x7 : ℝ) → (↑x7 : ℝ) < (↑x6 : ℝ) ^ (1 / 2 : ℝ) → (↑{x12 ∈ Finset.Icc (x6 - x7 / 2 + 1) x6 | Even x12 ∧ ¬ ∃ x13 ∈ Finset.range (x12 + 1), Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ x3

theorem rightMidOfCutFirst (h₁ : CutFirstPremise) : RightMidWindow := by
  intro ε hε A
  obtain ⟨C, hC, N, h⟩ := h₁ (1/240) (by norm_num) A
  refine ⟨C, hC, N, ?_⟩
  intro X H hX hH hlo hmid hupper
  have heq : (7/120 : ℝ) + 1/240 = 1/16 := by norm_num
  refine le_trans ?_ (h X H hX hH (heq.symm ▸ hmid))
  exact_mod_cast long_window_right_half X H

theorem h₁_implies_mid_window (h₁ : CutFirstPremise) : RightMidWindow :=
  rightMidOfCutFirst h₁

-- The same input covers every admissible window when ε exceeds the exponent gap.
abbrev RightAboveGap : Prop :=
∀ (x1 : ℝ), (1 / 360 : ℝ) < x1 → ∀ (x3 : ℕ), ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((1 / 18 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑{x12 ∈ Finset.Icc (x6 - x7 / 2 + 1) x6 | Even x12 ∧ ¬ ∃ x13 ∈ Finset.range (x12 + 1), Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ x3

theorem rightAboveGapOfCutFirst (h₁ : CutFirstPremise) : RightAboveGap := by
  intro ε hε A
  obtain ⟨C, hC, N, h⟩ := h₁ (ε - 1/360) (by linarith) A
  refine ⟨C, hC, N, ?_⟩
  intro X H hX hH hlo
  have heq : (7/120 : ℝ) + (ε - 1/360) = 1/18 + ε := by ring
  refine le_trans ?_ (h X H hX hH (heq.symm ▸ hlo))
  exact_mod_cast long_window_right_half X H
