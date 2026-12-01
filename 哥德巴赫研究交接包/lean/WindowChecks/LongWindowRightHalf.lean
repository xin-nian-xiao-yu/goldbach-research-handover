import Mathlib

theorem right_half_subset_full (X H : ℕ) :
    Finset.Icc (X - H / 2 + 1) X ⊆ Finset.Icc (X - H) X := by
  intro n hn
  obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hn
  exact Finset.mem_Icc.mpr ⟨by omega, hr⟩

theorem no_prime_pair_iff_empty_card (n : ℕ) :
    (¬ ∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p)) ↔
    ¬ 0 < ((Finset.range (n+1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n-p))).card := by
  simp only [Finset.card_pos, Finset.Nonempty, Finset.mem_filter]

-- Restrict the window, keep evenness, and translate the absence of a prime pair.
theorem long_window_right_half (X H : ℕ) :
    ((Finset.Icc (X-H/2+1) X).filter (fun n => Even n ∧ ¬ ∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p))).card ≤
    ((Finset.Icc (X-H) X).filter (fun n => Even n ∧ ¬ 0 < ((Finset.range (n+1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n-p))).card)).card := by
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hw, he, hp⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨right_half_subset_full X H hw, he, (no_prime_pair_iff_empty_card n).mp hp⟩

abbrev WholeLongWindow : Prop :=
∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ), ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((1 / 18 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑x6 : ℝ) ^ (1 / 2 : ℝ) ≤ (↑x7 : ℝ) → (↑{x12 ∈ Finset.Icc (x6 - x7) x6 | Even x12 ∧ ¬(0 : ℕ) < {x13 ∈ Finset.range (x12 + (1 : ℕ)) | Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card}.card : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ x3

abbrev RightLongWindow : Prop :=
∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ), ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((1 / 18 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑x6 : ℝ) ^ (1 / 2 : ℝ) ≤ (↑x7 : ℝ) → (↑{x12 ∈ Finset.Icc (x6 - x7 / 2 + 1) x6 | Even x12 ∧ ¬ ∃ x13 ∈ Finset.range (x12 + 1), Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ x3

theorem original_long_window_proof (whole : WholeLongWindow) : RightLongWindow := by
  intro ε hε A
  obtain ⟨C, hC, N, h⟩ := whole ε hε A
  refine ⟨C, hC, N, ?_⟩
  intro X H hX hHX hlo hsqrt
  refine le_trans ?_ (h X H hX hHX hlo hsqrt)
  exact_mod_cast long_window_right_half X H
