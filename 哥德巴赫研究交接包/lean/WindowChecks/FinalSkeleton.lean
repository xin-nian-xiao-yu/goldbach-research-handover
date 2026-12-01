import WindowChecks.MidAndShort

namespace ResearchSkeleton
open ShortCharacter

abbrev Target : Prop :=
∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ), ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((1 / 18 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑{x12 ∈ Finset.Icc (x6 - x7 / 2 + 1) x6 | Even x12 ∧ ¬ ∃ x13 ∈ Finset.range (x12 + 1), Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ x3

theorem finalSkeleton (midInput : CutFirstPremise) (charEstimate : h₂)
    (F P : ℕ → ℕ → ℕ → ℝ → ℂ)
    (major : h₂ → Close primeFourier F) (sieve : Close F P)
    (joinFourier : Close primeFourier F → Close F P → Close primeFourier P)
    (circle : Close primeFourier P → Close F P → GoodOutside) : Target := by
  intro ε he A
  obtain ⟨L,hL,Nl,long⟩ := rightLongWindow ε he A
  obtain ⟨M,hM,Nm,mid⟩ := rightMidOfCutFirst midInput ε he A
  obtain ⟨S,hS,Ns,short⟩ :=
    h₂_implies_short_window charEstimate F P major sieve joinFourier circle ε he A
  refine ⟨L+M+S, by positivity, max Nl (max Nm Ns), ?_⟩
  intro X H hn hh hlo
  have enlarge (c : ℝ) (hc : c ≤ L+M+S) :
      c * H / (1 + Real.log X)^A ≤ (L+M+S)*H/(1+Real.log X)^A := by
    have hl : 0 ≤ Real.log (X:ℝ) := by
      cases X with
      | zero => simp
      | succ n => apply Real.log_nonneg; exact_mod_cast Nat.succ_pos n
    gcongr
  by_cases hs : (X:ℝ)^(1/2:ℝ) ≤ H
  · exact (long X H (by omega) hh hlo hs).trans (enlarge L (by linarith))
  by_cases hm : (X:ℝ)^(1/16:ℝ) ≤ H
  · exact (mid X H (by omega) hh hlo hm (lt_of_not_ge hs)).trans (enlarge M (by linarith))
  exact (short X H (by omega) hh hlo (lt_of_not_ge hm)).trans (enlarge S (by linarith))
end ResearchSkeleton
