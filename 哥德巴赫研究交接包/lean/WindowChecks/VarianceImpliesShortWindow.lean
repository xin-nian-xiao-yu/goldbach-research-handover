import Mathlib

namespace ShortVariance

def window (X H : ℕ) := (Finset.Icc (X-H/2+1) X).filter Even

abbrev pair (n p : ℕ) := p.Prime ∧ (n-p).Prime


noncomputable def R (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (n+1)).filter (pair n), Real.log p * Real.log (n-p)

noncomputable def loss (c : ℝ) (n : ℕ) := (max 0 (1 - R n / (c*n)))^2

def InRange (ε : ℝ) (X H : ℕ) : Prop :=
  H ≤ X ∧ (X:ℝ)^(1/18+ε) ≤ H ∧ (H:ℝ) < (X:ℝ)^(1/16:ℝ)

def Estimate (f : ℕ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1/360 → ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧
    ∃ N : ℕ, ∀ X H : ℕ, N ≤ X → InRange ε X H →
      f X H ≤ C * H / (1 + Real.log X)^A

theorem VarianceImpliesShortWindow (c : ℝ) (_hc : 0 < c)
    (variance : Estimate (fun X H => ∑ n ∈ window X H, loss c n)) :
    Estimate (fun X H => (((Finset.Icc (X-H/2+1) X).filter
      (fun n => Even n ∧ ¬ ∃ p ∈ Finset.range (n+1), p.Prime ∧ (n-p).Prime)).card : ℝ)) := by
  classical
  intro ε he hgap A
  obtain ⟨C,hC,N,h⟩ := variance ε he hgap A
  refine ⟨C,hC,N,fun X H hN hr => ?_⟩
  let B := (Finset.Icc (X-H/2+1) X).filter
    (fun n => Even n ∧ ¬ ∃ p ∈ Finset.range (n+1), p.Prime ∧ (n-p).Prime)
  have sub : B ⊆ window X H := by
    intro n hn
    obtain ⟨hi,he,_⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hi,he⟩
  have one (n : ℕ) (hn : n ∈ B) : loss c n = 1 := by
    have no := (Finset.mem_filter.mp hn).2.2
    have hempty : ((Finset.range (n+1)).filter (pair n)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hp,hpair⟩ := Finset.mem_filter.mp hp
      exact no ⟨p,hp,hpair⟩
    simp [loss,R,hempty]
  calc
    (B.card : ℝ) = ∑ n ∈ B, loss c n := by simp [Finset.sum_congr rfl one]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; exact sq_nonneg _)
    _ ≤ _ := h X H hN hr
end ShortVariance
