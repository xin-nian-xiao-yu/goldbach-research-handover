import WindowChecks.LongWindowRightHalf
import Conjectures.Cuts.Task063e90ebf2c8d027ddd823d2

theorem cubeRootRightWindow (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X H : ℕ, N ≤ X → H ≤ X →
      (X:ℝ)^(1/3:ℝ) ≤ H → (H:ℝ) < (X:ℝ)^(1/2:ℝ) →
      (((Finset.Icc (X-H/2+1) X).filter (fun n => Even n ∧
        ¬ ∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p))).card : ℝ)
        ≤ C * H / (1 + Real.log X)^A := by
  obtain ⟨C,hC,N,h⟩ :=
    Conjectures.Cuts.Task063e90ebf2c8d027ddd823d2_aux.BilinearBesselAndMainTheorem.main_short_window_ap 0 A
  refine ⟨C,hC,N,?_⟩
  intro X H hN hHX hlo hhi
  have hw := h X H hN hHX 0 0 1 (by decide) (by simp) (by decide) (by decide)
    (by decide) (by decide) hhi hlo
  simp only [Nat.mod_one, Nat.zero_add, and_true, true_and, eq_self] at hw
  refine le_trans ?_ hw
  exact_mod_cast long_window_right_half X H
