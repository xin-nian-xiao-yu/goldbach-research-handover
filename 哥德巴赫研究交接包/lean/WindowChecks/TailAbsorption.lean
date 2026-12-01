import Mathlib

namespace ShortWindow

theorem tailAbsorption (S : Finset ℕ) (X H A : ℕ) (w f : ℕ → ℝ) (s C : ℝ)
    (hs : 0 ≤ s) (hC : 0 ≤ C) (hw : ∀ n, 0 ≤ w n)
    (hm : ∑ n ∈ S, w n ≤ C * H)
    (hscale : s * (1 + Real.log X)^A ≤ 1) (hmaj : ∀ n ∈ S, f n ≤ s * w n) :
    ((S.filter (fun n => 1 ≤ f n)).card : ℝ) ≤ C * H / (1 + Real.log X)^A := by
  classical
  have hmass : (((S).filter (fun n => 1 ≤ f n)).card : ℝ) ≤ s * (C * H) := by
    calc
      _ = ∑ n ∈ S, (if 1 ≤ f n then (1:ℝ) else 0) := by
        rw [← Finset.sum_filter]; simp
      _ ≤ ∑ n ∈ S, s * w n := by
        apply Finset.sum_le_sum
        intro n hn
        split_ifs with h
        · exact h.trans (hmaj n hn)
        · exact mul_nonneg hs (hw n)
      _ = _ := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hm) hs
  have hlog : 0 ≤ Real.log (X : ℝ) := by
    cases X with
    | zero => simp
    | succ k => apply Real.log_nonneg; exact_mod_cast Nat.succ_pos k
  apply (le_div_iff₀ (show 0 < (1 + Real.log (X : ℝ))^A by positivity)).mpr
  calc
    _ ≤ (s * (C * H)) * (1 + Real.log (X : ℝ))^A :=
      mul_le_mul_of_nonneg_right hmass (by positivity)
    _ = (C * H) * (s * (1 + Real.log (X : ℝ))^A) := by ring
    _ ≤ C * H := mul_le_of_le_one_right (by positivity) hscale

end ShortWindow

