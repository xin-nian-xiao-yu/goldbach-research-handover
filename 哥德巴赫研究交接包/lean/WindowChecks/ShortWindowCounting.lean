import Mathlib

namespace ShortWindow

theorem overlap (S : Finset ℕ) (n L : ℕ) :
    (S.filter (fun t => t - L ≤ n ∧ n ≤ t)).card ≤ L + 1 := by
  calc
    _ ≤ (Finset.Icc n (n + L)).card := by
      apply Finset.card_le_card
      intro t ht
      obtain ⟨_, hl, hr⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_Icc.mpr ⟨hr, by omega⟩
    _ = L + 1 := by rw [Nat.card_Icc]; omega

theorem combine (E M F : Finset ℕ) (h : E ⊆ M ∪ F)
    {u v : ℝ} (hm : (M.card : ℝ) ≤ u) (hf : (F.card : ℝ) ≤ v) :
    (E.card : ℝ) ≤ u + v := by
  have hc := (Finset.card_le_card h).trans (Finset.card_union_le M F)
  exact (show (E.card : ℝ) ≤ M.card + (F.card : ℝ) by exact_mod_cast hc).trans
    (add_le_add hm hf)

end ShortWindow
