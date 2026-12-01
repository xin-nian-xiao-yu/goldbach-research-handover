import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card

theorem sliding_window_overlap (S : Finset ℕ) (n L : ℕ) :
    (S.filter (fun t => t - L ≤ n ∧ n ≤ t)).card ≤ L + 1 := by
  calc
    _ ≤ (Finset.Icc n (n + L)).card := by
      apply Finset.card_le_card
      intro t ht
      obtain ⟨_, hleft, hright⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_Icc.mpr ⟨hright, by omega⟩
    _ = L + 1 := by rw [Nat.card_Icc]; omega
