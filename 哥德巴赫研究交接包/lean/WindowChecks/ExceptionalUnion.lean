import Mathlib.Data.Finset.Card

theorem exceptional_union_bound (E M F : Finset ℕ) (h : E ⊆ M ∪ F) :
    E.card ≤ M.card + F.card :=
  (Finset.card_le_card h).trans (Finset.card_union_le M F)
