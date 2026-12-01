import Mathlib

namespace ZeroWindows
open scoped BigOperators Classical

-- An index set allows repeated imaginary parts to retain their multiplicity.
def UnitCount {ι : Type*} (G : Finset ι) (γ : ι → ℝ) (M : ℝ) : Prop :=
  ∀ a : ℝ, ((G.filter fun j => a ≤ γ j ∧ γ j ≤ a+1).card : ℝ) ≤ M

private theorem unionBound {ι : Type*} (P B : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ P ∪ B, f i ≤ (∑ i ∈ P, f i) + ∑ i ∈ B, f i := by
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hf i)

private theorem side {ι : Type*} (G : Finset ι) (γ : ι → ℝ) (M a : ℝ)
    (hu : UnitCount G γ M) (k : ℕ) :
    ∑ j ∈ G.filter (fun j => a ≤ γ j ∧ γ j < a+k),
      (1 / (1 + (γ j-a)^2)) ≤ M * (5 - 4/((k:ℝ)+1)) := by
  have hm : 0 ≤ M := le_trans (by positivity) (hu 0)
  induction k with
  | zero => norm_num [show ∀ x : ℝ, ¬ (a ≤ x ∧ x < a) from fun _ h => (not_lt_of_ge h.1) h.2]; exact hm
  | succ k ih =>
    let P := G.filter fun j => a ≤ γ j ∧ γ j < a+k
    let B := G.filter fun j => a+k ≤ γ j ∧ γ j ≤ a+k+1
    have sub : G.filter (fun j => a ≤ γ j ∧ γ j < a+(k.succ:ℝ)) ⊆ P ∪ B := by
      intro j hj
      obtain ⟨hg, h1, h2⟩ := Finset.mem_filter.mp hj
      by_cases h : γ j < a+k
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hg,h1,h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hg,le_of_not_gt h,by push_cast at h2; linarith⟩)
    have hB : ∑ j ∈ B, 1/(1+(γ j-a)^2) ≤ (B.card:ℝ) * (1/(1+(k:ℝ)^2)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro j hj
      have hh : a+k ≤ γ j := (Finset.mem_filter.mp hj).2.1
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith [sq_nonneg (γ j-a-k), mul_nonneg (show (0:ℝ) ≤ k by positivity) (show 0 ≤ γ j-a-k by linarith)]
    have hk : 1/(1+(k:ℝ)^2) ≤ 4/((k:ℝ)+1) - 4/((k:ℝ)+2) := by
      field_simp
      nlinarith [sq_nonneg ((k:ℝ)-1/2)]
    calc
      _ ≤ ∑ j ∈ P ∪ B, 1/(1+(γ j-a)^2) := Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
      _ ≤ _ := unionBound P B _ (by intro j; positivity)
      _ ≤ _ := add_le_add ih (hB.trans (mul_le_mul_of_nonneg_right (hu (a+k)) (by positivity)))
      _ ≤ _ := by push_cast; rw [show (k:ℝ)+1+1 = k+2 by ring]; nlinarith [mul_nonneg hm (sub_nonneg.mpr hk)]

theorem kernel_sum_bound {ι : Type*} (G : Finset ι) (γ c : ι → ℝ) (M : ℝ)
    (hu : UnitCount G γ M) (hc : ∀ i ∈ G, |c i| ≤ 1) :
    ∑ i ∈ G, ∑ j ∈ G, |c i*c j|/(1+|γ i-γ j|^2) ≤ (G.card:ℝ)*(10*M) := by
  classical
  have hm : 0 ≤ M := le_trans (by positivity) (hu 0)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨k, hk⟩ := exists_nat_gt (∑ j ∈ G, |γ j-γ i|)
  have hn : UnitCount G (fun j => -γ j) M := by
    intro a
    refine le_trans ?_ (hu (-a-1))
    exact_mod_cast Finset.card_le_card (show (G.filter fun j => a ≤ -γ j ∧ -γ j ≤ a+1) ⊆ (G.filter fun j => -a-1 ≤ γ j ∧ γ j ≤ -a-1+1) by
      intro j hj
      obtain ⟨hg, h1, h2⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hg,by linarith,by linarith⟩)
  let P := G.filter fun j => γ i ≤ γ j ∧ γ j < γ i+k
  let B := G.filter fun j => -γ i ≤ -γ j ∧ -γ j < -γ i+k
  have sub : G ⊆ P ∪ B := by
    intro j hj
    have h := (Finset.single_le_sum (f := fun j => |γ j-γ i|) (fun _ _ => abs_nonneg _) hj).trans_lt hk
    obtain ⟨hl,hr⟩ := abs_lt.mp h
    by_cases h' : γ i ≤ γ j
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj,h',by linarith⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj,by linarith,by linarith⟩)
  have hp := side G γ M (γ i) hu k
  have hb := side G (fun j => -γ j) M (-γ i) hn k
  simp only [neg_sub_neg, show ∀ x : ℝ, (γ i-x)^2 = (x-γ i)^2 from fun x => by ring] at hb
  calc
    _ ≤ ∑ j ∈ G, 1/(1+(γ j-γ i)^2) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [sq_abs, show (γ i-γ j)^2 = (γ j-γ i)^2 by ring, abs_mul]
      exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right (hc i hi) (abs_nonneg (c j))).trans (by simpa using hc j hj)) (by positivity)
    _ ≤ ∑ j ∈ P ∪ B, 1/(1+(γ j-γ i)^2) := Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ ≤ _ := unionBound P B _ (by intro j; positivity)
    _ ≤ _ := add_le_add hp hb
    _ ≤ _ := by nlinarith [mul_nonneg hm (show 0 ≤ 4/((k:ℝ)+1) by positivity)]

open MeasureTheory

-- Restrict each window to positive heights in the dyadic block. Integrating an
-- indicator also makes a window disjoint from the block contribute exactly zero.
noncomputable def zeroIntegral (Y ℓ t γ : ℝ) : ℂ :=
  ∫ u in (t-ℓ)..t, (Set.Ioc Y (2*Y)).indicator
    (fun x : ℝ => (1 / Real.sqrt x : ℝ) * Complex.exp (Complex.I * γ * Real.log x)) u

theorem overlap (S : Finset ℕ) (u ℓ : ℝ) (hl : 1 ≤ ℓ) :
    ((S.filter fun (t : ℕ) => (t:ℝ)-ℓ < u ∧ u ≤ t).card : ℝ) ≤ 2*ℓ := by
  let B := S.filter fun (t : ℕ) => (t:ℝ)-ℓ < u ∧ u ≤ t
  change (B.card : ℝ) ≤ _
  by_cases hb : B.Nonempty
  · let m := B.min' hb
    have hm : u ≤ (m : ℝ) := (Finset.mem_filter.mp (B.min'_mem hb)).2.2
    have sub : B ⊆ Finset.Icc m (m+⌊ℓ⌋₊) := by
      intro t ht
      have hh : (t:ℝ)-ℓ < u := (Finset.mem_filter.mp ht).2.1
      have hmt : m ≤ t := B.min'_le t ht
      have hd : t-m ≤ ⌊ℓ⌋₊ := Nat.le_floor (by rw [Nat.cast_sub hmt]; linarith)
      exact Finset.mem_Icc.mpr ⟨hmt,by omega⟩
    have hcard := Finset.card_le_card sub
    rw [Nat.card_Icc] at hcard
    have hnat : B.card ≤ ⌊ℓ⌋₊ + 1 := by omega
    have hr : (B.card:ℝ) ≤ (⌊ℓ⌋₊:ℝ)+1 := by exact_mod_cast hnat
    linarith [Nat.floor_le (show 0 ≤ ℓ by linarith)]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hb]; linarith

-- Sum one-window estimates using the proved multiplicity bound.
theorem sum_window_energy (S : Finset ℕ) (ℓ : ℝ) (hl : 1 ≤ ℓ)
    (v : ℕ → ℂ) (e : ℝ → ℝ) (he : Integrable e) (hpos : ∀ u, 0 ≤ e u)
    (localCS : ∀ t ∈ S, ‖v t‖^2 ≤ ℓ * ∫ u in Set.Ioc ((t:ℝ)-ℓ) t, e u) :
    ∑ t ∈ S, ‖v t‖^2 ≤ 2*ℓ^2*(∫ u, e u) := by
  let W (t : ℕ) := Set.Ioc ((t:ℝ)-ℓ) (t:ℝ)
  have hi (t : ℕ) : Integrable ((W t).indicator e) := he.indicator measurableSet_Ioc
  have bound (u : ℝ) : ∑ t ∈ S, (W t).indicator e u ≤ (2*ℓ)*e u := by
    simp only [Set.indicator_apply, W, Set.mem_Ioc]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (overlap S u ℓ hl) (hpos u)
  have hh : (∑ t ∈ S, ∫ u in W t, e u) ≤ (2*ℓ)*(∫ u, e u) := by
    have hind (t : ℕ) : (∫ u in W t, e u) = ∫ u, (W t).indicator e u := (integral_indicator measurableSet_Ioc).symm
    simp_rw [hind]
    rw [← integral_finsetSum, ← integral_const_mul]
    · exact integral_mono (integrable_finsetSum _ fun t _ => hi t) (he.const_mul _) bound
    · exact fun t _ => hi t
  calc
    _ ≤ _ := Finset.sum_le_sum localCS
    _ = ℓ * ∑ t ∈ S, ∫ u in W t, e u := (Finset.mul_sum ..).symm
    _ ≤ ℓ*((2*ℓ)*(∫ u, e u)) := mul_le_mul_of_nonneg_left hh (by linarith)
    _ = _ := by ring

-- Fourier transform of exp(-|v|), split at zero into convergent half-lines.
theorem laplaceKernel (d : ℝ) :
    (∫ v : ℝ in Set.Iic 0, Complex.exp ((1 + Complex.I*d)*v)) +
    (∫ v : ℝ in Set.Ioi 0, Complex.exp ((-1 + Complex.I*d)*v)) =
      2 / (1 + (d:ℂ)^2) := by
  rw [integral_exp_mul_complex_Iic (by simp), integral_exp_mul_complex_Ioi (by simp)]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have h₁ : (1 + Complex.I*d) ≠ 0 := by
    intro h
    simpa using congrArg Complex.re h
  have h₂ : (-1 + Complex.I*d) ≠ 0 := by
    intro h
    simpa using congrArg Complex.re h
  have h₃ : (1 + (d:ℂ)^2) ≠ 0 := by exact_mod_cast (show (1+d^2:ℝ) ≠ 0 by positivity)
  field_simp
  ring_nf
  simp [Complex.I_sq]
  <;> ring

end ZeroWindows
