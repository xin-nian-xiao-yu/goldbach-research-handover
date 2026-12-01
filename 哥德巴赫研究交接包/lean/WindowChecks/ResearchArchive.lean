import Mathlib
import ResearchSupport.GRHSource.Statements
import Conjectures.Cuts.Taskae971b73dde6b5019af37380
import Conjectures.Cuts.Task063e90ebf2c8d027ddd823d2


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


theorem exceptional_union_bound (E M F : Finset ℕ) (h : E ⊆ M ∪ F) :
    E.card ≤ M.card + F.card :=
  (Finset.card_le_card h).trans (Finset.card_union_le M F)


theorem sliding_window_overlap (S : Finset ℕ) (n L : ℕ) :
    (S.filter (fun t => t - L ≤ n ∧ n ≤ t)).card ≤ L + 1 := by
  calc
    _ ≤ (Finset.Icc n (n + L)).card := by
      apply Finset.card_le_card
      intro t ht
      obtain ⟨_, hleft, hright⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_Icc.mpr ⟨hright, by omega⟩
    _ = L + 1 := by rw [Nat.card_Icc]; omega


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


namespace ZeroWindows
open MeasureTheory

-- For a fixed character, Z is the finite zero contribution and R is the
-- residual after pole subtraction and conversion from prime powers to primes.
theorem explicitFormulaMean {ι : Type*} (S : Finset ι) (D Z R : ι → ℂ)
    (formula : ∀ t ∈ S, D t = - Z t + R t) {U V : ℝ}
    (hZ : ∑ t ∈ S, ‖Z t‖^2 ≤ U) (hR : ∑ t ∈ S, ‖R t‖^2 ≤ V) :
    ∑ t ∈ S, ‖D t‖^2 ≤ 2*(U+V) := by
  calc
    _ ≤ ∑ t ∈ S, (2 * ‖Z t‖^2 + 2 * ‖R t‖^2) := by
      apply Finset.sum_le_sum
      intro t ht
      have hh := norm_add_le (-Z t) (R t)
      rw [norm_neg, ← formula t ht] at hh
      nlinarith [sq_nonneg (‖Z t‖-‖R t‖),
        mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ ‖Z t‖+‖R t‖+‖D t‖ by positivity)]
    _ ≤ _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; linarith

-- The two analytic interfaces are one-window Cauchy-Schwarz and the
-- dyadic continuous energy bound. Integer overlap is proved here.
theorem sliding_window_integral_bound {ι : Type*} (G : Finset ι) (γ : ι → ℝ)
    (S : Finset ℕ) (Y ℓ T M K : ℝ) (hl : 1 ≤ ℓ) (e : ℝ → ℝ)
    (he : Integrable e) (hpos : ∀ u, 0 ≤ e u)
    (localCS : ∀ t ∈ S, ‖∑ j ∈ G, zeroIntegral Y ℓ t (γ j)‖^2 ≤
      ℓ * ∫ u in Set.Ioc ((t:ℝ)-ℓ) t, e u)
    (energy : (∫ u, e u) ≤ K*T*M^2) :
    ∑ t ∈ S, ‖∑ j ∈ G, zeroIntegral Y ℓ t (γ j)‖^2 ≤ 2*K*ℓ^2*T*M^2 := by
  have h := sum_window_energy S ℓ hl _ e he hpos localCS
  calc
    _ ≤ _ := h
    _ ≤ 2*ℓ^2*(K*T*M^2) := mul_le_mul_of_nonneg_left energy (by positivity)
    _ = _ := by ring

end ZeroWindows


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


abbrev RightShortWindow : Prop :=
∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ), ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((1 / 18 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑x7 : ℝ) < (↑x6 : ℝ) ^ (1 / 16 : ℝ) → (↑{x12 ∈ Finset.Icc (x6 - x7 / 2 + 1) x6 | Even x12 ∧ ¬ ∃ x13 ∈ Finset.range (x12 + 1), Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ x3

def GRH_Input : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ z : ℂ, 0 < z.re → z.re < 1 → DirichletCharacter.LFunction χ z = 0 → z.re = 1/2

namespace ShortCharacter

noncomputable section
open scoped BigOperators Classical

def primeWeight (n : ℕ) : ℝ := if n.Prime then Real.log n else 0

def length (q H : ℕ) : ℝ := q * Real.sqrt H / 3

def block (Y H q t : ℕ) : Finset ℕ :=
  (Finset.Ioc Y (2*Y)).filter fun n => n ≤ t ∧ (t : ℝ) - length q H ≤ n

def discrepancy (Y H q t : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ block Y H q t, ((primeWeight n : ℂ) * χ (n : ZMod q) - if χ = 1 then 1 else 0)

-- Equation (22), with empty exceptional character set and cν = 1.
-- The inner sum is over sliding integer endpoints; beyond 2Y + floor(ℓ) it vanishes.
def h₂ : Prop :=
  ∀ (δ : ℝ), 0 < δ → ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ,
    ∀ Y H q : ℕ, N ≤ Y → (Y : ℝ)^δ < H → (H : ℝ) < (Y : ℝ)^(1-δ) →
    0 < q → (q : ℝ) ≤ Real.sqrt H →
    (∑ χ : DirichletCharacter ℂ q, ∑ t ∈ Finset.range (2*Y + ⌊length q H⌋₊ + 1),
      ‖discrepancy Y H q t χ‖^2) ≤ C * (q : ℝ)^2 * H * Y / (Real.log Y)^(A+1)

-- Local Fourier energy, uniform over the centre α. Inputs are Fourier transforms.
def Close (F G : ℕ → ℕ → ℕ → ℝ → ℂ) : Prop :=
  ∀ (δ : ℝ), 0 < δ → ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ,
    ∀ Y H : ℕ, N ≤ Y → (Y : ℝ)^δ < H → (H : ℝ) < (Y : ℝ)^(1-δ) →
    ∀ α : ℝ, (∫ β in (-(1/(H : ℝ)))..(1/(H : ℝ)),
      ‖F A Y H (α+β) - G A Y H (α+β)‖^2) ≤ C * Y / (Real.log Y)^A

def primeFourier (_A Y _H : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc Y (2*Y), (primeWeight n : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * n * α)

-- The circle-method input includes the model lower bound, norm estimates,
-- positivity away from B, and the conversion from Y to the original X.
def GoodOutside : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ,
    ∀ X H : ℕ, N ≤ X → H ≤ X → (X : ℝ)^(1/18 + ε) ≤ H →
    (H : ℝ) < (X : ℝ)^(1/16 : ℝ) → ∃ B : Finset ℕ,
    (B.card : ℝ) ≤ C * H / (1 + Real.log X)^A ∧
    ∀ n ∈ Finset.Icc (X-H/2+1) X, Even n → n ∉ B →
      ∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p)

theorem h₂_implies_short_window (h : h₂) (model positiveModel : ℕ → ℕ → ℕ → ℝ → ℂ)
    (lemma33 : h₂ → Close primeFourier model)
    (lemma42 : Close model positiveModel)
    (triangle : Close primeFourier model → Close model positiveModel →
      Close primeFourier positiveModel)
    (circle : Close primeFourier positiveModel → Close model positiveModel → GoodOutside) :
    RightShortWindow := by
  obtain hg := circle (triangle (lemma33 h) lemma42) lemma42
  intro ε hε A
  obtain ⟨C, hC, N, hw⟩ := hg ε hε A
  refine ⟨C, hC, N, ?_⟩
  intro X H hX hH hlo hhi
  obtain ⟨B, hB, hgood⟩ := hw X H hX hH hlo hhi
  refine le_trans ?_ hB
  exact_mod_cast Finset.card_le_card (show _ ⊆ B by
    intro n hn
    obtain ⟨hi, he, hbad⟩ := Finset.mem_filter.mp hn
    by_contra hb
    exact hbad (hgood n hi he hb))

end
end ShortCharacter

namespace ShortCharacter
open scoped Classical

-- The sharp-window analytic input, with separate bounds for zeros and residuals.
def SharpWindowInput : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ,
  ∀ Y H q : ℕ, N ≤ Y → (Y:ℝ)^δ < H → (H:ℝ) < (Y:ℝ)^(1-δ) →
  0 < q → (q:ℝ) ≤ Real.sqrt H →
  let S := Finset.range (2*Y + ⌊length q H⌋₊ + 1)
  ∃ (Z R : DirichletCharacter ℂ q → ℕ → ℂ),
    (∀ χ, ∀ t ∈ S, discrepancy Y H q t χ = -Z χ t + R χ t) ∧
    (∑ χ, ∑ t ∈ S, ‖Z χ t‖^2) + (∑ χ, ∑ t ∈ S, ‖R χ t‖^2)
      ≤ C * (q:ℝ)^2 * H * Y / (Real.log Y)^(A+1)

theorem h₂_of_sharpWindowInput (hs : SharpWindowInput) : h₂ := by
  intro δ hd A
  obtain ⟨C,hC,N,h⟩ := hs δ hd A
  refine ⟨2*C,by positivity,N,?_⟩
  intro Y H q hN hlo hhi hq hroot
  obtain ⟨Z,R,hf,hb⟩ := h Y H q hN hlo hhi hq hroot
  let S := Finset.range (2*Y + ⌊length q H⌋₊ + 1)
  calc
    _ ≤ ∑ χ, 2*((∑ t ∈ S, ‖Z χ t‖^2)+(∑ t ∈ S, ‖R χ t‖^2)) := by
      apply Finset.sum_le_sum
      intro χ _
      exact ZeroWindows.explicitFormulaMean S _ _ _ (hf χ) le_rfl le_rfl
    _ = 2*((∑ χ, ∑ t ∈ S, ‖Z χ t‖^2)+(∑ χ, ∑ t ∈ S, ‖R χ t‖^2)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 2*(C*(q:ℝ)^2*H*Y/(Real.log Y)^(A+1)) := mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by ring

theorem h₂_of_critical_line (critical : DirichletLZerosOnLine)
    (sharp : DirichletLZerosOnLine → SharpWindowInput) : h₂ :=
  h₂_of_sharpWindowInput (sharp critical)
end ShortCharacter

namespace ShortCharacter
-- After substituting the cutoff height, the leading term contains this ratio.
theorem modulus_saving {q H : ℝ} (hH : 0 < H) (hq : q ≤ Real.sqrt H) :
    Real.sqrt q / Real.sqrt H ≤ H ^ (-(1/4 : ℝ)) := by
  apply (div_le_iff₀ (Real.sqrt_pos.2 hH)).mpr
  calc
    Real.sqrt q ≤ Real.sqrt (Real.sqrt H) := Real.sqrt_le_sqrt hq
    _ = H ^ (-(1/4 : ℝ)) * Real.sqrt H := by
      simp only [Real.sqrt_eq_rpow]
      rw [← Real.rpow_mul hH.le, ← Real.rpow_add hH]
      norm_num
end ShortCharacter
