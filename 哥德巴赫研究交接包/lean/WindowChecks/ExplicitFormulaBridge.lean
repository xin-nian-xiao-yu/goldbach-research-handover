import WindowChecks.ZeroWindows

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
