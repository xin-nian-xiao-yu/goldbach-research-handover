import WindowChecks.UnconditionalPartial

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
