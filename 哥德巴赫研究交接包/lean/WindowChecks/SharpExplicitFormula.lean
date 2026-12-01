import Mathlib

namespace SharpExplicitFormula

open scoped Classical
noncomputable section

-- Right-continuous sharp cutoff at a real endpoint. Positive integers only.
def primeSum {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
    if n.Prime then (Real.log n : ℂ) * χ (n : ZMod q) else 0

def mangoldtSum {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)

-- The exact correction removed on passing from von Mangoldt to prime weights.
def primePowerCorrection {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  mangoldtSum χ x - primeSum χ x

def pole {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  if χ = 1 then (x : ℂ) else 0

-- Positive endpoints are used below. On the critical line the integrand is
-- u^(-1/2) exp(i Im(ρ) log u). Anchoring at 1 cancels on subtraction.
def zeroPrimitive (ρ : ℂ) (x : ℝ) : ℂ :=
  ∫ u in (1 : ℝ)..x, Complex.exp ((ρ-1) * (Real.log u : ℂ))

structure Data (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) where
  zeros : Multiset ℂ
  remainder : ℝ → ℂ

def Data.zeroTerm {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {T : ℝ}
    (d : Data q χ T) (x : ℝ) : ℂ := (d.zeros.map fun ρ => zeroPrimitive ρ x).sum

-- Multiplicities include all nontrivial zeros up to and including height T.
def Data.countsZeros {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {T : ℝ}
    (d : Data q χ T) : Prop :=
  ∀ ρ : ℂ, d.zeros.count ρ =
    if 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T ∧ DirichletCharacter.LFunction χ ρ = 0
    then analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ else 0

def endpoint (n : ℕ) : ℝ := n + 1/2

-- Endpoint identity for uncentered prime sums; the pole is subtracted once
-- when forming the centered discrepancy. Constants of integration are in R.
def Data.identityAt {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {T : ℝ}
    (d : Data q χ T) (x : ℝ) : Prop :=
  primeSum χ x = pole χ x - d.zeroTerm x + d.remainder x - primePowerCorrection χ x

-- Research interface for a future proof. Bound differences of remainders:
-- the integration anchor can introduce a T-dependent additive constant.
-- One data set serves BOTH endpoints and every window at the same q, χ, T.
def PrimitiveFormula : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → ∃ d : Data q χ T, d.countsZeros ∧
      (∀ n : ℕ, 1 ≤ n → d.identityAt (endpoint n)) ∧
      ∀ a b : ℕ, 1 ≤ a → a ≤ b → T ≤ endpoint a →
        ‖d.remainder (endpoint b) - d.remainder (endpoint a)‖ ≤
          C * (endpoint b / T + 1) * (Real.log (2 * q * endpoint b))^2

-- The exact sharp-window identity needs only the two endpoint identities.
theorem centeredWindow {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {T a b : ℝ}
    (d : Data q χ T) (ha : d.identityAt a) (hb : d.identityAt b) :
    (primeSum χ b - primeSum χ a) - (pole χ b - pole χ a) =
      -(d.zeroTerm b - d.zeroTerm a) + (d.remainder b - d.remainder a)
        - (primePowerCorrection χ b - primePowerCorrection χ a) := by
  rw [show primeSum χ b = _ from hb, show primeSum χ a = _ from ha]
  ring

end
end SharpExplicitFormula
