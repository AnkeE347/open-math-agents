import Mathlib

/-!
# Coefficients of derivatives of a super-Gaussian convolution

Matthias Ludewig, MathOverflow 252651 (2016), CC BY-SA.
https://mathoverflow.net/questions/252651/combinatorial-identity-of-derivatives-of-super-gaussian-function
Credit: @AnkeE347

A list of coordinate directions encodes an arbitrary mixed partial derivative.
The right side uses formal polynomial differentiation, a finite sum on the
support of a polynomial, factorials and the real Gamma function. It does not
use integration or derivatives of real functions.
-/

namespace OMA.S_mo_252651

open MeasureTheory
open scoped BigOperators

abbrev Point (n : ℕ) := Fin n → ℝ
abbrev Poly (n : ℕ) := MvPolynomial (Option (Fin n)) ℝ

noncomputable def kernel {n : ℕ} (m : ℕ) (t : ℝ) (z : Point n) : ℝ :=
  Real.exp (-t * (∑ h, z h ^ 2) ^ m)

noncomputable def convolution {n : ℕ} (m : ℕ) (t : ℝ) (x : Point n) : ℝ :=
  ∫ y : Point n, kernel m t (x - y) * kernel m (1 - t) y

noncomputable def partials {n : ℕ} (f : Point n → ℝ) : List (Fin n) → Point n → ℝ
  | [], x => f x
  | h :: tail, x => deriv (fun u : ℝ => partials f tail (x + u • Pi.single h 1)) 0

noncomputable def coefficient {n : ℕ} (m i j : ℕ) (dirs : List (Fin n)) : ℝ :=
  ∫ t in (0 : ℝ)..1, t ^ i * (1 - t) ^ j * partials (convolution m t) dirs 0

noncomputable def potential (n m : ℕ) : Poly n :=
  -(MvPolynomial.X none) * (∑ h : Fin n, MvPolynomial.X (some h) ^ 2) ^ m

noncomputable def derivativePoly {n : ℕ} (m : ℕ) : List (Fin n) → Poly n
  | [] => 1
  | h :: tail =>
    let p := derivativePoly m tail
    MvPolynomial.pderiv (some h) p + p * MvPolynomial.pderiv (some h) (potential n m)

noncomputable def betaNat (a b : ℕ) : ℝ :=
  (a.factorial : ℝ) * b.factorial / (a + b + 1).factorial

noncomputable def moment {n : ℕ} (m : ℕ) (a : Fin n → ℕ) : ℝ :=
  if ∀ h, Even (a h) then
    let d : ℝ := ((n : ℝ) + ∑ h, (a h : ℝ)) / 2
    Real.Gamma (d / m) / ((m : ℝ) * Real.Gamma d) *
      ∏ h, Real.Gamma (((a h : ℝ) + 1) / 2)
  else 0

noncomputable def explicitValue {n : ℕ} (m i j : ℕ) (dirs : List (Fin n)) : ℝ :=
  let p := derivativePoly m dirs
  ∑ d ∈ p.support, MvPolynomial.coeff d p * betaNat (i + d none) j *
    moment m (fun h => d (some h))

theorem main :
    ∀ (n m i j : ℕ), 0 < n → 0 < m → ∀ dirs : List (Fin n),
      coefficient m i j dirs = explicitValue m i j dirs := by
  sorry

end OMA.S_mo_252651
