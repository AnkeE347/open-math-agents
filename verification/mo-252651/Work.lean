import OMAStatements.S_mo_252651
import Mathlib

/- Polynomial -/
namespace MO252651

open OMA.S_mo_252651

/-- Evaluate the distinguished variable at time `t` and the remaining variables at `z`. -/
noncomputable def polyEval {n : ℕ} (t : ℝ) (z : Point n) (p : Poly n) : ℝ :=
  MvPolynomial.eval (fun j : Option (Fin n) => j.elim t z) p

/-- Differentiating an evaluated polynomial on a coordinate line is its formal partial derivative. -/
theorem hasDerivAt_polyEval {n : ℕ} (t : ℝ) (z : Point n)
    (h : Fin n) (p : Poly n) (u : ℝ) :
    HasDerivAt (fun v : ℝ => polyEval t (z + v • Pi.single h 1) p)
      (polyEval t (z + u • Pi.single h 1) (MvPolynomial.pderiv (some h) p)) u := by
  classical
  have hX (j : Option (Fin n)) :
      HasDerivAt (fun v : ℝ => polyEval t (z + v • Pi.single h 1) (MvPolynomial.X j))
        (polyEval t (z + u • Pi.single h 1)
          (MvPolynomial.pderiv (some h) (MvPolynomial.X j))) u := by
    cases j with
    | none =>
      simpa [polyEval, MvPolynomial.pderiv_X_of_ne] using
        (hasDerivAt_const u t)
    | some k =>
      by_cases hk : k = h
      · subst k
        simpa [polyEval, MvPolynomial.pderiv_X_self, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul] using ((hasDerivAt_id u).const_add (z h))
      · have hn : (some k : Option (Fin n)) ≠ some h := by simpa using hk
        simpa [polyEval, MvPolynomial.pderiv_X_of_ne hn, Pi.add_apply, Pi.smul_apply,
          Pi.single_apply, hk, Ne.symm hk, smul_eq_mul] using (hasDerivAt_const u (z k))
  induction p using MvPolynomial.induction_on with
  | C r =>
    simpa [polyEval, MvPolynomial.pderiv_C] using (hasDerivAt_const u r)
  | add p q hp hq =>
    simpa only [polyEval, map_add, Pi.add_apply] using hp.add hq
  | mul_X p j hp =>
    simpa only [polyEval, MvPolynomial.pderiv_mul, map_add, map_mul, Pi.mul_apply]
      using hp.mul (hX j)

theorem kernel_eq_exp_polyEval {n : ℕ} (m : ℕ) (t : ℝ) (z : Point n) :
    kernel m t z = Real.exp (polyEval t z (potential n m)) := by
  simp [kernel, polyEval, potential]

/-- One coordinate derivative of a polynomial times the exponential kernel. -/
theorem hasDerivAt_poly_kernel {n : ℕ} (m : ℕ) (t : ℝ) (z : Point n) (h : Fin n)
    (p : Poly n) (u : ℝ) :
    HasDerivAt (fun v : ℝ =>
      polyEval t (z + v • Pi.single h 1) p * kernel m t (z + v • Pi.single h 1))
      (polyEval t (z + u • Pi.single h 1) (MvPolynomial.pderiv (some h) p +
          p * MvPolynomial.pderiv (some h) (potential n m)) *
        kernel m t (z + u • Pi.single h 1)) u := by
  have hp := hasDerivAt_polyEval t z h p u
  have hk := (hasDerivAt_polyEval t z h (potential n m) u).exp
  simp only [kernel_eq_exp_polyEval, polyEval, map_add, map_mul] at hp hk ⊢
  convert hp.mul hk using 1 <;> first | rfl | ring

/-- Iterating the one-coordinate identity in exactly the order of the given list. -/
theorem partials_kernel {n : ℕ} (m : ℕ) (t : ℝ) (dirs : List (Fin n)) (z : Point n) :
    partials (kernel m t) dirs z = polyEval t z (derivativePoly m dirs) * kernel m t z := by
  induction dirs generalizing z with
  | nil => simp [partials, derivativePoly, polyEval]
  | cons h dirs ih =>
    simp only [partials, ih]
    simpa [derivativePoly] using (hasDerivAt_poly_kernel m t z h (derivativePoly m dirs) 0).deriv

end MO252651

/- Beta -/
namespace OMA.S_mo_252651

private theorem betaNat_step (a b : ℕ) :
    betaNat a b - betaNat (a + 1) b = betaNat a (b + 1) := by
  unfold betaNat
  rw [show a + 1 + b + 1 = (a + b + 1) + 1 by omega,
    show a + (b + 1) + 1 = (a + b + 1) + 1 by omega,
    Nat.factorial_succ (a + b + 1), Nat.factorial_succ a, Nat.factorial_succ b]
  push_cast
  have hfac : ((a + b + 1).factorial : ℝ) ≠ 0 := by positivity
  have hsum : (a : ℝ) + b + 1 + 1 ≠ 0 := by positivity
  field_simp [hfac, hsum] <;> ring

/-- The natural-index beta integral used by the polynomial coefficient sum. -/
theorem integral_betaNat (a b : ℕ) :
    (∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ b) = betaNat a b := by
  induction b generalizing a with
  | zero =>
    rw [show (fun t : ℝ => t ^ a * (1 - t) ^ (0 : ℕ)) = (fun t => t ^ a) by
      funext t
      simp, integral_pow]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, betaNat,
      Nat.add_zero, Nat.factorial_zero, Nat.cast_one, mul_one, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add]
    have ha : (a.factorial : ℝ) ≠ 0 := by positivity
    have hp : (a : ℝ) + 1 ≠ 0 := by positivity
    field_simp [ha, hp] <;> ring
  | succ b ih =>
    have hint (k : ℕ) : IntervalIntegrable
        (fun t : ℝ => t ^ k * (1 - t) ^ b) MeasureTheory.volume 0 1 :=
      (show Continuous (fun t : ℝ => t ^ k * (1 - t) ^ b) by fun_prop).intervalIntegrable _ _
    calc
      (∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ (b + 1)) =
          ∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ b - t ^ (a + 1) * (1 - t) ^ b := by
        apply intervalIntegral.integral_congr
        intro t _
        rw [pow_succ, pow_succ t a]
        ring
      _ = (∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ b) -
          (∫ t in (0 : ℝ)..1, t ^ (a + 1) * (1 - t) ^ b) :=
        intervalIntegral.integral_sub (hint a) (hint (a + 1))
      _ = betaNat a (b + 1) := by rw [ih a, ih (a + 1), betaNat_step]

end OMA.S_mo_252651
