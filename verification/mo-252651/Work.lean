import OMAStatements.S_mo_252651
import Mathlib

/-! Explicit super-Gaussian convolution coefficients, after Matthias Ludewig, MathOverflow 252651.
Credit: @AnkeE347. Source: https://mathoverflow.net/questions/252651
-/

/- Module Polynomial -/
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
    simpa only [polyEval, map_add] using hp.fun_add hq
  | mul_X p j hp =>
    simpa only [polyEval, MvPolynomial.pderiv_mul, map_add, map_mul]
      using hp.fun_mul (hX j)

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

/-- Derivative of the actual integrand, leaving the integration variable fixed. -/
theorem hasDerivAt_shifted_integrand {n : ℕ} (m : ℕ) (t : ℝ)
    (x y : Point n) (h : Fin n) (dirs : List (Fin n)) (u : ℝ) :
    HasDerivAt (fun v : ℝ =>
      polyEval t ((x + v • Pi.single h 1) - y) (derivativePoly m dirs) *
        kernel m t ((x + v • Pi.single h 1) - y) * kernel m (1-t) y)
      (polyEval t ((x + u • Pi.single h 1) - y) (derivativePoly m (h :: dirs)) *
        kernel m t ((x + u • Pi.single h 1) - y) * kernel m (1-t) y) u := by
  have shift (v : ℝ) : (x + v • Pi.single h 1) - y = (x - y) + v • Pi.single h 1 := by abel
  simpa only [shift, derivativePoly] using
    (hasDerivAt_poly_kernel m t (x-y) h (derivativePoly m dirs) u).mul_const (kernel m (1-t) y)

end MO252651

/- Module Beta -/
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
  field_simp [hfac, hsum]
  ring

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
        change t ^ a * (1 - t) ^ (b + 1) = t ^ a * (1 - t) ^ b - t ^ (a + 1) * (1 - t) ^ b
        rw [pow_succ (1 - t) b, pow_succ t a]
        ring
      _ = (∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ b) -
          (∫ t in (0 : ℝ)..1, t ^ (a + 1) * (1 - t) ^ b) :=
        intervalIntegral.integral_sub (hint a) (hint (a + 1))
      _ = betaNat a (b + 1) := by rw [ih a, ih (a + 1), betaNat_step]

end OMA.S_mo_252651

/- Module Moments -/
open MeasureTheory Set
open scoped BigOperators

namespace MO252651

private theorem neg_one_lt_cast (k : ℕ) : (-1 : ℝ) < (k : ℝ) :=
  lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg k)

/-- Integrating a homogeneous monomial in the radial variable. -/
theorem radial_nat_integral (k m : ℕ) (hm : 0 < m) :
    (∫ r : ℝ in Ioi 0, r ^ k * Real.exp (-(r ^ (2*m)))) =
      Real.Gamma (((k : ℝ) + 1) / (2*(m : ℝ))) / (2*(m : ℝ)) := by
  have h := integral_rpow_mul_exp_neg_rpow
    (p := ((2*m : ℕ) : ℝ)) (q := (k : ℝ)) (by positivity) (neg_one_lt_cast k)
  simp only [Real.rpow_natCast] at h
  push_cast at h
  convert h using 1
  ring

theorem radial_nat_integrable (k m : ℕ) (hm : 0 < m) :
    IntegrableOn (fun r : ℝ => r ^ k * Real.exp (-(r ^ (2*m)))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_rpow (s := (k:ℝ)) (p := ((2*m:ℕ):ℝ))
    (neg_one_lt_cast k) (by positivity)
  simpa only [Real.rpow_natCast] using h

/-- Orthogonality of odd moments, and evaluation of even moments, on the line. -/
theorem gaussian_line_moment (k : ℕ) :
    (∫ x : ℝ, x ^ k * Real.exp (-(x^2))) =
    if Even k then Real.Gamma (((k:ℝ)+1)/2) else 0 := by
  let f : ℝ → ℝ := fun x => x ^ k * Real.exp (-(x^2))
  have hI : Integrable f := by
    simpa [f, Real.rpow_natCast] using
      (integrable_rpow_mul_exp_neg_mul_sq (b := (1:ℝ)) (by norm_num) (s := (k:ℝ)) (neg_one_lt_cast k))
  change (∫ x : ℝ, f x) = _
  have hleft : (∫ x : ℝ in Iic 0, f x) = ∫ x : ℝ in Ioi 0, f (-x) := by
    simpa only [neg_zero] using (integral_comp_neg_Ioi 0 f).symm
  rw [← integral_add_compl (s := Ioi (0:ℝ)) measurableSet_Ioi hI, compl_Ioi, hleft]
  by_cases he : Even k
  · rw [if_pos he]
    have e (x : ℝ) : f (-x) = f x := by simp [f, he.neg_pow]
    simp_rw [e]
    have hr : (∫ x : ℝ in Ioi 0, f x) = Real.Gamma (((k:ℝ)+1)/2) / 2 := by
      simpa [f] using radial_nat_integral k 1 (by decide)
    rw [hr]
    ring
  · rw [if_neg he]
    have ho : Odd k := Nat.not_even_iff_odd.mp he
    have e (x : ℝ) : f (-x) = - f x := by simp [f, ho.neg_pow]
    simp_rw [e]
    rw [integral_neg, add_neg_cancel]

/-- The Cartesian Gaussian gives the angular normalisation in arbitrary dimension. -/
theorem gaussian_monomial_integrable {n : ℕ} (a : Fin n → ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : Fin n → ℝ => (∏ i, x i ^ a i) * Real.exp (-b * ∑ i, x i ^ 2)) := by
  have hline (i : Fin n) : Integrable (fun x : ℝ => x ^ a i * Real.exp (-b * x ^ 2)) := by
    simpa only [Real.rpow_natCast] using
      (integrable_rpow_mul_exp_neg_mul_sq hb (s := (a i : ℝ)) (neg_one_lt_cast (a i)))
  have hp : Integrable (fun x : Fin n → ℝ => ∏ i, (x i ^ a i * Real.exp (-b*x i^2))) :=
    Integrable.fintype_prod hline
  apply hp.congr (Filter.Eventually.of_forall ?_)
  intro x
  change (∏ i, (x i ^ a i * Real.exp (-b * x i ^ 2))) =
    (∏ i, x i ^ a i) * Real.exp (-b * ∑ i, x i ^ 2)
  rw [Finset.prod_mul_distrib, Finset.mul_sum, Real.exp_sum]

/-- The explicit Cartesian integral separates into line moments. -/
theorem gaussian_monomial_integral {n : ℕ} (a : Fin n → ℕ) :
    (∫ x : Fin n → ℝ, (∏ i, x i ^ a i) * Real.exp (-(∑ i, x i ^ 2))) =
    if ∀ i, Even (a i) then ∏ i, Real.Gamma (((a i:ℝ)+1)/2) else 0 := by
  classical
  have hf (x : Fin n → ℝ) : (∏ i, x i ^ a i) * Real.exp (-(∑ i, x i ^ 2)) =
      ∏ i, (x i ^ a i * Real.exp (-(x i ^ 2))) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum, Finset.prod_mul_distrib]
  simp_rw [hf]
  rw [integral_fin_nat_prod_volume_eq_prod (fun i x => x ^ a i * Real.exp (-(x^2)))]
  simp_rw [gaussian_line_moment]
  by_cases he : ∀ i, Even (a i)
  · simp [he]
  · rw [if_neg he]
    obtain ⟨i, hi⟩ := not_forall.mp he
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

end MO252651

/- Module Bounds -/
open MeasureTheory OMA.S_mo_252651
open scoped BigOperators

namespace MO252651

private noncomputable def energy {n : ℕ} (z : Point n) : ℝ := ∑ i, z i ^ 2

private theorem energy_nonnegative {n : ℕ} (z : Point n) : 0 ≤ energy z :=
  Finset.sum_nonneg (fun i _ => sq_nonneg (z i))

private theorem energy_le_power_add_one {n m : ℕ} (hm : 0 < m) (z : Point n) :
    energy z ≤ (energy z) ^ m + 1 := by
  by_cases h : 1 ≤ energy z
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have hpow : 1 ≤ energy z ^ k := one_le_pow₀ h
    rw [pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_right hpow (energy_nonnegative z)]
  · linarith [pow_nonneg (energy_nonnegative z) m]

private theorem coordinate_bound {m n : ℕ} (hm : 0 < m) (t : ℝ) (j : Option (Fin n))
    {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Point n,
      ‖j.elim t z‖ ≤ C * Real.exp (a * energy z ^ m) := by
  refine ⟨|t| + 2 + a⁻¹, by positivity, ?_⟩
  intro z
  let E := energy z ^ m
  have hE : 0 ≤ E := pow_nonneg (energy_nonnegative z) _
  have hexp : 1 ≤ Real.exp (a * E) := Real.one_le_exp_iff.mpr (mul_nonneg ha.le hE)
  have hlin : a * E ≤ Real.exp (a * E) := by linarith [Real.add_one_le_exp (a * E)]
  have hEexp : E ≤ a⁻¹ * Real.exp (a * E) := by
    calc
      E = a⁻¹ * (a * E) := by rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hlin (inv_nonneg.mpr ha.le)
  have htotal : |t| + 2 + E ≤ (|t| + 2 + a⁻¹) * Real.exp (a * E) := by
    nlinarith only [mul_le_mul_of_nonneg_left hexp (show 0 ≤ |t| + 2 by positivity), hEexp]
  change ‖j.elim t z‖ ≤ (|t| + 2 + a⁻¹) * Real.exp (a * E)
  apply le_trans _ htotal
  cases j with
  | none => change |t| ≤ _; linarith only [hE]
  | some i =>
    change |z i| ≤ _
    have hi : z i ^ 2 ≤ energy z :=
      Finset.single_le_sum (f := fun i => z i ^ 2) (fun i _ => sq_nonneg (z i)) (Finset.mem_univ i)
    have hab : |z i| ≤ 1 + z i ^ 2 := by
      rcases le_total 0 (z i) with h | h
      · rw [abs_of_nonneg h]
        nlinarith only [sq_nonneg (z i - 1/2)]
      · rw [abs_of_nonpos h]
        nlinarith only [sq_nonneg (z i + 1/2)]
    have h := energy_le_power_add_one hm z
    change energy z ≤ E + 1 at h
    linarith only [hab, h, hi, abs_nonneg t]

private theorem polynomial_growth {m n : ℕ} (hm : 0 < m) (t : ℝ) (p : Poly n) :
    ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Point n,
      ‖MvPolynomial.eval (fun j : Option (Fin n) => j.elim t z) p‖ ≤
        C * Real.exp (a * energy z ^ m) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    intro a ha
    refine ⟨‖c‖, norm_nonneg _, fun z => ?_⟩
    rw [MvPolynomial.eval_C]
    have he := Real.one_le_exp_iff.mpr (mul_nonneg ha.le (pow_nonneg (energy_nonnegative z) m))
    simpa only [mul_one] using mul_le_mul_of_nonneg_left he (norm_nonneg c)
  | add p q ih jh =>
    intro a ha
    obtain ⟨P, hp, hP⟩ := ih a ha
    obtain ⟨Q, hq, hQ⟩ := jh a ha
    refine ⟨P+Q, add_nonneg hp hq, fun z => ?_⟩
    rw [map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hP z) (hQ z))
  | mul_X p j ih =>
    intro a ha
    have ha' : 0 < a / 2 := half_pos ha
    obtain ⟨P, hp, hP⟩ := ih (a/2) ha'
    obtain ⟨Q, hq, hQ⟩ := coordinate_bound hm t j ha'
    refine ⟨P*Q, mul_nonneg hp hq, fun z => ?_⟩
    rw [map_mul, norm_mul, MvPolynomial.eval_X]
    calc
      _ ≤ (P * Real.exp (a/2 * energy z ^ m)) * (Q * Real.exp (a/2 * energy z ^ m)) :=
        mul_le_mul (hP z) (hQ z) (norm_nonneg _) (mul_nonneg hp (Real.exp_pos _).le)
      _ = P * Q * (Real.exp (a/2 * energy z ^ m) * Real.exp (a/2 * energy z ^ m)) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring

theorem poly_kernel_bounded {n m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) (p : Poly n) :
    ∃ C : ℝ, ∀ z : Point n,
      ‖MvPolynomial.eval (fun j : Option (Fin n) => j.elim t z) p * kernel m t z‖ ≤ C := by
  obtain ⟨C, _, hC⟩ := polynomial_growth hm t p t ht
  refine ⟨C, fun z => ?_⟩
  change ‖_ * Real.exp (-t * energy z ^ m)‖ ≤ C
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc
    _ ≤ (C * Real.exp (t * energy z ^ m)) * Real.exp (-t * energy z ^ m) :=
      mul_le_mul_of_nonneg_right (hC z) (Real.exp_pos _).le
    _ = C := by rw [mul_assoc, ← Real.exp_add]; simp

theorem kernel_integrable {n m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    Integrable (kernel (n:=n) m t) := by
  have hg : Integrable (fun z : Point n => ∏ i, Real.exp (-t * z i ^ 2)) :=
    Integrable.fintype_prod (fun _ : Fin n => integrable_exp_neg_mul_sq ht)
  have hd : Integrable (fun z : Point n => Real.exp t * ∏ i, Real.exp (-t * z i ^ 2)) :=
    hg.const_mul _
  apply hd.mono'
  · exact (show Continuous (kernel (n:=n) m t) by unfold kernel; fun_prop).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro z
    have h := energy_le_power_add_one hm z
    change ‖Real.exp (-t * energy z ^ m)‖ ≤ _
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_sum, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [← Finset.mul_sum]
    change -t * energy z ^ m ≤ t + -t * energy z
    linarith only [mul_le_mul_of_nonneg_left h ht.le]

end MO252651

/- Module Derivatives -/
open MeasureTheory Filter OMA.S_mo_252651
open scoped Topology

namespace MO252651

private theorem continuous_spatial_eval {n : ℕ} (t : ℝ) (p : Poly n) :
    Continuous (fun z : Point n => polyEval t z p) := by
  have hvars : Continuous (fun (z : Point n) (a : Option (Fin n)) => a.elim t z) := by
    apply continuous_pi
    intro a
    cases a with
    | none => exact continuous_const
    | some h => exact continuous_apply h
  exact (MvPolynomial.continuous_eval p).comp hvars

private theorem continuous_radial_kernel {n : ℕ} (m : ℕ) (t : ℝ) :
    Continuous (kernel (n := n) m t) := by
  unfold kernel
  fun_prop

/-- Move one coordinate derivative through a convolution. The integrable majorant
is a global bound on the differentiated factor times the absolute value of the other
factor, so it applies uniformly to every translation. -/
private theorem deriv_convolution_coordinate {n : ℕ} (x v : Point n)
    {f df g : Point n → ℝ} (hf : Continuous f) (hdf : Continuous df)
    (hg : Continuous g) (hgi : Integrable g)
    (hbf : ∃ C : ℝ, ∀ z, ‖f z‖ ≤ C)
    (hbdf : ∃ C : ℝ, ∀ z, ‖df z‖ ≤ C)
    (hd : ∀ z u, HasDerivAt (fun a : ℝ => f (z + a • v)) (df (z + u • v)) u) :
    deriv (fun u : ℝ => ∫ y : Point n, f ((x + u • v) - y) * g y) 0 =
      ∫ y : Point n, df (x - y) * g y := by
  obtain ⟨Cf, hCf⟩ := hbf
  obtain ⟨Cd, hCd⟩ := hbdf
  let F := fun (u : ℝ) (y : Point n) => f ((x-y) + u • v) * g y
  let D := fun (u : ℝ) (y : Point n) => df ((x-y) + u • v) * g y
  have htranslate (u : ℝ) : Continuous (fun y : Point n => (x-y) + u • v) :=
    (continuous_const.sub continuous_id).add continuous_const
  have hcF (u : ℝ) : Continuous (F u) := (hf.comp (htranslate u)).mul hg
  have hcD (u : ℝ) : Continuous (D u) := (hdf.comp (htranslate u)).mul hg
  have hFint : Integrable (F 0) := by
    apply (hgi.norm.const_mul Cf).mono' (hcF 0).aestronglyMeasurable
    exact Eventually.of_forall fun y => by
      dsimp only [F]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hCf _) (norm_nonneg _)
  have hbound : ∀ᵐ y : Point n, ∀ u ∈ (Set.univ : Set ℝ), ‖D u y‖ ≤ Cd * ‖g y‖ :=
    Eventually.of_forall fun y u _ => by
      dsimp only [D]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hCd _) (norm_nonneg _)
  have hdiff : ∀ᵐ y : Point n, ∀ u ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun a => F a y) (D u y) u :=
    Eventually.of_forall fun y u _ => (hd (x-y) u).mul_const (g y)
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (x₀ := (0 : ℝ)) (s := Set.univ) (F := F) (F' := D)
    Filter.univ_mem (Eventually.of_forall fun u => (hcF u).aestronglyMeasurable)
    hFint (hcD 0).aestronglyMeasurable hbound (hgi.norm.const_mul Cd) hdiff).2.deriv
  have hmove (u : ℝ) (y : Point n) : (x + u • v) - y = (x-y) + u • v := by abel
  simpa only [F, D, hmove, zero_smul, add_zero] using hder

/-- Actual mixed partials of the convolution, in the list order of the submitted
statement. Both endpoints in the time parameter can be discarded by the outer integral. -/
theorem partials_convolution {n m : ℕ} (hm : 0 < m) {t : ℝ}
    (ht : 0 < t) (ht' : t < 1) (dirs : List (Fin n)) (x : Point n) :
    partials (convolution m t) dirs x =
      ∫ y : Point n, (polyEval t (x-y) (derivativePoly m dirs) * kernel m t (x-y)) *
        kernel m (1-t) y := by
  induction dirs generalizing x with
  | nil => simp [partials, OMA.S_mo_252651.convolution, derivativePoly, polyEval]
  | cons h tail ih =>
    change deriv (fun u : ℝ => partials (convolution m t) tail (x + u • Pi.single h 1)) 0 = _
    simp_rw [ih]
    let v : Point n := Pi.single h 1
    let p := derivativePoly m tail
    let q := derivativePoly m (h :: tail)
    apply deriv_convolution_coordinate (x := x) (v := v)
      (f := fun z => polyEval t z p * kernel m t z)
      (df := fun z => polyEval t z q * kernel m t z)
      (g := kernel m (1-t))
    · exact (continuous_spatial_eval t p).mul (continuous_radial_kernel m t)
    · exact (continuous_spatial_eval t q).mul (continuous_radial_kernel m t)
    · exact continuous_radial_kernel m (1-t)
    · exact kernel_integrable hm (sub_pos.mpr ht')
    · exact poly_kernel_bounded hm ht p
    · exact poly_kernel_bounded hm ht q
    · exact fun z u => hasDerivAt_poly_kernel m t z h p u

end MO252651

/- Module Radial -/
namespace MO252651

open MeasureTheory Set Metric
open scoped BigOperators

/-- The angular factor is independent of the radial profile, including when it vanishes. -/
theorem integral_homogeneous_radial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (k : ℕ) (P : E → ℝ) (g : ℝ → ℝ)
    (hP : ∀ (r : ℝ) (u : E), P (r • u) = r ^ k * P u) :
    (∫ x, P x * g ‖x‖ ∂μ) =
      (∫ w : sphere (0 : E) 1, P w ∂μ.toSphere) *
      ∫ r : ℝ in Ioi 0, r ^ (Module.finrank ℝ E - 1 + k) * g r := by
  let G : sphere (0 : E) 1 × Ioi (0 : ℝ) → ℝ :=
    fun v => P v.1 * ((v.2 : ℝ) ^ k * g v.2)
  have hG (x : ({0}ᶜ : Set E)) :
      P x * g ‖(x : E)‖ = G (homeomorphUnitSphereProd E x) := by
    obtain ⟨⟨w,r⟩,rfl⟩ := (homeomorphUnitSphereProd E).symm.surjective x
    simp only [Homeomorph.apply_symm_apply, homeomorphUnitSphereProd_symm_apply_coe,
      hP, norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < (r : ℝ) from r.2),
      mem_sphere_zero_iff_norm.mp w.2, mul_one, G]
    ring
  have hR :
      (∫ r : Ioi (0 : ℝ), (r : ℝ)^k * g r ∂Measure.volumeIoiPow (Module.finrank ℝ E - 1)) =
        ∫ r : ℝ in Ioi 0, r ^ (Module.finrank ℝ E - 1 + k) * g r := by
    simp only [Measure.volumeIoiPow, ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul]
    · rw [integral_subtype_comap measurableSet_Ioi
        (fun x : ℝ => Real.toNNReal (x ^ (Module.finrank ℝ E - 1)) • (x^k * g x))]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      change Real.toNNReal (r ^ (Module.finrank ℝ E - 1)) • (r ^ k * g r) =
        r ^ (Module.finrank ℝ E - 1 + k) * g r
      rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.out.le _), smul_eq_mul, pow_add]
      ring
    · exact (measurable_subtype_coe.pow_const _).real_toNNReal
  calc
    _ = ∫ x : ({0}ᶜ : Set E), P (x : E) * g ‖(x : E)‖ ∂(μ.comap (↑)) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl
        (fun x : E => P x * g ‖x‖), restrict_compl_singleton]
    _ = ∫ x : ({0}ᶜ : Set E), G (homeomorphUnitSphereProd E x) ∂(μ.comap (↑)) :=
      integral_congr_ae (Filter.Eventually.of_forall hG)
    _ = ∫ z, G z ∂μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1)) :=
      μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
        (Homeomorph.measurableEmbedding _) G
    _ = _ := by
      change (∫ z, P (z.1 : E) * ((z.2 : ℝ)^k * g z.2)
        ∂μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) = _
      rw [integral_prod_mul (fun w : sphere (0 : E) 1 => P w)
        (fun r : Ioi (0 : ℝ) => (r : ℝ)^k * g r), hR]

private abbrev RadialSpace (n : ℕ) := EuclideanSpace ℝ (Fin n)

private def monomE {n : ℕ} (a : Fin n → ℕ) (x : RadialSpace n) := ∏ i, (x i) ^ a i

private theorem monomE_smul {n : ℕ} (a : Fin n → ℕ) (r : ℝ) (x : RadialSpace n) :
    monomE a (r • x) = r ^ (∑ i, a i) * monomE a x := by
  simp only [monomE, PiLp.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

private theorem monomE_bound {n : ℕ} (a : Fin n → ℕ) (x : RadialSpace n) :
    ‖monomE a x‖ ≤ ‖x‖ ^ (∑ i, a i) := by
  unfold monomE
  rw [norm_prod]
  simp only [norm_pow, ← Finset.prod_pow_eq_pow_sum Finset.univ a ‖x‖]
  exact Finset.prod_le_prod (fun i _ => pow_nonneg (norm_nonneg _) _)
    (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le x i) (a i))

private theorem transfer_monomial_integral {n : ℕ} (a : Fin n → ℕ) (m : ℕ) :
    (∫ x : Fin n → ℝ, (∏ i, x i ^ a i) * Real.exp (-((∑ i, x i ^ 2) ^ m))) =
    ∫ x : RadialSpace n, monomE a x * Real.exp (-(‖x‖ ^ (2*m))) := by
  let F : (Fin n → ℝ) → ℝ := fun x => (∏ i, x i ^ a i) * Real.exp (-((∑ i, x i ^ 2) ^ m))
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).integral_comp
    (MeasurableEquiv.measurableEmbedding _) F
  change (∫ x, F x) = _
  rw [← h]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  change (∏ i, x i ^ a i) * Real.exp (-((∑ i, x i ^ 2) ^ m)) =
    (∏ i, x i ^ a i) * Real.exp (-(‖x‖ ^ (2*m)))
  rw [← EuclideanSpace.real_norm_sq_eq, pow_mul]

private theorem polar_monomial_value {n : ℕ} (hn : 0 < n) (a : Fin n → ℕ)
    (m : ℕ) (hm : 0 < m) :
    (∫ x : RadialSpace n, monomE a x * Real.exp (-(‖x‖ ^ (2*m)))) =
      (∫ w : sphere (0 : RadialSpace n) 1, monomE a w ∂(volume : Measure (RadialSpace n)).toSphere) *
      (Real.Gamma ((((n : ℝ) + ∑ i, (a i : ℝ)) / (2*(m : ℝ)))) / (2*(m : ℝ))) := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hd : ((n - 1 + ∑ i, a i : ℕ) : ℝ) + 1 = (n : ℝ) + ∑ i, (a i : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Nat.cast_sum]
    ring
  rw [integral_homogeneous_radial (volume : Measure (RadialSpace n)) (∑ i, a i)
    (monomE a) (fun r => Real.exp (-(r ^ (2*m)))) (monomE_smul a)]
  simp only [finrank_euclideanSpace_fin]
  rw [radial_nat_integral _ m hm, hd]

/-- Positive radial moments differ from Gaussian moments by an explicit factor,
even for a monomial with odd coordinates and hence zero Gaussian integral. -/
theorem radial_moment_ratio {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (a : Fin n → ℕ) :
    (∫ x : Fin n → ℝ, (∏ i, x i ^ a i) * Real.exp (-((∑ i, x i ^ 2) ^ m))) =
      (let d : ℝ := ((n : ℝ) + ∑ i, (a i : ℝ)) / 2
       Real.Gamma (d / (m : ℝ)) / ((m : ℝ) * Real.Gamma d)) *
      (∫ x : Fin n → ℝ, (∏ i, x i ^ a i) * Real.exp (-(∑ i, x i ^ 2))) := by
  have h₁ := transfer_monomial_integral a 1
  simp only [pow_one, mul_one] at h₁
  rw [transfer_monomial_integral a m, h₁, polar_monomial_value hn a m hm]
  have h₂ := polar_monomial_value hn a 1 (by decide)
  simp only [mul_one, Nat.cast_one] at h₂
  rw [h₂]
  have hd : 0 < ((n : ℝ) + ∑ i, (a i : ℝ)) / 2 := by positivity
  have hΓ := (Real.Gamma_pos_of_pos hd).ne'
  have hm' : (m : ℝ) ≠ 0 := by positivity
  dsimp only
  rw [div_div]
  field_simp [hΓ, hm']

/-- Absolute integrability of every Cartesian monomial against the radial weight. -/
theorem radial_monomial_integrable {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (a : Fin n → ℕ) :
    Integrable (fun x : Fin n → ℝ => (∏ i, x i ^ a i) * Real.exp (-((∑ i, x i ^ 2)^m))) := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let F : (Fin n → ℝ) → ℝ := fun x => (∏ i, x i ^ a i) * Real.exp (-((∑ i, x i ^ 2)^m))
  change Integrable F
  apply ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _)).mp
  have bound : Integrable (fun x : RadialSpace n =>
      ‖x‖^(∑ i, a i) * Real.exp (-(‖x‖^(2*m)))) := by
    apply (integrable_fun_norm_addHaar (volume : Measure (RadialSpace n))
      (f := fun r => r^(∑ i, a i) * Real.exp (-(r^(2*m))))).2
    simpa only [finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc, ← pow_add] using
      radial_nat_integrable (n - 1 + ∑ i, a i) m hm
  apply bound.mono'
  · dsimp [F, Function.comp_def]
    fun_prop
  · apply Filter.Eventually.of_forall
    intro x
    change ‖monomE a x * Real.exp (-((∑ i, x i ^ 2)^m))‖ ≤ _
    rw [← EuclideanSpace.real_norm_sq_eq, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, pow_mul]
    exact mul_le_mul_of_nonneg_right (monomE_bound a x) (Real.exp_pos _).le

open OMA.S_mo_252651

theorem super_moment_integrable {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (a : Fin n → ℕ) :
    Integrable (fun y : Point n => (∏ h, y h ^ a h) * kernel m 1 y) := by
  simpa [kernel] using radial_monomial_integrable hn hm a

theorem super_moment {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (a : Fin n → ℕ) :
    (∫ y : Point n, (∏ h, y h ^ a h) * kernel m 1 y) = moment m a := by
  simp only [kernel, neg_one_mul]
  rw [radial_moment_ratio hn hm a, gaussian_monomial_integral]
  by_cases he : ∀ i, Even (a i) <;> simp [moment, he]

end MO252651

/- Module Expansion -/
namespace MO252651

open OMA.S_mo_252651 MeasureTheory
open scoped BigOperators

/-- Integrate the polynomial over its finite monomial support. The distinguished
variable is held at time `t`, and only the spatial variables are integrated. -/
theorem integral_poly_kernel {n m : ℕ} (t : ℝ) (p : Poly n)
    (hint : ∀ a : Fin n → ℕ,
      Integrable (fun y : Point n => (∏ h, y h ^ a h) * kernel m 1 y))
    (hval : ∀ a : Fin n → ℕ,
      (∫ y : Point n, (∏ h, y h ^ a h) * kernel m 1 y) = moment m a) :
    (∫ y : Point n, polyEval t y p * kernel m 1 y) =
      ∑ d ∈ p.support, (MvPolynomial.coeff d p * t ^ d none) *
        moment m (fun h => d (some h)) := by
  classical
  let term (d : Option (Fin n) →₀ ℕ) (y : Point n) : ℝ :=
    (MvPolynomial.coeff d p * t ^ d none) *
      ((∏ h, y h ^ d (some h)) * kernel m 1 y)
  have split (y : Point n) :
      polyEval t y p * kernel m 1 y = ∑ d ∈ p.support, term d y := by
    rw [polyEval, MvPolynomial.eval_eq', Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    rw [Fintype.prod_option]
    dsimp only [term, Option.elim]
    ring
  have integrable_term (d : Option (Fin n) →₀ ℕ) : Integrable (term d) :=
    (hint (fun h => d (some h))).const_mul _
  simp_rw [split]
  rw [MeasureTheory.integral_finsetSum p.support (fun d _ => integrable_term d)]
  apply Finset.sum_congr rfl
  intro d _
  change (∫ y : Point n, (MvPolynomial.coeff d p * t ^ d none) *
    ((∏ h, y h ^ d (some h)) * kernel m 1 y)) = _
  rw [MeasureTheory.integral_const_mul, hval (fun h => d (some h))]

end MO252651

/- Module Finish -/
namespace MO252651

open MeasureTheory OMA.S_mo_252651
open scoped BigOperators

private theorem kernel_neg {n : ℕ} (m : ℕ) (t : ℝ) (y : Point n) :
    kernel m t (-y) = kernel m t y := by
  simp [kernel, Pi.neg_apply]

private theorem kernel_mul_complement {n : ℕ} (m : ℕ) (t : ℝ) (y : Point n) :
    kernel m t y * kernel m (1 - t) y = kernel m 1 y := by
  unfold kernel
  rw [← Real.exp_add]
  congr 1
  ring

/-- Reflection removes the minus sign in the argument of the polynomial. -/
private theorem origin_value {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (dirs : List (Fin n)) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    partials (convolution m t) dirs 0 =
      ∑ d ∈ (derivativePoly m dirs).support,
        (MvPolynomial.coeff d (derivativePoly m dirs) * t ^ d none) *
          moment m (fun h => d (some h)) := by
  let p := derivativePoly m dirs
  rw [partials_convolution hm ht ht']
  calc
    _ = ∫ y : Point n, polyEval t (-y) p * kernel m 1 (-y) := by
      apply integral_congr_ae
      filter_upwards with y
      simp only [zero_sub, kernel_neg, mul_assoc, kernel_mul_complement, p]
    _ = ∫ y : Point n, polyEval t y p * kernel m 1 y :=
      integral_neg_eq_self (fun y : Point n => polyEval t y p * kernel m 1 y) volume
    _ = _ := integral_poly_kernel t p (super_moment_integrable hn hm) (super_moment hn hm)

/-- Integration in t evaluates each monomial by its beta integral. -/
theorem coefficients_formula {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (i j : ℕ) (dirs : List (Fin n)) :
    coefficient m i j dirs = explicitValue m i j dirs := by
  classical
  let p := derivativePoly m dirs
  let coeff (d : Option (Fin n) →₀ ℕ) :=
    MvPolynomial.coeff d p * moment m (fun h => d (some h))
  let f (d : Option (Fin n) →₀ ℕ) (t : ℝ) :=
    coeff d * (t ^ (i + d none) * (1 - t) ^ j)
  have hi (d : Option (Fin n) →₀ ℕ) :
      IntervalIntegrable (f d) volume 0 1 := by
    apply Continuous.intervalIntegrable
    dsimp only [f]
    fun_prop
  unfold coefficient
  calc
    _ = ∫ t in (0 : ℝ)..1, ∑ d ∈ p.support, f d t := by
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro t ht
      change t ^ i * (1 - t) ^ j * partials (convolution m t) dirs 0 = ∑ d ∈ p.support, f d t
      rw [origin_value hn hm dirs ht.1 ht.2, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      dsimp only [f, coeff, p]
      rw [pow_add]
      ring
    _ = ∑ d ∈ p.support, ∫ t in (0 : ℝ)..1, f d t :=
      intervalIntegral.integral_finsetSum (fun d _ => hi d)
    _ = _ := by
      unfold explicitValue
      apply Finset.sum_congr rfl
      intro d _
      change (∫ t in (0 : ℝ)..1, coeff d * (t ^ (i + d none) * (1-t)^j)) = _
      rw [intervalIntegral.integral_const_mul, integral_betaNat]
      dsimp only [coeff, p]
      ring

end MO252651

theorem OMA.solution : type_of% @OMA.S_mo_252651.main := by
  intro n m i j hn hm dirs
  exact MO252651.coefficients_formula hn hm i j dirs

#print axioms OMA.solution
