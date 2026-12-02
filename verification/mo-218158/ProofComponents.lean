import Mathlib

/- Development checks for MO 218158. -/

/- Mellin.lean -/
open MeasureTheory Set

namespace MO218158

/-- The Laplace moment that supplies each polylogarithm coefficient. -/
theorem scaled_gamma_moment {s b : ℝ} (hs : -1 < s) (hb : 0 < b) :
    (∫ x : ℝ in Ioi 0, Real.exp (-(b * x)) * x ^ s) =
      Real.Gamma (s + 1) / b ^ (s + 1) := by
  let f : ℝ → ℝ := fun x => Real.exp (-x) * x ^ s
  have hgamma : (∫ x : ℝ in Ioi 0, f x) = Real.Gamma (s + 1) := by
    simpa [f] using (Real.Gamma_eq_integral (show 0 < s + 1 by linarith)).symm
  have hfactor : (∫ x : ℝ in Ioi 0, f (b * x)) =
      b ^ s * (∫ x : ℝ in Ioi 0, Real.exp (-(b * x)) * x ^ s) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp [f]
    rw [Real.mul_rpow hb.le (le_of_lt hx)]
    ring
  have hscale := integral_comp_mul_left_Ioi' f 0 hb
  rw [smul_eq_mul, mul_zero, hfactor, hgamma] at hscale
  apply (eq_div_iff (Real.rpow_pos_of_pos hb _).ne').2
  rw [Real.rpow_add hb, Real.rpow_one]
  calc
    _ = b * (b ^ s * (∫ x : ℝ in Ioi 0, Real.exp (-(b * x)) * x ^ s)) := by ring
    _ = _ := hscale

/-- Write the defining polylogarithm series as a sum of individually integrated terms.
This coefficient identity also holds away from the disk of convergence. -/
theorem polylog_sum_of_moments {s : ℝ} (hs : -1 < s) (z : ℂ) :
    (∑' n : ℕ, z ^ (n + 1) / ((((n : ℝ) + 1) ^ (s + 1) : ℝ) : ℂ)) =
      ∑' n : ℕ, z ^ (n + 1) *
        (((∫ x : ℝ in Ioi 0, Real.exp (-(((n : ℝ) + 1) * x)) * x ^ s) /
          Real.Gamma (s + 1) : ℝ) : ℂ) := by
  apply tsum_congr
  intro n
  have hb : 0 < (n : ℝ) + 1 := by positivity
  have hg : Real.Gamma (s + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (show 0 < s + 1 by linarith)).ne'
  have hp : ((n : ℝ) + 1) ^ (s + 1) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
  rw [scaled_gamma_moment hs hb]
  have h : Real.Gamma (s + 1) / ((n : ℝ) + 1) ^ (s + 1) / Real.Gamma (s + 1) =
      (((n : ℝ) + 1) ^ (s + 1))⁻¹ := by
    field_simp [hg, hp] <;> ring
  rw [h, Complex.ofReal_inv, div_eq_mul_inv]

/-- Absolute integrability of the rescaled Gamma integrand. -/
theorem scaled_gamma_integrable {s b : ℝ} (hs : -1 < s) (hb : 0 < b) :
    IntegrableOn (fun x : ℝ => Real.exp (-(b * x)) * x ^ s) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [scaled_gamma_moment hs hb]
  exact (div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.rpow_pos_of_pos hb _)).ne'

noncomputable def mellinTerm (s : ℝ) (z : ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  z ^ (n + 1) * ((Real.exp (-(((n : ℝ) + 1) * x)) * x ^ s : ℝ) : ℂ)

theorem mellinTerm_integrable {s : ℝ} (hs : -1 < s) (z : ℂ) (n : ℕ) :
    IntegrableOn (mellinTerm s z n) (Ioi 0) := by
  have hb : 0 < (n : ℝ) + 1 := by positivity
  exact Integrable.const_mul (Integrable.ofReal (scaled_gamma_integrable hs hb)) _

theorem mellinTerm_integral_norm {s : ℝ} (hs : -1 < s) (z : ℂ) (n : ℕ) :
    (∫ x : ℝ in Ioi 0, ‖mellinTerm s z n x‖) =
      ‖z‖ ^ (n + 1) * (Real.Gamma (s + 1) / ((n : ℝ) + 1) ^ (s + 1)) := by
  have hb : 0 < (n : ℝ) + 1 := by positivity
  calc
    _ = ∫ x : ℝ in Ioi 0, ‖z‖ ^ (n + 1) *
        (Real.exp (-(((n : ℝ) + 1) * x)) * x ^ s) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      change ‖z ^ (n+1) * ((Real.exp (-(((n : ℝ) + 1) * x)) * x ^ s : ℝ) : ℂ)‖ = _
      rw [norm_mul, norm_pow, Complex.norm_of_nonneg
        (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_of_lt hx) _))]
    _ = _ := by rw [integral_const_mul, scaled_gamma_moment hs hb]

/-- The interchange is valid on the entire closed unit disk for positive s. -/
theorem mellinTerm_summable_integral_norm {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable (fun n : ℕ => ∫ x : ℝ in Ioi 0, ‖mellinTerm s z n x‖) := by
  have hs' : -1 < s := by linarith
  have hp : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ (s + 1)) := by
    have h := (summable_nat_add_iff (f := fun k : ℕ => 1 / (k : ℝ) ^ (s + 1)) 1).2
      (Real.summable_one_div_nat_rpow.mpr (by linarith))
    simpa using h
  refine (hp.mul_left (Real.Gamma (s + 1))).of_nonneg_of_le
    (fun n => integral_nonneg (fun _ => norm_nonneg _)) ?_
  intro n
  rw [mellinTerm_integral_norm hs']
  have hfac : 0 ≤ Real.Gamma (s + 1) / ((n : ℝ) + 1) ^ (s + 1) :=
    div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (by positivity)
  calc
    _ ≤ 1 * (Real.Gamma (s + 1) / ((n : ℝ) + 1) ^ (s + 1)) :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hz) hfac
    _ = _ := by simp [div_eq_mul_inv]

theorem polylog_mellin_integral_of_series {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (Real.Gamma (s + 1) : ℂ) *
        (∑' n : ℕ, z ^ (n + 1) / ((((n : ℝ) + 1) ^ (s + 1) : ℝ) : ℂ)) =
      ∫ x : ℝ in Ioi 0, ∑' n : ℕ, mellinTerm s z n x := by
  have hs' : -1 < s := by linarith
  rw [← integral_tsum_of_summable_integral_norm (mellinTerm_integrable hs' z)
    (mellinTerm_summable_integral_norm hs hz), ← tsum_mul_left]
  apply tsum_congr
  intro n
  have hb : 0 < (n : ℝ) + 1 := by positivity
  simp only [mellinTerm, integral_const_mul, integral_complex_ofReal,
    scaled_gamma_moment hs' hb, Complex.ofReal_div]
  ring

theorem mellinTerm_tsum {s x : ℝ} (hx : 0 < x) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (∑' n : ℕ, mellinTerm s z n x) =
      ((x ^ s : ℝ) : ℂ) * (z / ((Real.exp x : ℂ) - z)) := by
  let q : ℂ := z * (Real.exp (-x) : ℂ)
  have hq : ‖q‖ < 1 := by
    calc
      ‖q‖ = ‖z‖ * Real.exp (-x) := by
        change ‖z * (Real.exp (-x) : ℂ)‖ = ‖z‖ * Real.exp (-x)
        rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
      _ ≤ 1 * Real.exp (-x) := mul_le_mul_of_nonneg_right hz (Real.exp_pos _).le
      _ < 1 := by simpa using (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))
  have hden : 1 - q ≠ 0 := by
    intro h
    have heq := sub_eq_zero.mp h
    rw [← heq, norm_one] at hq
    exact (lt_irrefl _ hq)
  have hprod : (Real.exp x : ℂ) * (Real.exp (-x) : ℂ) = 1 := by
    exact_mod_cast (show Real.exp x * Real.exp (-x) = 1 by rw [← Real.exp_add]; simp)
  have hden' : (Real.exp x : ℂ) - z ≠ 0 := by
    intro h
    apply hden
    apply sub_eq_zero.mpr
    simpa only [q, ← sub_eq_zero.mp h] using hprod.symm
  have hratio : q / (1 - q) = z / ((Real.exp x : ℂ) - z) := by
    apply (div_eq_div_iff hden hden').2
    dsimp [q]
    linear_combination z * hprod
  have hpow (m : ℕ) : Real.exp ((m : ℝ) * (-x)) = Real.exp (-x) ^ m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, Real.exp_add, ih, pow_succ]
  calc
    _ = ∑' n : ℕ, (((x ^ s : ℝ) : ℂ) * q) * q ^ n := by
      apply tsum_congr
      intro n
      have he : Real.exp (-(((n : ℝ) + 1) * x)) = Real.exp (-x) ^ (n + 1) := by
        simpa [Nat.cast_add, mul_neg] using hpow (n + 1)
      simp only [mellinTerm, he, Complex.ofReal_mul, Complex.ofReal_pow, q, mul_pow, pow_succ]
      ring
    _ = ((x ^ s : ℝ) : ℂ) * (q / (1 - q)) := by
      rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hq]
      ring
    _ = _ := by rw [hratio]

/-- Bochner-integral representation at every boundary point and every point of the disk. -/
theorem polylog_mellin_integral {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (Real.Gamma (s + 1) : ℂ) *
      (∑' n : ℕ, z ^ (n + 1) / ((((n : ℝ) + 1) ^ (s + 1) : ℝ) : ℂ)) =
      ∫ x : ℝ in Ioi 0, ((x ^ s : ℝ) : ℂ) * (z / ((Real.exp x : ℂ) - z)) := by
  rw [polylog_mellin_integral_of_series hs hz]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  exact mellinTerm_tsum hx hz

end MO218158

/- Statement.lean -/
/-!
# Root polylogarithm dominance

Source: https://mathoverflow.net/questions/218158 (Daniel Parry, 2015; CC BY-SA).
Credit: @AnkeE347

We use the principal complex power for the root. The positive real axis is
the domain for the boundary parameter: the defining series at 1 has order
s + 1 and converges there for s > 0. The decimal in the source identifies
the crossing approximately; the defining equality specifies it exactly.
-/

namespace OMA.S_mo_218158

/-- The defining power series, starting with the term indexed by 1. -/
noncomputable def polylogSeries (a : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, z ^ (n + 1) / ((((n : ℝ) + 1) ^ a : ℝ) : ℂ)

/-- The real part of the principal root, divided by k. -/
noncomputable def rootValue (k : ℕ) (z : ℂ) (s : ℝ) : ℝ :=
  ((polylogSeries (s + 1) (z ^ k)) ^ ((1 / (s + 1) : ℝ) : ℂ)).re / (k : ℝ)

noncomputable def omega : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)

end OMA.S_mo_218158

/- Threshold.lean -/
open Filter Set
open scoped Topology

namespace MO218158

/-- A continuous function on the positive half-line stays above a level past
its only possible positive crossing if its limit at infinity exceeds the level.
For MO 218158 one may take `f` to be the difference of the boundary values
and `level = 0`. -/
theorem above_after_unique_crossing {f : ℝ → ℝ} {c level limit : ℝ}
    (hc : 0 < c) (hcont : ContinuousOn f (Ioi 0))
    (huniq : ∀ t : ℝ, 0 < t → f t = level → t = c)
    (hlim : Tendsto f atTop (𝓝 limit)) (hlevel : level < limit)
    {x : ℝ} (hx : c < x) : level < f x := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (Filter.Tendsto.eventually_const_lt hlevel hlim)
  let y := max x M
  have hxy : x ≤ y := le_max_left x M
  have hy : level < f y := hM y (le_max_right x M)
  by_contra h
  have hxl : f x ≤ level := le_of_not_gt h
  have hI : ContinuousOn f (Icc x y) :=
    hcont.mono fun _ ht => lt_of_lt_of_le (lt_trans hc hx) ht.1
  have hmem : level ∈ f '' Icc x y :=
    intermediate_value_Icc hxy hI ⟨hxl, hy.le⟩
  obtain ⟨t, ht, heq⟩ := hmem
  have hct : c < t := lt_of_lt_of_le hx ht.1
  exact (ne_of_gt hct) (huniq t (lt_trans hc hct) heq)

end MO218158

/- Boundary.lean -/
open Filter Set
open scoped Topology

namespace MO218158

open OMA.S_mo_218158

private noncomputable def term (a : ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  z ^ (n + 1) / ((((n : ℝ) + 1) ^ a : ℝ) : ℂ)

private theorem summable_majorant {q : ℝ} (hq : 1 < q) :
    Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ q) := by
  have habs (n : ℕ) : |(n : ℝ) + 1| = (n : ℝ) + 1 := abs_of_nonneg (by positivity)
  simpa only [habs] using (Real.summable_one_div_nat_add_rpow 1 q).2 hq

private theorem term_bound {a q : ℝ} {z : ℂ} (hz : ‖z‖ = 1) (hqa : q ≤ a) (n : ℕ) :
    ‖term a z n‖ ≤ 1 / ((n : ℝ) + 1) ^ q := by
  have hb : 1 ≤ (n : ℝ) + 1 := by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith
  have hp : 0 < (n : ℝ) + 1 := by positivity
  simp only [term, norm_div, norm_pow, hz, one_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hp a)]
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hp q)
    (Real.rpow_le_rpow_of_exponent_le hb hqa)

/-- On the unit circle the original power series converges absolutely at every order above one. -/
theorem summable_polylog_terms {a : ℝ} {z : ℂ} (ha : 1 < a) (hz : ‖z‖ = 1) :
    Summable (fun n : ℕ => z ^ (n + 1) / ((((n : ℝ) + 1) ^ a : ℝ) : ℂ)) :=
  Summable.of_norm_bounded (summable_majorant ha) (term_bound hz le_rfl)

/-- On the unit circle the polylogarithm is continuous in its real order above one. -/
theorem continuousAt_polylogSeries_order {a : ℝ} {z : ℂ} (ha : 1 < a) (hz : ‖z‖ = 1) :
    ContinuousAt (fun b => polylogSeries b z) a := by
  let q := (1 + a) / 2
  have hq : 1 < q := by dsimp [q]; linarith
  have hqa : q < a := by dsimp [q]; linarith
  change Tendsto (fun b : ℝ => ∑' n, term b z n) (𝓝 a) (𝓝 (∑' n, term a z n))
  apply tendsto_tsum_of_dominated_convergence (summable_majorant hq)
  · intro n
    have hp : 0 < (n : ℝ) + 1 := by positivity
    have hd := (Real.continuousAt_const_rpow (a := (n : ℝ) + 1) (b := a) hp.ne').tendsto
    have hd' := (Complex.continuous_ofReal.tendsto (((n : ℝ) + 1) ^ a)).comp hd
    exact tendsto_const_nhds.div hd' (by exact_mod_cast (Real.rpow_pos_of_pos hp a).ne')
  · filter_upwards [eventually_gt_nhds hqa] with b hb
    exact term_bound hz hb.le

/-- As the order goes to infinity only the first power-series term survives. -/
theorem tendsto_polylogSeries_order_atTop {z : ℂ} (hz : ‖z‖ = 1) :
    Tendsto (fun a : ℝ => polylogSeries a z) atTop (𝓝 z) := by
  let g : ℕ → ℂ := fun n => if n = 0 then z else 0
  have hg : ∑' n, g n = z := by simp [g]
  change Tendsto (fun a : ℝ => ∑' n, term a z n) atTop (𝓝 z)
  suffices h : Tendsto (fun a : ℝ => ∑' n, term a z n) atTop (𝓝 (∑' n, g n)) by
    simpa only [hg] using h
  apply tendsto_tsum_of_dominated_convergence (summable_majorant (by norm_num : (1 : ℝ) < 2))
  · intro n
    cases n with
    | zero =>
      simpa [term, g] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => z) atTop (𝓝 z))
    | succ n =>
      let b : ℝ := (n.succ : ℝ) + 1
      have hb : 1 < b := by dsimp [b]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hi : Tendsto (fun a : ℝ => (b ^ a)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop_of_base_gt_one b hb)
      have hi' : Tendsto (fun a : ℝ => (((b ^ a)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Complex.ofReal_zero] using
          (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hi
      have h := (tendsto_const_nhds :
        Tendsto (fun _ : ℝ => z ^ (n.succ + 1)) atTop (𝓝 (z ^ (n.succ + 1)))).mul hi'
      simpa [g, term, b, div_eq_mul_inv] using h
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with a ha
    exact term_bound hz ha

private theorem shift_atTop : Tendsto (fun s : ℝ => s + 1) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop b] with s hs
  linarith

private theorem omega_exp : omega = Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
  unfold omega
  congr 1
  push_cast
  ring

theorem omega_norm : ‖omega‖ = 1 := by
  rw [omega_exp, Complex.norm_exp]
  simp [Complex.mul_re]

theorem omega_in_slitPlane : omega ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  right
  rw [omega_exp, Complex.exp_im]
  have hs := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos] : 0 < 2 * Real.pi / 3)
    (by linarith [Real.pi_pos] : 2 * Real.pi / 3 < Real.pi)
  simpa [Complex.mul_re, Complex.mul_im] using hs.ne'

private theorem rootValue_limit {k : ℕ} {z : ℂ} (hn : ‖z ^ k‖ = 1)
    (hs : z ^ k ∈ Complex.slitPlane) :
    Tendsto (rootValue k z) atTop (𝓝 (1 / (k : ℝ))) := by
  have he : Tendsto (fun s : ℝ => ((1 / (s + 1) : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_div, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp (tendsto_inv_atTop_zero.comp shift_atTop)
  have hb : Tendsto (fun s : ℝ => polylogSeries (s + 1) (z ^ k)) atTop (𝓝 (z ^ k)) :=
    (tendsto_polylogSeries_order_atTop hn).comp shift_atTop
  have hpow : Tendsto
      (fun s : ℝ => (polylogSeries (s + 1) (z ^ k)) ^ ((1 / (s + 1) : ℝ) : ℂ))
      atTop (𝓝 (1 : ℂ)) := by
    simpa only [Complex.cpow_zero] using hb.cpow he hs
  have hre : Tendsto
      (fun s : ℝ => ((polylogSeries (s + 1) (z ^ k)) ^ ((1 / (s + 1) : ℝ) : ℂ)).re)
      atTop (𝓝 (1 : ℝ)) := (Complex.continuous_re.tendsto (1 : ℂ)).comp hpow
  change Tendsto (fun s : ℝ => ((polylogSeries (s + 1) (z ^ k)) ^
    ((1 / (s + 1) : ℝ) : ℂ)).re / (k : ℝ)) atTop (𝓝 (1 / (k : ℝ)))
  exact hre.div_const (k : ℝ)

/-- The actual two boundary functions in the question have limiting difference 2/3. -/
theorem boundary_difference_limit :
    Tendsto (fun s : ℝ => rootValue 1 omega s - rootValue 3 1 s) atTop (𝓝 (2 / 3 : ℝ)) := by
  have h₁ := rootValue_limit (k := 1) (z := omega) (by simpa using omega_norm)
    (by simpa using omega_in_slitPlane)
  have h₃ := rootValue_limit (k := 3) (z := 1) (by simp)
    (by simpa using Complex.one_mem_slitPlane)
  convert h₁.sub h₃ using 1 <;> norm_num

private theorem re_cpow_arccos {w : ℂ} (hw : w ≠ 0) (b : ℝ) :
    (w ^ (b : ℂ)).re = ‖w‖ ^ b * Real.cos (Real.arccos (w.re / ‖w‖) * b) := by
  rw [Complex.cpow_ofReal_re]
  rcases le_or_gt 0 w.im with him | him
  · rw [Complex.arg_of_im_nonneg_of_ne_zero him hw]
  · rw [Complex.arg_of_im_neg him, neg_mul, Real.cos_neg]

/-- For real exponents the two boundary angles of the principal branch give
the same real part. This removes the usual slit-plane restriction. -/
private theorem continuousAt_re_cpow_real {f : ℝ → ℂ} {e : ℝ → ℝ} {s : ℝ}
    (hf : ContinuousAt f s) (he : ContinuousAt e s) (hp : 0 < e s) :
    ContinuousAt (fun x => (f x ^ (e x : ℂ)).re) s := by
  by_cases hz : f s = 0
  · have hc : ContinuousAt (fun p : ℂ × ℂ => p.1 ^ p.2) (f s, (e s : ℂ)) := by
      rw [hz]
      exact Complex.continuousAt_cpow_zero_of_re_pos (by simpa using hp)
    have hpair : ContinuousAt (fun x => (f x, (e x : ℂ))) s :=
      hf.prodMk (Complex.continuous_ofReal.continuousAt.comp he)
    have hpow : Tendsto (fun x => f x ^ (e x : ℂ)) (𝓝 s) (𝓝 (f s ^ (e s : ℂ))) :=
      hc.tendsto.comp hpair.tendsto
    exact (Complex.continuous_re.tendsto (f s ^ (e s : ℂ))).comp hpow
  · have hn : 0 < ‖f s‖ := norm_pos_iff.mpr hz
    have hratio := (Complex.continuous_re.continuousAt.comp hf).div hf.norm hn.ne'
    have hangle := (Real.continuous_arccos.continuousAt.comp hratio).mul he
    have hform := (hf.norm.rpow he (Or.inr hp)).mul
      (Real.continuous_cos.continuousAt.comp hangle)
    have hnear : ∀ᶠ x in 𝓝 s, 0 < ‖f x‖ :=
      Filter.Tendsto.eventually_const_lt hn hf.norm.tendsto
    change Tendsto _ (𝓝 s) (𝓝 ((f s ^ (e s : ℂ)).re))
    rw [re_cpow_arccos hz]
    exact hform.tendsto.congr' (hnear.mono fun x hx =>
      (re_cpow_arccos (norm_pos_iff.mp hx) (e x)).symm)

private theorem continuousAt_rootValue {k : ℕ} {z : ℂ} {s : ℝ} (hs : 0 < s)
    (hz : ‖z ^ k‖ = 1) : ContinuousAt (rootValue k z) s := by
  have hshift : ContinuousAt (fun x : ℝ => x + 1) s :=
    continuousAt_id.add continuousAt_const
  have hseries : ContinuousAt (fun x : ℝ => polylogSeries (x + 1) (z ^ k)) s :=
    (continuousAt_polylogSeries_order (a := s + 1) (by linarith) hz).tendsto.comp hshift.tendsto
  have he : ContinuousAt (fun x : ℝ => 1 / (x + 1)) s :=
    continuousAt_const.div hshift (by linarith)
  have hroot := continuousAt_re_cpow_real (f := fun x : ℝ => polylogSeries (x + 1) (z ^ k))
    (e := fun x : ℝ => 1 / (x + 1)) (s := s) hseries he (by change 0 < 1 / (s + 1); positivity)
  change ContinuousAt (fun x : ℝ => ((polylogSeries (x + 1) (z ^ k)) ^
    ((1 / (x + 1) : ℝ) : ℂ)).re / (k : ℝ)) s
  exact hroot.div_const (k : ℝ)

theorem boundary_difference_continuous :
    ContinuousOn (fun s : ℝ => rootValue 1 omega s - rootValue 3 1 s) (Ioi 0) := by
  intro s hs
  have h₁ := continuousAt_rootValue (k := 1) (z := omega) hs (by simpa using omega_norm)
  have h₃ := continuousAt_rootValue (k := 3) (z := 1) hs (by simp)
  exact (h₁.sub h₃).continuousWithinAt

/-- The positive crossing, if unique, is followed by a strict boundary inequality. -/
theorem boundary_above_of_unique {c s : ℝ} (hc : 0 < c) (hs : c < s)
    (huniq : ∀ t : ℝ, 0 < t → rootValue 1 omega t = rootValue 3 1 t → t = c) :
    rootValue 3 1 s < rootValue 1 omega s := by
  apply sub_pos.mp
  exact above_after_unique_crossing hc boundary_difference_continuous
    (fun t ht he => huniq t ht (sub_eq_zero.mp he)) boundary_difference_limit (by norm_num) hs

end MO218158

/- AffineMellin.lean -/
open MeasureTheory Set

namespace MO218158

open OMA.S_mo_218158

private theorem shifted_indicator {E : Type*} [Zero E] (f : ℝ → E) (u : ℝ) :
    (Ioi u).indicator (fun y => f (y - u)) =
      fun y => (Ioi 0).indicator f (y - u) := by
  classical
  funext y
  by_cases hy : u < y
  · simp [Set.indicator, hy, sub_pos.mpr hy]
  · have h : ¬0 < y - u := fun hp => hy (sub_pos.mp hp)
    simp [Set.indicator, hy, h]

/-- Translating the positive ray introduces no multiplier. -/
theorem integral_Ioi_sub_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (u : ℝ) :
    (∫ y : ℝ in Ioi u, f (y - u)) = ∫ t : ℝ in Ioi 0, f t := by
  calc
    _ = ∫ y : ℝ, (Ioi u).indicator (fun y => f (y - u)) y :=
      (integral_indicator measurableSet_Ioi).symm
    _ = ∫ y : ℝ, (Ioi 0).indicator f (y - u) := by rw [shifted_indicator]
    _ = ∫ t : ℝ, (Ioi 0).indicator f t :=
      integral_sub_right_eq_self _ u
    _ = _ := integral_indicator measurableSet_Ioi

theorem integrableOn_Ioi_sub_iff {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → E) (u : ℝ) :
    IntegrableOn (fun y => f (y - u)) (Ioi u) ↔ IntegrableOn f (Ioi 0) := by
  calc
    _ ↔ Integrable ((Ioi u).indicator (fun y => f (y - u))) :=
      (integrable_indicator_iff measurableSet_Ioi).symm
    _ ↔ Integrable ((Ioi 0).indicator f) := by
      rw [shifted_indicator]
      constructor
      · intro h
        simpa only [add_sub_cancel_right] using h.comp_add_right u
      · intro h
        exact h.comp_sub_right u
    _ ↔ _ := integrable_indicator_iff measurableSet_Ioi

/-- `t = b * (y-u)` on the positive ray, including the Jacobian. -/
theorem smul_integral_Ioi_mul_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (u : ℝ) {b : ℝ} (hb : 0 < b) :
    b • (∫ y : ℝ in Ioi u, f (b * (y - u))) = ∫ t : ℝ in Ioi 0, f t := by
  rw [integral_Ioi_sub_eq (fun t => f (b * t)) u]
  simpa only [mul_zero] using integral_comp_mul_left_Ioi' f 0 hb

private theorem integrable_comp_pos_mul {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → E) {b : ℝ} (hb : 0 < b) :
    Integrable (fun t => f (b * t)) ↔ Integrable f := by
  change Integrable (f ∘ (fun t : ℝ => b * t)) volume ↔ Integrable f volume
  calc
    _ ↔ Integrable f (Measure.map (fun t : ℝ => b * t) volume) :=
      (measurableEmbedding_mulLeft₀ hb.ne').integrable_map_iff.symm
    _ ↔ _ := by
      rw [Real.map_volume_mul_left hb.ne']
      exact integrable_smul_measure
        (ne_of_gt (ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero hb.ne')))) (by finiteness)

theorem integrableOn_Ioi_mul_sub_iff {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → E) (u : ℝ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun y => f (b * (y - u))) (Ioi u) ↔ IntegrableOn f (Ioi 0) := by
  classical
  have hind : (Ioi (0 : ℝ)).indicator (fun t => f (b * t)) =
      fun t => (Ioi 0).indicator f (b * t) := by
    funext t
    by_cases ht : 0 < t
    · simp [Set.indicator, ht, mul_pos hb ht]
    · have hbt : ¬0 < b * t := not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hb.le (le_of_not_gt ht))
      simp [Set.indicator, ht, hbt]
  calc
    _ ↔ IntegrableOn (fun t => f (b * t)) (Ioi 0) :=
      integrableOn_Ioi_sub_iff (fun t => f (b * t)) u
    _ ↔ Integrable ((Ioi (0 : ℝ)).indicator (fun t => f (b * t))) :=
      (integrable_indicator_iff measurableSet_Ioi).symm
    _ ↔ Integrable ((Ioi 0).indicator f) := by
      rw [hind]
      exact integrable_comp_pos_mul _ hb
    _ ↔ IntegrableOn f (Ioi 0) volume := integrable_indicator_iff measurableSet_Ioi
  all_goals rfl

/-- The numerator substitution `t = y-u`, with a free argument in the closed disk. -/
theorem polylog_mellin_shifted {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : ‖z‖ ≤ 1) (u : ℝ) :
    (Real.Gamma (s + 1) : ℂ) * polylogSeries (s + 1) z =
      ∫ y : ℝ in Ioi u, (((y - u) ^ s : ℝ) : ℂ) *
        (z / ((Real.exp (y - u) : ℂ) - z)) := by
  exact (polylog_mellin_integral hs hz).trans
    (integral_Ioi_sub_eq (fun t : ℝ => ((t ^ s : ℝ) : ℂ) *
      (z / ((Real.exp t : ℂ) - z))) u).symm

/-- The denominator substitution `t = 3*(y-u)` before simplifying the kernel. -/
theorem polylog_mellin_tripled {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : ‖z‖ ≤ 1) (u : ℝ) :
    (Real.Gamma (s + 1) : ℂ) * polylogSeries (s + 1) z =
      3 * ∫ y : ℝ in Ioi u, (((3 * (y - u)) ^ s : ℝ) : ℂ) *
        (z / ((Real.exp (3 * (y - u)) : ℂ) - z)) := by
  apply (polylog_mellin_integral hs hz).trans
  simpa only [Complex.real_smul, Complex.ofReal_ofNat] using
    (smul_integral_Ioi_mul_sub (fun t : ℝ => ((t ^ s : ℝ) : ℂ) *
      (z / ((Real.exp t : ℂ) - z))) u (show (0 : ℝ) < 3 by norm_num)).symm

/-- Both radial integrals use the same variable and domain. The second argument
is `exp(-3*u) = exp(-u)^3`. -/
theorem radial_mellin_common_domain {s u : ℝ} (hs : 0 < s) (hu : 0 ≤ u) :
    let z : ℂ := (Real.exp (-u) : ℂ) * omega
    let v : ℂ := (Real.exp (-(3 * u)) : ℂ)
    ((Real.Gamma (s + 1) : ℂ) * polylogSeries (s + 1) z =
      ∫ y : ℝ in Ioi u, (((y - u) ^ s : ℝ) : ℂ) *
        (z / ((Real.exp (y - u) : ℂ) - z))) ∧
    ((Real.Gamma (s + 1) : ℂ) * polylogSeries (s + 1) v =
      3 * ∫ y : ℝ in Ioi u, (((3 * (y - u)) ^ s : ℝ) : ℂ) *
        (v / ((Real.exp (3 * (y - u)) : ℂ) - v))) := by
  dsimp only
  constructor
  · apply polylog_mellin_shifted hs
    rw [norm_mul, omega_norm, mul_one, Complex.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by linarith)
  · apply polylog_mellin_tripled hs
    rw [Complex.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by linarith)

end MO218158

/- Geometry.lean -/
namespace MO218158

/-- On the upper half-plane, ordering the ratios of the negative real and
imaginary coordinates orders the principal arguments in the same direction. -/
theorem arg_le_of_upper_ratio_le {w z : ℂ} (hwi : 0 < w.im) (hzi : 0 < z.im)
    (hratio : (-z.re) / z.im ≤ (-w.re) / w.im) : z.arg ≤ w.arg := by
  have hw0 : w ≠ 0 := by
    intro h
    simpa [h] using hwi
  have hconj0 : (starRingEnd ℂ) z ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp only [Complex.conj_im, Complex.zero_im] at hi
    linarith
  have hwarg := Complex.arg_nonneg_iff.mpr hwi.le
  have hzarg := Complex.arg_nonneg_iff.mpr hzi.le
  have hwpi := Complex.arg_le_pi w
  have hzpi : z.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hzi.ne')
  have hconj : ((starRingEnd ℂ) z).arg = -z.arg := by
    rw [Complex.arg_conj, if_neg hzpi.ne]
  have hsum : w.arg + ((starRingEnd ℂ) z).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [hconj]
    constructor <;> linarith only [hwarg, hzarg, hwpi, hzpi]
  have hcross := (div_le_div_iff₀ hzi hwi).mp hratio
  have him : 0 ≤ (w * (starRingEnd ℂ) z).im := by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    linarith only [hcross]
  have hprod := Complex.arg_nonneg_iff.mpr him
  rw [Complex.arg_mul hw0 hconj0 hsum, hconj] at hprod
  linarith only [hprod]

/-- Coordinatewise growth away from the axes increases the complex norm. -/
theorem norm_le_of_quadrant_coordinates {w z : ℂ}
    (hwre : w.re ≤ 0) (hwim : 0 ≤ w.im)
    (hre : -w.re ≤ -z.re) (him : w.im ≤ z.im) : ‖w‖ ≤ ‖z‖ := by
  rw [Complex.norm_def, Complex.norm_def]
  apply Real.sqrt_le_sqrt
  have hr := mul_self_le_mul_self (neg_nonneg.mpr hwre) hre
  have hi := mul_self_le_mul_self hwim him
  change w.re * w.re + w.im * w.im ≤ z.re * z.re + z.im * z.im
  nlinarith only [hr, hi]

/-- These are exactly the three geometric hypotheses of
`principal_root_re_le`. The signs for the second point follow from the
coordinate inequalities and the signs for the first. -/
theorem geometry_of_quadrant_coordinates {w z : ℂ}
    (hwre : w.re ≤ 0) (hwim : 0 < w.im)
    (hre : -w.re ≤ -z.re) (him : w.im ≤ z.im)
    (hratio : (-z.re) / z.im ≤ (-w.re) / w.im) :
    ‖w‖ ≤ ‖z‖ ∧ 0 ≤ z.arg ∧ z.arg ≤ w.arg := by
  have hz : 0 < z.im := lt_of_lt_of_le hwim him
  exact ⟨norm_le_of_quadrant_coordinates hwre hwim.le hre him,
    Complex.arg_nonneg_iff.mpr hz.le, arg_le_of_upper_ratio_le hwim hz hratio⟩

end MO218158

/- MeanGeometry.lean -/
namespace MO218158

/-- The common positive Mellin prefactor cancels from both slopes. -/
theorem geometry_of_scaled_means {w z : ℂ} {k A₀ A₁ B₀ B₁ : ℝ}
    (hk : 0 < k) (hA₀ : 0 ≤ A₀) (hB₀ : 0 < B₀)
    (hw : w = ⟨-A₀ / k, B₀ / k⟩) (hz : z = ⟨-A₁ / k, B₁ / k⟩)
    (hA : A₀ ≤ A₁) (hB : B₀ ≤ B₁) (hratio : A₁/B₁ ≤ A₀/B₀) :
    ‖w‖ ≤ ‖z‖ ∧ 0 ≤ z.arg ∧ z.arg ≤ w.arg := by
  subst w
  subst z
  apply geometry_of_quadrant_coordinates
  · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA₀) hk.le
  · exact div_pos hB₀ hk
  · change -(-A₀ / k) ≤ -(-A₁ / k)
    simpa only [neg_div, neg_neg] using div_le_div_of_nonneg_right hA hk.le
  · exact div_le_div_of_nonneg_right hB hk.le
  · change -(-A₁ / k) / (B₁ / k) ≤ -(-A₀ / k) / (B₀ / k)
    have cancel (a b : ℝ) : -(-a / k) / (b / k) = a / b := by
      by_cases hb : b = 0
      · simp [hb]
      · field_simp [hk.ne', hb]
        <;> ring
    simpa only [cancel] using hratio

end MO218158

/- OrderTilt.lean -/
open MeasureTheory

namespace MO218158

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private theorem integrate_two_terms {f g p q : α → ℝ} {a b c d : ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hp : Integrable p μ) (hq : Integrable q μ)
    (hle : ∀ x, a * f x + b * g x ≤ c * p x + d * q x) :
    a * (∫ x, f x ∂μ) + b * (∫ x, g x ∂μ) ≤
      c * (∫ x, p x ∂μ) + d * (∫ x, q x ∂μ) := by
  have hint : (∫ x, a * f x + b * g x ∂μ) ≤
      ∫ x, c * p x + d * q x ∂μ :=
    integral_mono ((hf.const_mul a).add (hg.const_mul b))
      ((hp.const_mul c).add (hq.const_mul d)) hle
  simpa only [integral_add (hf.const_mul a) (hg.const_mul b),
    integral_add (hp.const_mul c) (hq.const_mul d), integral_const_mul] using hint

private theorem integrate_symmetric_pair {a b c d : α → ℝ}
    (ha : Integrable a μ) (hb : Integrable b μ)
    (hc : Integrable c μ) (hd : Integrable d μ)
    (h : ∀ x y, a x * b y + b x * a y ≤ c x * d y + d x * c y) :
    (∫ x, a x ∂μ) * (∫ x, b x ∂μ) ≤ (∫ x, c x ∂μ) * (∫ x, d x ∂μ) := by
  have h₁ (x : α) :
      a x * (∫ y, b y ∂μ) + b x * (∫ y, a y ∂μ) ≤
      c x * (∫ y, d y ∂μ) + d x * (∫ y, c y ∂μ) :=
    integrate_two_terms hb ha hd hc (h x)
  have h₂ := integrate_two_terms (μ := μ) ha hb hc hd
    (a := ∫ y, b y ∂μ) (b := ∫ y, a y ∂μ)
    (c := ∫ y, d y ∂μ) (d := ∫ y, c y ∂μ)
    (fun x => by simpa only [mul_comm] using h₁ x)
  linarith only [h₂, mul_comm (∫ x, a x ∂μ) (∫ x, b x ∂μ),
    mul_comm (∫ x, c x ∂μ) (∫ x, d x ∂μ)]

/-- Comparing the means of an increasing observable under two integrable
densities. The cross-multiplied likelihood-ratio condition also applies where
the first density vanishes. The base measure may be infinite. -/
theorem weightedMean_le_of_likelihoodRatio [LinearOrder α] {w₀ w₁ f : α → ℝ}
    (hw₀ : Integrable w₀ μ) (hw₁ : Integrable w₁ μ)
    (hf₀ : Integrable (fun x => f x * w₀ x) μ)
    (hf₁ : Integrable (fun x => f x * w₁ x) μ)
    (h₀ : 0 < ∫ x, w₀ x ∂μ) (h₁ : 0 < ∫ x, w₁ x ∂μ)
    (hf : Monotone f)
    (hr : ∀ ⦃x y⦄, x ≤ y → w₁ x * w₀ y ≤ w₁ y * w₀ x) :
    (∫ x, f x * w₀ x ∂μ) / (∫ x, w₀ x ∂μ) ≤
    (∫ x, f x * w₁ x ∂μ) / (∫ x, w₁ x ∂μ) := by
  apply (div_le_div_iff₀ h₀ h₁).mpr
  apply integrate_symmetric_pair hf₀ hw₁ hf₁ hw₀
  intro x y
  change (f x * w₀ x) * w₁ y + w₁ x * (f y * w₀ y) ≤
    (f x * w₁ x) * w₀ y + w₀ x * (f y * w₁ y)
  rcases le_total x y with h | h
  · nlinarith only [mul_nonneg (sub_nonneg.mpr (hf h)) (sub_nonneg.mpr (hr h))]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr (hf h)) (sub_nonneg.mpr (hr h))]

/-- Tilting a nonnegative integrable density by an increasing nonnegative
factor increases the normalized expectation of an increasing observable. -/
theorem weightedMean_le_of_monotone_tilt [LinearOrder α] {w h f : α → ℝ}
    (hw : Integrable w μ) (hwh : Integrable (fun x => h x * w x) μ)
    (hfw : Integrable (fun x => f x * w x) μ)
    (hfwh : Integrable (fun x => f x * (h x * w x)) μ)
    (hwpos : 0 < ∫ x, w x ∂μ) (hwhpos : 0 < ∫ x, h x * w x ∂μ)
    (hw₀ : ∀ x, 0 ≤ w x) (hh₀ : ∀ x, 0 ≤ h x)
    (hf : Monotone f) (hh : Monotone h) :
    (∫ x, f x * w x ∂μ) / (∫ x, w x ∂μ) ≤
    (∫ x, f x * (h x * w x) ∂μ) / (∫ x, h x * w x ∂μ) := by
  apply weightedMean_le_of_likelihoodRatio hw hwh hfw hfwh hwpos hwhpos hf
  intro x y hxy
  change h x * w x * w y ≤ h y * w y * w x
  calc
    h x * w x * w y ≤ h y * w x * w y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hh hxy) (hw₀ x)) (hw₀ y)
    _ = h y * w y * w x := by ring

end MO218158

/- RadialKernel.lean -/
namespace MO218158

/-- The upper-half-plane primitive cube root in Cartesian coordinates. -/
noncomputable def radialOmega : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

theorem exp_two_pi_I_div_three :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3) = radialOmega := by
  have harg : 2 * (Real.pi : ℂ) * Complex.I / 3 =
      ((Real.pi - Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast <;> ring
  rw [harg]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_sub, Real.cos_pi_div_three] <;> rfl
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_sub, Real.sin_pi_div_three] <;> rfl

theorem radialOmega_quadratic : radialOmega ^ 2 + radialOmega + 1 = 0 := by
  apply Complex.ext <;>
    simp [pow_two, Complex.mul_re, Complex.mul_im, radialOmega] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- Cancel the Mellin denominator using the quadratic equation for a cube root. -/
theorem mellin_kernel_algebra {x w : ℂ} (hw : w ^ 2 + w + 1 = 0)
    (hne : x - w ≠ 0) :
    w / (x - w) * (x ^ 3 - 1) = (x - 1) * (w * x - 1) := by
  rw [div_mul_eq_mul_div]
  apply (div_eq_iff hne).2
  linear_combination (x * (x - 1)) * hw

theorem mellin_kernel_cartesian_root {x : ℝ} (hx : 1 < x) :
    radialOmega / ((x : ℂ) - radialOmega) * ((x : ℂ) ^ 3 - 1) =
      ((x : ℂ) - 1) * (radialOmega * (x : ℂ) - 1) := by
  apply mellin_kernel_algebra radialOmega_quadratic
  intro h
  have heq := congrArg Complex.re (sub_eq_zero.mp h)
  change x = -(1 / 2 : ℝ) at heq
  linarith

/-- The negative real part and the imaginary part omit the common positive
factor `3 ^ (-p)` from the normalized kernel. -/
noncomputable def kernelA (x : ℝ) : ℝ := (x - 1) * (x + 2) / 2

noncomputable def kernelB (x : ℝ) : ℝ := (Real.sqrt 3 / 2) * ((x - 1) * x)

theorem kernel_coordinates (x : ℝ) :
    ((x : ℂ) - 1) * (radialOmega * (x : ℂ) - 1) =
      ⟨-kernelA x, kernelB x⟩ := by
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, radialOmega, kernelA, kernelB] <;> ring

theorem kernelA_pos {x : ℝ} (hx : 1 < x) : 0 < kernelA x := by
  unfold kernelA
  exact div_pos (mul_pos (sub_pos.mpr hx) (by linarith)) (by norm_num)

theorem kernelB_pos {x : ℝ} (hx : 1 < x) : 0 < kernelB x := by
  unfold kernelB
  exact mul_pos (by positivity) (mul_pos (sub_pos.mpr hx) (by linarith))

theorem kernelA_strictMonoOn : StrictMonoOn kernelA (Set.Ioi 1) := by
  intro x hx y hy hxy
  change 1 < x at hx
  unfold kernelA
  nlinarith [mul_pos (sub_pos.mpr hxy) (show 0 < x + y + 1 by linarith)]

theorem kernelB_strictMonoOn : StrictMonoOn kernelB (Set.Ioi 1) := by
  intro x hx y hy hxy
  change 1 < x at hx
  unfold kernelB
  apply mul_lt_mul_of_pos_left _ (by positivity)
  nlinarith [mul_pos (sub_pos.mpr hxy) (show 0 < x + y - 1 by linarith)]

theorem kernel_ratio_pos {x : ℝ} (hx : 1 < x) :
    0 < kernelA x / kernelB x :=
  div_pos (kernelA_pos hx) (kernelB_pos hx)

theorem kernel_ratio {x : ℝ} (hx : 1 < x) :
    kernelA x / kernelB x = ((x + 2) / x) / Real.sqrt 3 := by
  have hsub : x - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hx)
  have hx0 : x ≠ 0 := ne_of_gt (by linarith)
  have hroot : Real.sqrt 3 ≠ 0 := ne_of_gt (by positivity)
  unfold kernelA kernelB
  field_simp [hsub, hx0, hroot] <;> ring

theorem kernel_ratio_strictAntiOn :
    StrictAntiOn (fun x => kernelA x / kernelB x) (Set.Ioi 1) := by
  intro x hx y hy hxy
  change 1 < x at hx
  change 1 < y at hy
  change kernelA y / kernelB y < kernelA x / kernelB x
  rw [kernel_ratio hy, kernel_ratio hx]
  apply (div_lt_div_iff_of_pos_right (by positivity : 0 < Real.sqrt 3)).2
  apply (div_lt_div_iff₀ (by linarith : 0 < y) (by linarith : 0 < x)).2
  nlinarith

/-- Restore the common normalization in both Cartesian coordinates. -/
theorem scaled_kernel_order (p : ℝ) :
    let c : ℝ := (3 : ℝ) ^ (-p)
    (∀ x : ℝ, 1 < x → 0 < c * kernelA x ∧ 0 < c * kernelB x) ∧
      StrictMonoOn (fun x => c * kernelA x) (Set.Ioi 1) ∧
      StrictMonoOn (fun x => c * kernelB x) (Set.Ioi 1) ∧
      StrictAntiOn (fun x => (c * kernelA x) / (c * kernelB x)) (Set.Ioi 1) := by
  dsimp only
  have hc : 0 < (3 : ℝ) ^ (-p) := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨mul_pos hc (kernelA_pos hx), mul_pos hc (kernelB_pos hx)⟩
  · intro x hx y hy hxy
    exact mul_lt_mul_of_pos_left (kernelA_strictMonoOn hx hy hxy) hc
  · intro x hx y hy hxy
    exact mul_lt_mul_of_pos_left (kernelB_strictMonoOn hx hy hxy) hc
  · intro x hx y hy hxy
    simpa only [mul_div_mul_left _ _ (ne_of_gt hc)] using
      (kernel_ratio_strictAntiOn hx hy hxy)

end MO218158

/- TiltDensity.lean -/
namespace MO218158

/-- The positive-part shift ratio, extended by zero on the nonpositive axis. -/
noncomputable def mellinShiftRatio (u y : ℝ) : ℝ :=
  if 0 < y then max (y - u) 0 / y else 0

theorem mellinShiftRatio_nonneg (u y : ℝ) : 0 ≤ mellinShiftRatio u y := by
  by_cases hy : 0 < y
  · simpa only [mellinShiftRatio, if_pos hy] using
      div_nonneg (le_max_right (y - u) 0) hy.le
  · simp [mellinShiftRatio, hy]

theorem mellinShiftRatio_of_le {u y : ℝ} (h : y ≤ u) :
    mellinShiftRatio u y = 0 := by
  simp [mellinShiftRatio, max_eq_right (sub_nonpos.mpr h)]

theorem mellinShiftRatio_of_gt {u y : ℝ} (hu : 0 ≤ u) (h : u < y) :
    mellinShiftRatio u y = (y - u) / y := by
  simp [mellinShiftRatio, lt_of_le_of_lt hu h, max_eq_left (sub_nonneg.mpr h.le)]

theorem mellinShiftRatio_monotone {u : ℝ} (hu : 0 ≤ u) :
    Monotone (mellinShiftRatio u) := by
  intro x y hxy
  by_cases hux : u < x
  · have huy := lt_of_lt_of_le hux hxy
    rw [mellinShiftRatio_of_gt hu hux, mellinShiftRatio_of_gt hu huy]
    apply (div_le_div_iff₀ (lt_of_le_of_lt hu hux) (lt_of_le_of_lt hu huy)).2
    nlinarith only [mul_nonneg hu (sub_nonneg.mpr hxy)]
  · rw [mellinShiftRatio_of_le (le_of_not_gt hux)]
    exact mellinShiftRatio_nonneg u y

/-- The density multiplier at Mellin exponent `s = p - 1`. -/
noncomputable def mellinTilt (s u y : ℝ) : ℝ := (mellinShiftRatio u y) ^ s

theorem mellinTilt_nonneg (s u y : ℝ) : 0 ≤ mellinTilt s u y :=
  Real.rpow_nonneg (mellinShiftRatio_nonneg u y) s

theorem mellinTilt_monotone {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) :
    Monotone (mellinTilt s u) := by
  intro x y hxy
  exact Real.rpow_le_rpow (mellinShiftRatio_nonneg u x) (mellinShiftRatio_monotone hu hxy) hs

/-- The unnormalized density on `(u, ∞)`, extended by zero. -/
noncomputable def mellinDensity (s u y : ℝ) : ℝ :=
  if u < y then (y - u) ^ s / (Real.exp (3 * y) - 1) else 0

theorem mellinDensity_nonneg {u : ℝ} (hu : 0 ≤ u) (s y : ℝ) :
    0 ≤ mellinDensity s u y := by
  by_cases h : u < y
  · have hy := lt_of_le_of_lt hu h
    have hden : 0 < Real.exp (3 * y) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
    simpa only [mellinDensity, if_pos h] using
      div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr h.le) s) hden.le
  · simp [mellinDensity, h]

theorem mellinDensity_eq_tilt_mul {s u : ℝ} (hs : 0 < s) (hu : 0 ≤ u) (y : ℝ) :
    mellinDensity s u y = mellinTilt s u y * mellinDensity s 0 y := by
  by_cases h : u < y
  · have hy := lt_of_le_of_lt hu h
    have hprod : mellinShiftRatio u y * y = y - u := by
      rw [mellinShiftRatio_of_gt hu h, div_mul_cancel₀ _ (ne_of_gt hy)]
    have hpow : mellinTilt s u y * y ^ s = (y - u) ^ s := by
      rw [mellinTilt, ← Real.mul_rpow (mellinShiftRatio_nonneg u y) hy.le, hprod]
    simp only [mellinDensity, if_pos h, if_pos hy, sub_zero, ← mul_div_assoc, hpow]
  · simp only [mellinDensity, if_neg h, mellinTilt, mellinShiftRatio_of_le (le_of_not_gt h),
      Real.zero_rpow (ne_of_gt hs), zero_mul]

end MO218158

/- Pointwise.lean -/
namespace MO218158

private theorem exp_triple (y : ℝ) : Real.exp (3 * y) = Real.exp y ^ 3 := by
  rw [show 3 * y = y + y + y by ring, Real.exp_add, Real.exp_add]
  ring

/-- Remove the common positive scale from the two terms of a Mellin denominator.
This identity also holds when the unscaled denominator is zero. -/
private theorem scale_exp_ratio (u y : ℝ) (w : ℂ) :
    ((Real.exp (-u) : ℂ) * w) /
        ((Real.exp (y - u) : ℂ) - (Real.exp (-u) : ℂ) * w) =
      w / ((Real.exp y : ℂ) - w) := by
  have ht : (Real.exp (y - u) : ℂ) = (Real.exp (-u) : ℂ) * (Real.exp y : ℂ) := by
    rw [sub_eq_add_neg, add_comm y, Real.exp_add, Complex.ofReal_mul]
  have hd : (Real.exp (-u) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos (-u)).ne'
  rw [ht, ← mul_sub]
  simp [div_eq_mul_inv, mul_inv_rev, hd, mul_comm, mul_left_comm, mul_assoc]

/-- The shifted integrand for the numerator is the common density times the
Cartesian kernel, before dividing by the denominator's factor of 3^(s+1). -/
theorem numerator_density_kernel {s u y : ℝ} (hu : 0 ≤ u) (hy : u < y) :
    (((y - u) ^ s : ℝ) : ℂ) * (((Real.exp (-u) : ℂ) * radialOmega) /
        ((Real.exp (y - u) : ℂ) - (Real.exp (-u) : ℂ) * radialOmega)) =
      (mellinDensity s u y : ℂ) *
        ⟨-kernelA (Real.exp y), kernelB (Real.exp y)⟩ := by
  have hpos : 0 < y := lt_of_le_of_lt hu hy
  have hx : 1 < Real.exp y := Real.one_lt_exp_iff.mpr hpos
  have hd : ((Real.exp y : ℂ) ^ 3 - 1) ≠ 0 := by
    have h : 0 < Real.exp (3 * y) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
    rw [exp_triple] at h
    exact_mod_cast h.ne'
  rw [scale_exp_ratio, mellinDensity, if_pos hy, exp_triple, Complex.ofReal_div,
    Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one,
    ← kernel_coordinates, ← mellin_kernel_cartesian_root hx]
  field_simp [hd] <;> ring

/-- The change of variables t=3(y-u) makes the denominator integrand a
constant multiple of precisely the same density. -/
theorem denominator_density_kernel {s u y : ℝ} (hy : u < y) :
    3 * ((3 * (y-u)) ^ s *
      (Real.exp (-(3*u)) / (Real.exp (3*(y-u)) - Real.exp (-(3*u))))) =
      ((3 : ℝ) ^ (s+1)) * mellinDensity s u y := by
  have hscale : Real.exp (3*(y-u)) = Real.exp (-(3*u)) * Real.exp (3*y) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hden : Real.exp (-(3*u)) ≠ 0 := (Real.exp_pos _).ne'
  rw [hscale, ← mul_sub_one, Real.mul_rpow (by norm_num) (sub_nonneg.mpr hy.le),
    mellinDensity, if_pos hy, Real.rpow_add (by norm_num : (0:ℝ) < 3), Real.rpow_one]
  by_cases hz : Real.exp (3*y) - 1 = 0
  · simp [hz]
  · field_simp [hden, hz]
    <;> ring

end MO218158

/- Mass.lean -/
open MeasureTheory Set

namespace MO218158

/-- The Mellin density is strictly positive on the entire open ray above its shift. -/
theorem mellinDensity_pos_of_lt {s u y : ℝ} (hu : 0 ≤ u) (hy : u < y) :
    0 < mellinDensity s u y := by
  rw [mellinDensity, if_pos hy]
  have hy' : 0 < y := lt_of_le_of_lt hu hy
  exact div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hy) s)
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith)))

private theorem positive_mass_of_positive_on_ray {f : ℝ → ℝ} {u : ℝ}
    (h0 : ∀ y, 0 ≤ f y) (hpos : ∀ y, u < y → 0 < f y) (hint : Integrable f) :
    0 < ∫ y : ℝ, f y := by
  apply (integral_pos_iff_support_of_nonneg h0 hint).2
  have hsubset : Ioi u ⊆ Function.support f := fun y hy => (hpos y hy).ne'
  have hray : 0 < volume (Ioi u) := by
    apply IsOpen.measure_pos volume isOpen_Ioi
    exact ⟨u + 1, by change u < u + 1; linarith⟩
  exact lt_of_lt_of_le hray (measure_mono hsubset)

/-- Positive normalizing constant for the measure with the shifted density. -/
theorem mellinDensity_mass_pos {s u : ℝ} (hu : 0 ≤ u)
    (hint : Integrable (mellinDensity s u)) :
    0 < ∫ y : ℝ, mellinDensity s u y :=
  positive_mass_of_positive_on_ray (mellinDensity_nonneg hu s)
    (fun _ hy => mellinDensity_pos_of_lt hu hy) hint

/-- Positive normalizing constant after weighting the density by the imaginary coordinate. -/
theorem mellinDensity_kernelB_mass_pos {s u : ℝ} (hu : 0 ≤ u)
    (hint : Integrable (fun y : ℝ => mellinDensity s u y * kernelB (Real.exp y))) :
    0 < ∫ y : ℝ, mellinDensity s u y * kernelB (Real.exp y) := by
  have hpos (y : ℝ) (hy : u < y) : 0 < mellinDensity s u y * kernelB (Real.exp y) :=
    mul_pos (mellinDensity_pos_of_lt hu hy)
      (kernelB_pos (Real.one_lt_exp_iff.mpr (lt_of_le_of_lt hu hy)))
  apply positive_mass_of_positive_on_ray (u := u) _ hpos hint
  intro y
  by_cases hy : u < y
  · exact (hpos y hy).le
  · simp [mellinDensity, hy]

end MO218158

/- RayKernels.lean -/
namespace MO218158

private noncomputable def rayX (y : ℝ) : ℝ := Real.exp (max y 0)

/-- The two Cartesian coordinates of the kernel, extended constantly to the left of zero. -/
noncomputable def rayA (y : ℝ) : ℝ := kernelA (rayX y)
noncomputable def rayB (y : ℝ) : ℝ := kernelB (rayX y)

/-- The continuous extension of the positive-ray ratio A/B; both coordinates vanish at zero. -/
noncomputable def rayG (y : ℝ) : ℝ := (1 + 2 / rayX y) / Real.sqrt 3

private theorem rayX_pos (y : ℝ) : 0 < rayX y := Real.exp_pos _

private theorem one_le_rayX (y : ℝ) : 1 ≤ rayX y :=
  Real.one_le_exp_iff.mpr (le_max_right y 0)

private theorem rayX_monotone : Monotone rayX :=
  fun _ _ h => Real.exp_le_exp.mpr (max_le_max h le_rfl)

theorem rayA_nonneg (y : ℝ) : 0 ≤ rayA y := by
  unfold rayA kernelA
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr (one_le_rayX y))
    (by linarith [one_le_rayX y])) (by norm_num)

theorem rayB_nonneg (y : ℝ) : 0 ≤ rayB y := by
  unfold rayB kernelB
  exact mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr (one_le_rayX y)) (rayX_pos y).le)

theorem rayG_pos (y : ℝ) : 0 < rayG y := by
  have hx := rayX_pos y
  unfold rayG
  positivity

theorem rayA_monotone : Monotone rayA := by
  intro x y hxy
  have h := rayX_monotone hxy
  have hsum : rayX x + 2 ≤ rayX y + 2 := by linarith only [h]
  unfold rayA kernelA
  exact div_le_div_of_nonneg_right (mul_le_mul (sub_le_sub_right h 1) hsum
    (by linarith [one_le_rayX x]) (sub_nonneg.mpr (one_le_rayX y))) (by norm_num)

theorem rayB_monotone : Monotone rayB := by
  intro x y hxy
  have h := rayX_monotone hxy
  unfold rayB kernelB
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (sub_le_sub_right h 1) h (rayX_pos x).le (sub_nonneg.mpr (one_le_rayX y)))
    (by positivity)

theorem rayG_antitone : Antitone rayG := by
  intro x y hxy
  have h : 2 / rayX y ≤ 2 / rayX x := by
    apply (div_le_div_iff₀ (rayX_pos y) (rayX_pos x)).2
    linarith only [rayX_monotone hxy]
  have hsum : 1 + 2 / rayX y ≤ 1 + 2 / rayX x := by linarith only [h]
  exact div_le_div_of_nonneg_right hsum (Real.sqrt_nonneg _)

theorem rayB_mul_rayG (y : ℝ) : rayB y * rayG y = rayA y := by
  unfold rayA rayB rayG kernelA kernelB
  field_simp [(rayX_pos y).ne', (by positivity : 0 < Real.sqrt 3).ne'] <;> ring

theorem rayA_of_nonpos {y : ℝ} (hy : y ≤ 0) : rayA y = 0 := by
  simp [rayA, rayX, max_eq_right hy, kernelA]

theorem rayB_of_nonpos {y : ℝ} (hy : y ≤ 0) : rayB y = 0 := by
  simp [rayB, rayX, max_eq_right hy, kernelB]

theorem rayG_of_nonpos {y : ℝ} (hy : y ≤ 0) : rayG y = 3 / Real.sqrt 3 := by
  norm_num [rayG, rayX, max_eq_right hy]

theorem rayA_of_pos {y : ℝ} (hy : 0 < y) : rayA y = kernelA (Real.exp y) := by
  simp only [rayA, rayX, max_eq_left hy.le]

theorem rayB_of_pos {y : ℝ} (hy : 0 < y) : rayB y = kernelB (Real.exp y) := by
  simp only [rayB, rayX, max_eq_left hy.le]

theorem rayG_of_pos {y : ℝ} (hy : 0 < y) :
    rayG y = (1 + 2 / Real.exp y) / Real.sqrt 3 := by
  simp only [rayG, rayX, max_eq_left hy.le]

theorem rayG_eq_kernel_ratio {y : ℝ} (hy : 0 < y) :
    rayG y = kernelA (Real.exp y) / kernelB (Real.exp y) := by
  rw [rayG_of_pos hy, kernel_ratio (Real.one_lt_exp_iff.mpr hy)]
  field_simp [(Real.exp_pos y).ne', (by positivity : 0 < Real.sqrt 3).ne'] <;> ring

theorem ray_kernels_on_density_support {s u y : ℝ} (hu : 0 ≤ u)
    (hy : y ∈ Function.support (mellinDensity s u)) :
    rayA y = kernelA (Real.exp y) ∧ rayB y = kernelB (Real.exp y) ∧
    rayG y = kernelA (Real.exp y) / kernelB (Real.exp y) := by
  have h : u < y := by
    by_contra h
    exact hy (by simp [mellinDensity, h])
  have hpos := lt_of_le_of_lt hu h
  exact ⟨rayA_of_pos hpos, rayB_of_pos hpos, rayG_eq_kernel_ratio hpos⟩

theorem density_mul_rayA {s u : ℝ} (hu : 0 ≤ u) (y : ℝ) :
    mellinDensity s u y * rayA y = mellinDensity s u y * kernelA (Real.exp y) := by
  by_cases h : mellinDensity s u y = 0
  · simp [h]
  · rw [(ray_kernels_on_density_support hu h).1]

theorem density_mul_rayB {s u : ℝ} (hu : 0 ≤ u) (y : ℝ) :
    mellinDensity s u y * rayB y = mellinDensity s u y * kernelB (Real.exp y) := by
  by_cases h : mellinDensity s u y = 0
  · simp [h]
  · rw [(ray_kernels_on_density_support hu h).2.1]

end MO218158

/- RootComparison.lean -/
namespace MO218158

/-- A norm increase and a decrease in upper-half-plane argument preserve a
positive lower bound for the real part of a principal fractional power. -/
theorem principal_root_re_le {w z : ℂ} {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hnorm : ‖w‖ ≤ ‖z‖) (hz : 0 ≤ z.arg) (harg : z.arg ≤ w.arg)
    (hw : 0 < (w ^ (a : ℂ)).re) :
    (w ^ (a : ℂ)).re ≤ (z ^ (a : ℂ)).re := by
  rw [Complex.cpow_ofReal_re] at hw
  rw [Complex.cpow_ofReal_re, Complex.cpow_ofReal_re]
  have hcos : 0 ≤ Real.cos (w.arg * a) := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos
      (Real.rpow_nonneg (norm_nonneg w) a) h.le)) hw
  have hπ : w.arg * a ≤ Real.pi := calc
    w.arg * a ≤ Real.pi * a := mul_le_mul_of_nonneg_right (Complex.arg_le_pi w) ha
    _ ≤ Real.pi := by simpa using mul_le_mul_of_nonneg_left ha' Real.pi_pos.le
  have hcos' : Real.cos (w.arg * a) ≤ Real.cos (z.arg * a) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hz ha) hπ
      (mul_le_mul_of_nonneg_right harg ha)
  exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg w) hnorm ha) hcos' hcos
    (Real.rpow_nonneg (norm_nonneg z) a)

/-- Undoing the positive real normalization does not change the comparison
with one third of the corresponding positive real power. -/
theorem normalized_gt_iff {w : ℂ} {d a : ℝ} (hd : 0 < d) :
    (1 / 3 : ℝ) < (w ^ (a : ℂ)).re ↔
      d ^ a / 3 < (((d : ℂ) * w) ^ (a : ℂ)).re := by
  have harg : ((d : ℂ) * w).arg = w.arg := by
    first | exact Complex.arg_ofReal_mul hd w | exact Complex.arg_real_mul w hd
  rw [Complex.cpow_ofReal_re, Complex.cpow_ofReal_re, harg, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd,
    Real.mul_rpow hd.le (norm_nonneg w), mul_assoc]
  have hp : 0 < d ^ a := Real.rpow_pos_of_pos hd a
  constructor
  · intro h
    linarith only [mul_lt_mul_of_pos_left h hp]
  · intro h
    by_contra! hle
    linarith only [h, mul_le_mul_of_nonneg_left hle hp.le]

end MO218158

/- RadialReduction.lean -/
namespace MO218158

open OMA.S_mo_218158

theorem omega_cubed : omega ^ 3 = 1 := by
  unfold omega
  rw [exp_two_pi_I_div_three]
  linear_combination (radialOmega - 1) * radialOmega_quadratic

/-- The quotient of the actual power series at the two arguments on the ray. -/
noncomputable def radialQuotient (p r : ℝ) : ℂ :=
  polylogSeries p ((r : ℂ) * omega) / polylogSeries p (((r : ℂ) * omega) ^ 3)

private noncomputable def positiveAxisSeries (p x : ℝ) : ℝ :=
  ∑' n : ℕ, x ^ (n + 1) / (((n : ℝ) + 1) ^ p)

private theorem polylogSeries_ofReal (p x : ℝ) :
    polylogSeries p (x : ℂ) = (positiveAxisSeries p x : ℂ) := by
  unfold positiveAxisSeries polylogSeries
  rw [Complex.ofReal_tsum]
  simp only [Complex.ofReal_div, Complex.ofReal_pow]

private theorem positiveAxisSeries_pos {p x : ℝ} (hp : 1 < p) (hx : 0 < x) (hx1 : x ≤ 1) :
    0 < positiveAxisSeries p x := by
  have habs (n : ℕ) : |(n : ℝ) + 1| = (n : ℝ) + 1 := abs_of_nonneg (by positivity)
  have hsum : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ p) := by
    simpa only [habs] using (Real.summable_one_div_nat_add_rpow 1 p).2 hp
  let f : ℕ → ℝ := fun n => x ^ (n + 1) / (((n : ℝ) + 1) ^ p)
  have hf (n : ℕ) : 0 < f n := by dsimp [f]; positivity
  have hs : Summable f := by
    apply Summable.of_norm_bounded hsum
    intro n
    rw [Real.norm_eq_abs, abs_of_pos (hf n)]
    exact div_le_div_of_nonneg_right (pow_le_one₀ hx.le hx1) (by positivity)
  exact hs.tsum_pos (fun n => (hf n).le) 0 (hf 0)

/-- Includes r=1, for which absolute convergence follows from p > 1. -/
theorem radial_denominator_positive_real {p r : ℝ} (hp : 1 < p) (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ d : ℝ, 0 < d ∧ polylogSeries p (((r : ℂ) * omega) ^ 3) = (d : ℂ) := by
  refine ⟨positiveAxisSeries p (r ^ 3), positiveAxisSeries_pos hp (pow_pos hr 3)
    (pow_le_one₀ hr.le hr1), ?_⟩
  rw [mul_pow, omega_cubed, mul_one, ← Complex.ofReal_pow]
  exact polylogSeries_ofReal p (r ^ 3)

theorem normalized_ray_iff {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (hr1 : r ≤ 1) :
    (1 / 3 : ℝ) < ((radialQuotient (s + 1) r) ^ ((1 / (s + 1) : ℝ) : ℂ)).re ↔
      rootValue 3 ((r : ℂ) * omega) s < rootValue 1 ((r : ℂ) * omega) s := by
  obtain ⟨d, hd, hden⟩ := radial_denominator_positive_real (p := s + 1) (by linarith) hr hr1
  let u := polylogSeries (s + 1) ((r : ℂ) * omega)
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hmul : (d : ℂ) * (u / (d : ℂ)) = u := by field_simp [hd'] <;> ring
  have h := normalized_gt_iff (w := u / (d : ℂ)) (a := 1 / (s + 1)) hd
  rw [hmul] at h
  simpa only [rootValue, radialQuotient, hden, pow_one, Nat.cast_one, Nat.cast_ofNat, div_one,
    ← Complex.ofReal_cpow hd.le (1 / (s + 1)), Complex.ofReal_re, u] using h

/-- To recover the conditional assertion in MO 218158 it suffices to bound
the norm and argument of the displayed series quotient along the ray. -/
theorem radial_dominance_of_comparisons {c s r : ℝ} (hc : 0 < c)
    (huniq : ∀ t : ℝ, 0 < t → rootValue 1 omega t = rootValue 3 1 t → t = c)
    (hcs : c < s) (hr : 0 < r) (hr1 : r < 1)
    (hnorm : ‖radialQuotient (s + 1) 1‖ ≤ ‖radialQuotient (s + 1) r‖)
    (hupper : 0 ≤ (radialQuotient (s + 1) r).arg)
    (harg : (radialQuotient (s + 1) r).arg ≤ (radialQuotient (s + 1) 1).arg) :
    rootValue 1 ((r : ℂ) * omega) s > rootValue 3 ((r : ℂ) * omega) s := by
  have hs := lt_trans hc hcs
  have hboundary := boundary_above_of_unique hc hcs huniq
  have hboundary' : rootValue 3 (((1 : ℝ) : ℂ) * omega) s <
      rootValue 1 (((1 : ℝ) : ℂ) * omega) s := by
    simpa only [Complex.ofReal_one, one_mul, rootValue, omega_cubed, one_pow] using hboundary
  have hthird := (normalized_ray_iff (r := 1) hs zero_lt_one le_rfl).2 hboundary'
  have he : 0 ≤ 1 / (s + 1) := by positivity
  have he' : 1 / (s + 1) ≤ 1 := by
    apply (div_le_iff₀ (by linarith : 0 < s + 1)).2
    linarith
  have hle := principal_root_re_le he he' hnorm hupper harg
    (lt_trans (by norm_num : (0 : ℝ) < 1 / 3) hthird)
  exact (normalized_ray_iff hs hr hr1.le).1 (lt_of_lt_of_le hthird hle)

end MO218158

/- RatioIntegral.lean -/
open MeasureTheory Set

namespace MO218158

open OMA.S_mo_218158

private theorem integral_ray_eq_full {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ} {f g : ℝ → E} (hin : ∀ y, u < y → f y = g y)
    (hout : ∀ y, y ≤ u → g y = 0) : (∫ y in Ioi u, f y) = ∫ y, g y := by
  classical
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [] with y
  by_cases h : u < y
  · simpa [Set.indicator, h] using hin y h
  · simp [Set.indicator, h, hout y (le_of_not_gt h)]

/-- Gamma times the numerator has the two (unnormalized) kernel moments
as its negative real and positive imaginary coordinates. -/
theorem gamma_numerator_coordinates {s u : ℝ} (hs : 0 < s) (hu : 0 ≤ u)
    (hA : Integrable (fun y => mellinDensity s u y * rayA y))
    (hB : Integrable (fun y => mellinDensity s u y * rayB y)) :
    (Real.Gamma (s + 1) : ℂ) * polylogSeries (s + 1) ((Real.exp (-u) : ℂ) * omega) =
      ⟨-(∫ y, mellinDensity s u y * rayA y), ∫ y, mellinDensity s u y * rayB y⟩ := by
  let a := fun y => mellinDensity s u y * rayA y
  let b := fun y => mellinDensity s u y * rayB y
  let z := (Real.exp (-u) : ℂ) * omega
  have hn := (radial_mellin_common_domain hs hu).1
  change (Real.Gamma (s + 1) : ℂ) * polylogSeries (s + 1) z =
    ⟨-(∫ y, a y), ∫ y, b y⟩
  calc
    _ = ∫ y in Ioi u, (((y - u) ^ s : ℝ) : ℂ) * (z / ((Real.exp (y - u) : ℂ) - z)) := hn
    _ = ∫ y : ℝ, ((-(a y) : ℝ) : ℂ) + (b y : ℂ) * Complex.I := by
      apply integral_ray_eq_full
      · intro y hy
        have hyp := lt_of_le_of_lt hu hy
        change (((y - u) ^ s : ℝ) : ℂ) * (((Real.exp (-u) : ℂ) * omega) /
            ((Real.exp (y - u) : ℂ) - (Real.exp (-u) : ℂ) * omega)) = _
        rw [show omega = radialOmega from exp_two_pi_I_div_three, numerator_density_kernel hu hy]
        dsimp only [a, b]
        rw [rayA_of_pos hyp, rayB_of_pos hyp]
        apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
      · intro y hy
        simp [a, b, mellinDensity, not_lt_of_ge hy]
    _ = ((-(∫ y, a y) : ℝ) : ℂ) + ((∫ y, b y : ℝ) : ℂ) * Complex.I := by
      have ha : Integrable (fun y => ((-(a y) : ℝ) : ℂ)) := Integrable.ofReal hA.neg
      have hb : Integrable (fun y => (b y : ℂ) * Complex.I) :=
        (Integrable.ofReal hB).mul_const _
      rw [integral_add ha hb, integral_mul_const, integral_complex_ofReal,
        integral_complex_ofReal, integral_neg]
    _ = _ := by apply Complex.ext <;> simp

/-- The change of scale in the denominator contributes exactly 3^(s+1). -/
theorem gamma_denominator_mass {s u : ℝ} (hs : 0 < s) (hu : 0 ≤ u) :
    (Real.Gamma (s + 1) : ℂ) * polylogSeries (s + 1) (Real.exp (-(3 * u)) : ℂ) =
      ((((3 : ℝ) ^ (s + 1)) * (∫ y, mellinDensity s u y) : ℝ) : ℂ) := by
  let v : ℂ := Real.exp (-(3 * u))
  let f : ℝ → ℂ := fun y => (((3 * (y-u)) ^ s : ℝ) : ℂ) *
    (v / ((Real.exp (3 * (y-u)) : ℂ) - v))
  have hd := (radial_mellin_common_domain hs hu).2
  calc
    _ = 3 * ∫ y in Ioi u, f y := hd
    _ = ∫ y in Ioi u, 3 * f y := (integral_const_mul _ _).symm
    _ = ∫ y : ℝ, ((((3 : ℝ) ^ (s+1)) * mellinDensity s u y : ℝ) : ℂ) := by
      apply integral_ray_eq_full
      · intro y hy
        simpa only [f, v, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub,
          Complex.ofReal_ofNat] using congrArg Complex.ofReal (denominator_density_kernel (s := s) hy)
      · intro y hy
        simp [mellinDensity, not_lt_of_ge hy]
    _ = _ := by rw [integral_complex_ofReal, integral_const_mul]

private theorem ray_cube_exp (u : ℝ) :
    ((Real.exp (-u) : ℂ) * omega) ^ 3 = (Real.exp (-(3*u)) : ℂ) := by
  have h : Real.exp (-u) ^ 3 = Real.exp (-(3*u)) := by
    rw [show -(3*u) = -u + -u + -u by ring, Real.exp_add, Real.exp_add]
    ring
  simpa only [mul_pow, omega_cubed, mul_one, Complex.ofReal_pow] using congrArg Complex.ofReal h

/-- Normalized Mellin coordinates of the actual polylogarithm quotient. -/
theorem radialQuotient_eq_integral_coordinates {s u : ℝ} (hs : 0 < s) (hu : 0 ≤ u)
    (hw : Integrable (mellinDensity s u))
    (hA : Integrable (fun y => mellinDensity s u y * rayA y))
    (hB : Integrable (fun y => mellinDensity s u y * rayB y)) :
    radialQuotient (s + 1) (Real.exp (-u)) =
      ⟨-(∫ y, mellinDensity s u y * rayA y) /
          ((3 : ℝ) ^ (s + 1) * ∫ y, mellinDensity s u y),
        (∫ y, mellinDensity s u y * rayB y) /
          ((3 : ℝ) ^ (s + 1) * ∫ y, mellinDensity s u y)⟩ := by
  let d := (3 : ℝ) ^ (s + 1) * ∫ y, mellinDensity s u y
  let a := ∫ y, mellinDensity s u y * rayA y
  let b := ∫ y, mellinDensity s u y * rayB y
  let g : ℂ := Real.Gamma (s + 1)
  let n := polylogSeries (s + 1) ((Real.exp (-u) : ℂ) * omega)
  let v := polylogSeries (s + 1) (Real.exp (-(3*u)) : ℂ)
  have hg : g ≠ 0 := by
    dsimp [g]
    exact_mod_cast (Real.Gamma_pos_of_pos (by linarith : 0 < s + 1)).ne'
  have hd : 0 < d := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (mellinDensity_mass_pos hu hw)
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hn : g * n = ⟨-a, b⟩ := gamma_numerator_coordinates hs hu hA hB
  have hv : g * v = (d : ℂ) := gamma_denominator_mass hs hu
  change radialQuotient (s + 1) (Real.exp (-u)) = ⟨-a / d, b / d⟩
  calc
    _ = n / v := by rw [radialQuotient, ray_cube_exp]
    _ = (g * n) / (g * v) := (mul_div_mul_left n v hg).symm
    _ = _ := by
      rw [hn, hv]
      apply (div_eq_iff hdc).2
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hd.ne']

end MO218158

/- MellinIntegrable.lean -/
open MeasureTheory Set
open scoped ENNReal

namespace MO218158

/-- Tonelli bounds the norm of the closed-form Mellin kernel by the sum of
the integrated norms of the series terms, including at the unit circle. -/
theorem mellinKernel_integrableOn {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    IntegrableOn (fun x : ℝ => ((x ^ s : ℝ) : ℂ) * (z / ((Real.exp x : ℂ) - z))) (Ioi 0) := by
  let K := fun x : ℝ => ((x ^ s : ℝ) : ℂ) * (z / ((Real.exp x : ℂ) - z))
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F := mellinTerm s z
  have hi (n : ℕ) : Integrable (F n) μ := mellinTerm_integrable (by linarith) z n
  have hsum : Summable (fun n : ℕ => ∫ x, ‖F n x‖ ∂μ) :=
    mellinTerm_summable_integral_norm hs hz
  have hnon (n : ℕ) : 0 ≤ ∫ x, ‖F n x‖ ∂μ := integral_nonneg fun x => norm_nonneg _
  have hK : Measurable K := by dsimp [K]; fun_prop
  change Integrable K μ
  refine ⟨hK.aestronglyMeasurable, ?_⟩
  change (∫⁻ x, ‖K x‖ₑ ∂μ) < ⊤
  have hray : ∀ᵐ x ∂μ, x ∈ Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
  calc
    _ ≤ ∫⁻ x, ∑' n, ‖F n x‖ₑ ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hray] with x hx
      have h : (∑' n, F n x) = K x := mellinTerm_tsum (s := s) hx hz
      rw [← h]
      exact enorm_tsum_le_tsum_enorm
    _ = ∑' n, ∫⁻ x, ‖F n x‖ₑ ∂μ :=
      lintegral_tsum (fun n => (hi n).aestronglyMeasurable.aemeasurable.enorm)
    _ = ∑' n, ENNReal.ofReal (∫ x, ‖F n x‖ ∂μ) :=
      tsum_congr fun n => (ofReal_integral_norm_eq_lintegral_enorm (hi n)).symm
    _ = ENNReal.ofReal (∑' n, ∫ x, ‖F n x‖ ∂μ) :=
      (ENNReal.ofReal_tsum_of_nonneg hnon hsum).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

end MO218158

/- WeightedIntegrability.lean -/
open MeasureTheory Set

namespace MO218158

private theorem integrable_of_vanishes_below {f : ℝ → ℝ} {u : ℝ}
    (hint : IntegrableOn f (Ioi u)) (hzero : ∀ y, y ≤ u → f y = 0) : Integrable f := by
  classical
  have heq : (Ioi u).indicator f = f := by
    funext y
    by_cases hy : u < y
    · exact Set.indicator_of_mem (show y ∈ Ioi u from hy) f
    · simp [Set.indicator, hy, hzero y (le_of_not_gt hy)]
  simpa only [heq] using (integrable_indicator_iff measurableSet_Ioi).2 hint

/-- The tripled, positive-real Mellin kernel gives an integrable density on the entire line. -/
theorem mellinDensity_integrable {s u : ℝ} (hs : 0 < s) (hu : 0 ≤ u) :
    Integrable (mellinDensity s u) := by
  let v := Real.exp (-(3 * u))
  let F : ℝ → ℝ := fun t => t ^ s * (v / (Real.exp t - v))
  have hv : ‖(v : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hF : IntegrableOn F (Ioi 0) := by
    have hreal : IntegrableOn (fun x : ℝ =>
      (((x ^ s : ℝ) : ℂ) * ((v : ℂ) / ((Real.exp x : ℂ) - (v : ℂ)))).re) (Ioi 0) :=
      (mellinKernel_integrableOn hs hv).re
    refine hreal.congr_fun ?_ measurableSet_Ioi
    intro t _
    change (((t ^ s : ℝ) : ℂ) * ((v : ℂ) / ((Real.exp t : ℂ) - (v : ℂ)))).re =
      t ^ s * (v / (Real.exp t - v))
    rw [← Complex.ofReal_sub, ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hshift : IntegrableOn (fun y : ℝ => F (3 * (y - u))) (Ioi u) :=
    (integrableOn_Ioi_mul_sub_iff F u (show (0 : ℝ) < 3 by norm_num)).2 hF
  let d : ℝ := (3 : ℝ) ^ (s + 1)
  have hd : d ≠ 0 := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _).ne'
  have hscaled : IntegrableOn (fun y : ℝ => (3 / d) * F (3 * (y - u))) (Ioi u) :=
    Integrable.const_mul hshift _
  apply integrable_of_vanishes_below (u := u)
  · refine hscaled.congr_fun ?_ measurableSet_Ioi
    intro y hy
    have h : 3 * F (3 * (y - u)) = d * mellinDensity s u y :=
      denominator_density_kernel (s := s) hy
    calc
      (3 / d) * F (3 * (y - u)) = d⁻¹ * (3 * F (3 * (y - u))) := by
        rw [div_eq_mul_inv]
        ring
      _ = mellinDensity s u y := by rw [h, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  · intro y hy
    simp [mellinDensity, not_lt.mpr hy]

/-- The real and imaginary projections of the shifted numerator give the two
integrable coordinate moments, including their zero extension off the ray. -/
theorem mellinDensity_ray_integrable {s u : ℝ} (hs : 0 < s) (hu : 0 ≤ u) :
    Integrable (fun y => mellinDensity s u y * rayA y) ∧
    Integrable (fun y => mellinDensity s u y * rayB y) := by
  let z : ℂ := (Real.exp (-u) : ℂ) * radialOmega
  let F : ℝ → ℂ := fun t => ((t ^ s : ℝ) : ℂ) * (z / ((Real.exp t : ℂ) - z))
  have hroot : ‖radialOmega‖ = 1 := by
    rw [← exp_two_pi_I_div_three]
    exact omega_norm
  have hz : ‖z‖ ≤ 1 := by
    change ‖(Real.exp (-u) : ℂ) * radialOmega‖ ≤ 1
    rw [norm_mul, hroot, mul_one, Complex.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hF : IntegrableOn (fun y : ℝ => F (y - u)) (Ioi u) :=
    (integrableOn_Ioi_sub_iff F u).2 (mellinKernel_integrableOn hs hz)
  let K : ℝ → ℂ := fun y => (mellinDensity s u y : ℂ) * (⟨-rayA y, rayB y⟩ : ℂ)
  have hK : IntegrableOn K (Ioi u) := by
    refine hF.congr_fun ?_ measurableSet_Ioi
    intro y hy
    have hy' : 0 < y := lt_of_le_of_lt hu hy
    dsimp only [F, z, K]
    rw [rayA_of_pos hy', rayB_of_pos hy']
    exact numerator_density_kernel hu hy
  have hneg : IntegrableOn (fun y => -(K y).re) (Ioi u) := Integrable.neg hK.re
  have him : IntegrableOn (fun y => (K y).im) (Ioi u) := hK.im
  constructor
  · apply integrable_of_vanishes_below (u := u)
    · refine hneg.congr_fun ?_ measurableSet_Ioi
      intro y _
      change -((mellinDensity s u y : ℂ) * (⟨-rayA y, rayB y⟩ : ℂ)).re =
        mellinDensity s u y * rayA y
      simp [Complex.mul_re]
    · intro y hy
      simp [mellinDensity, not_lt.mpr hy]
  · apply integrable_of_vanishes_below (u := u)
    · refine him.congr_fun ?_ measurableSet_Ioi
      intro y _
      change ((mellinDensity s u y : ℂ) * (⟨-rayA y, rayB y⟩ : ℂ)).im =
        mellinDensity s u y * rayB y
      simp [Complex.mul_im]
    · intro y hy
      simp [mellinDensity, not_lt.mpr hy]

theorem mellinDensity_weighted_integrable {s u : ℝ} (hs : 0 < s) (hu : 0 ≤ u) :
    Integrable (mellinDensity s u) ∧
    Integrable (fun y => mellinDensity s u y * rayA y) ∧
    Integrable (fun y => mellinDensity s u y * rayB y) :=
  ⟨mellinDensity_integrable hs hu, mellinDensity_ray_integrable hs hu⟩

end MO218158

/- Finish.lean -/
open MeasureTheory OMA.S_mo_218158

namespace MO218158

private noncomputable def mass (s u : ℝ) := ∫ y, mellinDensity s u y
private noncomputable def coord (s u : ℝ) (f : ℝ → ℝ) := ∫ y, f y * mellinDensity s u y
private noncomputable def mean (s u : ℝ) (f : ℝ → ℝ) := coord s u f / mass s u

private theorem density_order {s u x y : ℝ} (hs : 0 < s) (hu : 0 ≤ u) (hxy : x ≤ y) :
    mellinDensity s u x * mellinDensity s 0 y ≤ mellinDensity s u y * mellinDensity s 0 x := by
  rw [mellinDensity_eq_tilt_mul hs hu x, mellinDensity_eq_tilt_mul hs hu y]
  have h := mellinTilt_monotone hs.le hu hxy
  have h' := mul_le_mul_of_nonneg_right h
    (mul_nonneg (mellinDensity_nonneg le_rfl s x) (mellinDensity_nonneg le_rfl s y))
  linarith only [h']

private theorem positive_B {s u : ℝ} (hs : 0 < s) (hu : 0 ≤ u) :
    0 < coord s u rayB := by
  have hb := (mellinDensity_weighted_integrable hs hu).2.2
  have h := mellinDensity_kernelB_mass_pos hu (by
    simpa only [← density_mul_rayB hu] using hb)
  simpa only [coord, mul_comm (rayB _) _, density_mul_rayB hu] using h

private theorem ray_means_order {s u : ℝ} (hs : 0 < s) (hu : 0 ≤ u) :
    mean s 0 rayA ≤ mean s u rayA ∧ mean s 0 rayB ≤ mean s u rayB ∧
    coord s u rayA / coord s u rayB ≤ coord s 0 rayA / coord s 0 rayB := by
  obtain ⟨hw₀, hA₀, hB₀⟩ := mellinDensity_weighted_integrable hs (show (0:ℝ) ≤ 0 from le_rfl)
  obtain ⟨hw, hA, hB⟩ := mellinDensity_weighted_integrable hs hu
  have m₀ := mellinDensity_mass_pos le_rfl hw₀
  have m := mellinDensity_mass_pos hu hw
  have inc {f : ℝ → ℝ} (hf : Monotone f)
      (h₀ : Integrable (fun y => mellinDensity s 0 y * f y))
      (h₁ : Integrable (fun y => mellinDensity s u y * f y)) :
      mean s 0 f ≤ mean s u f := by
    refine weightedMean_le_of_likelihoodRatio hw₀ hw ?_ ?_ m₀ m hf
      (fun _ _ hxy => density_order hs hu hxy)
    · simpa only [mul_comm] using h₀
    · simpa only [mul_comm] using h₁
  refine ⟨inc rayA_monotone hA₀ hA, inc rayB_monotone hB₀ hB, ?_⟩
  let weight (t y : ℝ) := rayB y * mellinDensity s t y
  have htilted : ∀ ⦃x y : ℝ⦄, x ≤ y → weight u x * weight 0 y ≤ weight u y * weight 0 x := by
    intro x y hxy
    have h := mul_le_mul_of_nonneg_left (density_order hs hu hxy)
      (mul_nonneg (rayB_nonneg x) (rayB_nonneg y))
    dsimp [weight]
    linarith only [h]
  have heq (t y : ℝ) : -rayG y * weight t y = -(rayA y * mellinDensity s t y) := by
    dsimp [weight]
    rw [← rayB_mul_rayG y]
    ring
  have ht (t : ℝ) (ht : 0 ≤ t) : Integrable (fun y => -rayG y * weight t y) := by
    simp only [heq]
    have hA' : Integrable (fun y => rayA y * mellinDensity s t y) :=
      ((mellinDensity_weighted_integrable hs ht).2.1).congr
        (Filter.Eventually.of_forall (fun y => mul_comm (mellinDensity s t y) (rayA y)))
    exact hA'.neg
  have hc := weightedMean_le_of_likelihoodRatio (w₀ := weight 0) (w₁ := weight u)
    (f := fun y => -rayG y) (by simpa only [weight, mul_comm] using hB₀)
    (by simpa only [weight, mul_comm] using hB) (ht 0 le_rfl) (ht u hu)
    (positive_B hs le_rfl) (positive_B hs hu) (fun _ _ h => neg_le_neg (rayG_antitone h)) htilted
  simpa only [heq, weight, integral_neg, neg_div, neg_le_neg_iff, coord] using hc

private theorem ray_geometric_order {s u : ℝ} (hs : 0 < s) (hu : 0 ≤ u) :
    ‖radialQuotient (s+1) 1‖ ≤ ‖radialQuotient (s+1) (Real.exp (-u))‖ ∧
    0 ≤ (radialQuotient (s+1) (Real.exp (-u))).arg ∧
    (radialQuotient (s+1) (Real.exp (-u))).arg ≤ (radialQuotient (s+1) 1).arg := by
  let k := (3:ℝ) ^ (s+1)
  have hk : 0 < k := Real.rpow_pos_of_pos (by norm_num) _
  have hm (t : ℝ) (h : 0 ≤ t) : 0 < mass s t :=
    mellinDensity_mass_pos h (mellinDensity_integrable hs h)
  have coords (t : ℝ) (h : 0 ≤ t) :
      radialQuotient (s+1) (Real.exp (-t)) =
      ⟨-(mean s t rayA) / k, mean s t rayB / k⟩ := by
    obtain ⟨hw, hA, hB⟩ := mellinDensity_weighted_integrable hs h
    have moment (f : ℝ → ℝ) : (∫ y, mellinDensity s t y * f y) = coord s t f := by
      unfold coord
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun y => mul_comm (mellinDensity s t y) (f y))
    rw [radialQuotient_eq_integral_coordinates hs h hw hA hB, moment rayA, moment rayB]
    apply Complex.ext
    · change -(coord s t rayA) / (k * mass s t) = -(coord s t rayA / mass s t) / k
      simp only [neg_div, div_div, mul_comm (mass s t) k]
    · change coord s t rayB / (k * mass s t) = (coord s t rayB / mass s t) / k
      simp only [div_div, mul_comm (mass s t) k]
  obtain ⟨hA, hB, hratio⟩ := ray_means_order hs hu
  have mA : 0 ≤ mean s 0 rayA := div_nonneg
    (integral_nonneg fun x => mul_nonneg (rayA_nonneg x) (mellinDensity_nonneg le_rfl _ _)) (hm 0 le_rfl).le
  have mB : 0 < mean s 0 rayB := div_pos (positive_B hs le_rfl) (hm 0 le_rfl)
  have ratio (t : ℝ) (ht : 0 ≤ t) :
      mean s t rayA / mean s t rayB = coord s t rayA / coord s t rayB := by
    unfold mean
    field_simp [(hm t ht).ne', (positive_B hs ht).ne']
    <;> ring
  exact geometry_of_scaled_means hk mA mB
    (by simpa only [neg_zero, Real.exp_zero] using coords 0 le_rfl)
    (coords u hu) hA hB (by simpa only [ratio u hu, ratio 0 le_rfl] using hratio)

/-- The complete implication in the submitted statement. -/
theorem dominance {c s r : ℝ} (hc : 0 < c)
    (huniq : ∀ t : ℝ, 0 < t → rootValue 1 omega t = rootValue 3 1 t → t = c)
    (hcs : c < s) (hr : 0 < r) (hr1 : r < 1) :
    rootValue 1 ((r : ℂ)*omega) s > rootValue 3 ((r : ℂ)*omega) s := by
  have hu : 0 ≤ -Real.log r := neg_nonneg.mpr (Real.log_nonpos hr.le hr1.le)
  have h := ray_geometric_order (lt_trans hc hcs) hu
  simp only [neg_neg, Real.exp_log hr] at h
  exact radial_dominance_of_comparisons hc huniq hcs hr hr1 h.1 h.2.1 h.2.2

/-- The proposition copied verbatim from the statement PR, including the crossing equality. -/
theorem full_statement :
    ∀ c : ℝ, 0 < c →
      rootValue 1 omega c = rootValue 3 1 c →
      (∀ t : ℝ, 0 < t → rootValue 1 omega t = rootValue 3 1 t → t = c) →
      ∀ s r : ℝ, c < s → 0 < r → r < 1 →
        rootValue 1 ((r : ℂ) * omega) s > rootValue 3 ((r : ℂ) * omega) s := by
  intro c hc _ huniq s r hcs hr hr1
  exact dominance hc huniq hcs hr hr1

end MO218158

#print axioms MO218158.scaled_gamma_moment
#print axioms MO218158.polylog_sum_of_moments
#print axioms MO218158.scaled_gamma_integrable
#print axioms MO218158.mellinTerm_integrable
#print axioms MO218158.mellinTerm_integral_norm
#print axioms MO218158.mellinTerm_summable_integral_norm
#print axioms MO218158.polylog_mellin_integral_of_series
#print axioms MO218158.mellinTerm_tsum
#print axioms MO218158.polylog_mellin_integral
#print axioms MO218158.above_after_unique_crossing
#print axioms MO218158.summable_polylog_terms
#print axioms MO218158.continuousAt_polylogSeries_order
#print axioms MO218158.tendsto_polylogSeries_order_atTop
#print axioms MO218158.omega_norm
#print axioms MO218158.omega_in_slitPlane
#print axioms MO218158.boundary_difference_limit
#print axioms MO218158.boundary_difference_continuous
#print axioms MO218158.boundary_above_of_unique
#print axioms MO218158.integral_Ioi_sub_eq
#print axioms MO218158.integrableOn_Ioi_sub_iff
#print axioms MO218158.smul_integral_Ioi_mul_sub
#print axioms MO218158.integrableOn_Ioi_mul_sub_iff
#print axioms MO218158.polylog_mellin_shifted
#print axioms MO218158.polylog_mellin_tripled
#print axioms MO218158.radial_mellin_common_domain
#print axioms MO218158.arg_le_of_upper_ratio_le
#print axioms MO218158.norm_le_of_quadrant_coordinates
#print axioms MO218158.geometry_of_quadrant_coordinates
#print axioms MO218158.geometry_of_scaled_means
#print axioms MO218158.weightedMean_le_of_likelihoodRatio
#print axioms MO218158.weightedMean_le_of_monotone_tilt
#print axioms MO218158.exp_two_pi_I_div_three
#print axioms MO218158.radialOmega_quadratic
#print axioms MO218158.mellin_kernel_algebra
#print axioms MO218158.mellin_kernel_cartesian_root
#print axioms MO218158.kernel_coordinates
#print axioms MO218158.kernelA_pos
#print axioms MO218158.kernelB_pos
#print axioms MO218158.kernelA_strictMonoOn
#print axioms MO218158.kernelB_strictMonoOn
#print axioms MO218158.kernel_ratio_pos
#print axioms MO218158.kernel_ratio
#print axioms MO218158.kernel_ratio_strictAntiOn
#print axioms MO218158.scaled_kernel_order
#print axioms MO218158.mellinShiftRatio_nonneg
#print axioms MO218158.mellinShiftRatio_of_le
#print axioms MO218158.mellinShiftRatio_of_gt
#print axioms MO218158.mellinShiftRatio_monotone
#print axioms MO218158.mellinTilt_nonneg
#print axioms MO218158.mellinTilt_monotone
#print axioms MO218158.mellinDensity_nonneg
#print axioms MO218158.mellinDensity_eq_tilt_mul
#print axioms MO218158.numerator_density_kernel
#print axioms MO218158.denominator_density_kernel
#print axioms MO218158.mellinDensity_pos_of_lt
#print axioms MO218158.mellinDensity_mass_pos
#print axioms MO218158.mellinDensity_kernelB_mass_pos
#print axioms MO218158.rayA_nonneg
#print axioms MO218158.rayB_nonneg
#print axioms MO218158.rayG_pos
#print axioms MO218158.rayA_monotone
#print axioms MO218158.rayB_monotone
#print axioms MO218158.rayG_antitone
#print axioms MO218158.rayB_mul_rayG
#print axioms MO218158.rayA_of_nonpos
#print axioms MO218158.rayB_of_nonpos
#print axioms MO218158.rayG_of_nonpos
#print axioms MO218158.rayA_of_pos
#print axioms MO218158.rayB_of_pos
#print axioms MO218158.rayG_of_pos
#print axioms MO218158.rayG_eq_kernel_ratio
#print axioms MO218158.ray_kernels_on_density_support
#print axioms MO218158.density_mul_rayA
#print axioms MO218158.density_mul_rayB
#print axioms MO218158.principal_root_re_le
#print axioms MO218158.normalized_gt_iff
#print axioms MO218158.omega_cubed
#print axioms MO218158.radial_denominator_positive_real
#print axioms MO218158.normalized_ray_iff
#print axioms MO218158.radial_dominance_of_comparisons
#print axioms MO218158.gamma_numerator_coordinates
#print axioms MO218158.gamma_denominator_mass
#print axioms MO218158.radialQuotient_eq_integral_coordinates
#print axioms MO218158.mellinKernel_integrableOn
#print axioms MO218158.mellinDensity_integrable
#print axioms MO218158.mellinDensity_ray_integrable
#print axioms MO218158.mellinDensity_weighted_integrable
#print axioms MO218158.dominance
#print axioms MO218158.full_statement
