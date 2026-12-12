import RedCard.Normal
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Certifying the value to the nearest hundredth of a cent

Use two rational polynomials of degree eleven. The lower polynomial is a
truncated series with a rounded-down constant. For the upper polynomial
we round up and increase the top coefficient by 1/20000. The sign of
the differential residual certifies both approximations on [0,1].
-/

noncomputable section
namespace RedCard
open Real

private def p (u b x : ℝ) : ℝ :=
  u * (1 + x ^ 2 / 2 + x ^ 4 / 8 + x ^ 6 / 48 + x ^ 8 / 384 + x ^ 10 / 3840) +
  (x + x ^ 3 / 3 + x ^ 5 / 15 + x ^ 7 / 105 + x ^ 9 / 945 + x ^ 11 / 10395) +
  b * x ^ 11

private def remSign (u b x : ℝ) : ℝ :=
  b * (11 - x ^ 2) - u * x / 3840 - x ^ 2 / 10395

/-- After subtracting 1 + x p(x), only three powers remain. -/
private theorem p_deriv (u b x : ℝ) :
    HasDerivAt (p u b) (1 + x * p u b x + x ^ 10 * remSign u b x) x := by
  have hx := hasDerivAt_id' x
  have d₂ := ((hx.fun_pow 2).div_const 2).const_add 1
  have d₄ := d₂.fun_add ((hx.fun_pow 4).div_const 8)
  have d₆ := d₄.fun_add ((hx.fun_pow 6).div_const 48)
  have d₈ := d₆.fun_add ((hx.fun_pow 8).div_const 384)
  have even := (d₈.fun_add ((hx.fun_pow 10).div_const 3840)).const_mul u
  have d₃ := hx.fun_add ((hx.fun_pow 3).div_const 3)
  have d₅ := d₃.fun_add ((hx.fun_pow 5).div_const 15)
  have d₇ := d₅.fun_add ((hx.fun_pow 7).div_const 105)
  have d₉ := d₇.fun_add ((hx.fun_pow 9).div_const 945)
  have odd := d₉.fun_add ((hx.fun_pow 11).div_const 10395)
  convert! (even.fun_add odd).fun_add ((hx.fun_pow 11).const_mul b) using 1
  unfold p remSign
  ring

private def err (u b x : ℝ) : ℝ :=
  (p u b x - mills x) * Real.exp (-(x ^ 2) / 2)

private theorem err_deriv (u b x : ℝ) :
    HasDerivAt (err u b) (x ^ 10 * remSign u b x * Real.exp (-(x ^ 2) / 2)) x := by
  have he := ((((hasDerivAt_id' x).fun_pow 2).fun_neg).div_const 2).exp
  convert! ((p_deriv u b x).fun_sub (hasDerivAt_mills x)).fun_mul he using 1
  ring

private theorem error_formula (u b : ℝ) {z : ℝ} (hz : 0 < z) :
    ∃ t : ℝ, 0 < t ∧ t < z ∧
      (p u b z - mills z) * Real.exp (-(z ^ 2) / 2) =
        (u - √(π / 2)) + (t ^ 10 * Real.exp (-(t ^ 2) / 2) * z) * remSign u b t := by
  have hc : Continuous (err u b) :=
    continuous_iff_continuousAt.mpr fun x => (err_deriv u b x).continuousAt
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (err u b)
    (fun x => x ^ 10 * remSign u b x * Real.exp (-(x ^ 2) / 2)) hz hc.continuousOn
    (fun x _ => err_deriv u b x)
  have h0 : err u b 0 = u - √(π / 2) := by simp [err, p]
  rw [h0, sub_zero, eq_div_iff hz.ne'] at he
  refine ⟨t, ht.1, ht.2, ?_⟩
  unfold err at he
  linear_combination -he

private theorem p_lower {z : ℝ} (hz : 0 < z) : p 1.253314 0 z ≤ mills z := by
  have h0 : 1.253314 ≤ √(π / 2) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith [pi_gt_d6])
  obtain ⟨t, ht, _, he⟩ := error_formula 1.253314 0 hz
  have h : remSign 1.253314 0 t ≤ 0 := by unfold remSign; nlinarith
  apply sub_nonpos.mp
  apply nonpos_of_mul_nonpos_left _ (Real.exp_pos (-(z ^ 2) / 2))
  rw [he]
  exact add_nonpos (sub_nonpos.mpr h0) (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)

private theorem p_upper {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1) :
    mills z ≤ p 1.253315 (1 / 20000) z := by
  have h0 : √(π / 2) ≤ 1.253315 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [pi_lt_d6]⟩
  obtain ⟨t, ht, ht', he⟩ := error_formula 1.253315 (1 / 20000) hz
  have h : 0 ≤ remSign 1.253315 (1 / 20000) t := by
    have hu := ht'.le.trans hz'
    unfold remSign
    nlinarith [show t ^ 2 ≤ 1 by nlinarith]
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (Real.exp_pos (-(z ^ 2) / 2))
  rw [he]
  exact add_nonneg (sub_nonneg.mpr h0) (mul_nonneg (by positivity) h)

private theorem lower_sign : 0 < (1 - 0.839923 ^ 2) * mills 0.839923 - 0.839923 := by
  apply sub_pos.mpr
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left
    (p_lower (z := 0.839923) (by norm_num)) (by norm_num))
  norm_num [p]

private theorem upper_sign : (1 - 0.839924 ^ 2) * mills 0.839924 - 0.839924 < 0 := by
  apply sub_neg.mpr
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (p_upper (z := 0.839924) (by norm_num) (by norm_num)) (by norm_num)) _
  norm_num [p]

/-- A certified interval for the contact point. -/
theorem contact_interval {a : ℝ} (ha : IsContact a) : 0.839923 < a ∧ a < 0.839924 := by
  let f (z : ℝ) := (1 - z ^ 2) * mills z - z
  have hc : Continuous f :=
    ((continuous_const.sub (continuous_id.pow 2)).mul continuous_mills).sub continuous_id
  obtain ⟨x, hx, he⟩ := intermediate_value_Ioo' (by norm_num : (0.839923 : ℝ) ≤ 0.839924)
    hc.continuousOn (show 0 ∈ Set.Ioo (f 0.839924) (f 0.839923) from ⟨upper_sign, lower_sign⟩)
  have hc' : IsContact x := ⟨lt_trans (by norm_num) hx.1, lt_trans hx.2 (by norm_num),
    sub_eq_zero.mp he⟩
  rw [existsUnique_contact.unique ha hc']
  exact hx

/-- These bounds imply that a squared, expressed in cents, rounds to 70.55. -/
theorem cents {a : ℝ} (ha : IsContact a) : 0.70547 < a ^ 2 ∧ a ^ 2 < 0.70548 := by
  obtain ⟨hl, hu⟩ := contact_interval ha
  exact ⟨lt_trans (by norm_num) ((sq_lt_sq₀ (by norm_num) ha.1.le).mpr hl),
    lt_trans ((sq_lt_sq₀ ha.1.le (by norm_num)).mpr hu) (by norm_num)⟩

end RedCard
