import RedCard.Base

/-! Estimates for a power weight at successive deck sizes. -/
noncomputable section
namespace RedCard
open Real

/-- Power weight for the error bound. -/
def wt (e t : ℝ) : ℝ := t ^ (-e) / Real.sqrt t

theorem wt_pos {e t : ℝ} (ht : 0 < t) : 0 < wt e t := by
  unfold wt
  positivity

theorem wt_lower {e t : ℝ} (he : 0 < e) (he' : e ≤ 1/100) (ht : 1 ≤ t) :
    1 / t ≤ wt e t := by
  have ht0 : 0 < t := by linarith
  rw [wt, Real.sqrt_eq_rpow, ← Real.rpow_sub ht0, one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le ht (by linarith [he, he'])

/-- The extra contribution of the power factor is bounded by the tangent
inequalities for the logarithm and exponential. -/
private lemma power_drop {e t : ℝ} (he : 0 < e) (ht : 2 ≤ t) :
    0 ≤ t * (1 - (t / (t-1)) ^ (-e)) ∧ t * (1 - (t / (t-1)) ^ (-e)) ≤ 2*e := by
  have ht0 : 0 < t := by linarith
  have hu : 0 < t - 1 := by linarith
  let q := t / (t-1)
  have hq : 1 ≤ q := (le_div_iff₀ hu).mpr (by linarith)
  have hq' : q ≤ 2 := (div_le_iff₀ hu).mpr (by linarith)
  have hq0 : 0 < q := by linarith
  have hqstep : t * (q-1) = q := by
    unfold q
    field_simp
    ring
  have hd : 1 - q ^ (-e) ≤ (q - 1) * e := by
    rw [Real.rpow_def_of_pos hq0]
    nlinarith only [Real.add_one_le_exp (Real.log q * (-e)),
      mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos hq0) he.le]
  constructor
  · exact mul_nonneg ht0.le (sub_nonneg.mpr
      (Real.rpow_le_one_of_one_le_of_nonpos hq (neg_nonpos.mpr he.le)))
  · calc
      t * (1 - q ^ (-e)) ≤ t * ((q - 1) * e) := mul_le_mul_of_nonneg_left hd ht0.le
      _ = q * e := by rw [← mul_assoc, hqstep]
      _ ≤ 2 * e := mul_le_mul_of_nonneg_right hq' he.le

/-- Two-sided bounds for the relative change, together with the error
compared with the square-root factor alone. -/
theorem wt_ratio {e t : ℝ} (he : 0 < e) (he' : e ≤ 1/100) (ht : 2 ≤ t) :
    1/2 ≤ t * (1 - wt e t / wt e (t-1)) ∧
      t * (1 - wt e t / wt e (t-1)) ≤ 3/4 ∧
      t * (Real.sqrt (t-1) / Real.sqrt t - wt e t / wt e (t-1)) ≤ 2*e := by
  have ht0 : 0 < t := by linarith
  have hu : 0 < t - 1 := by linarith
  let z := √(t-1) / √t
  have hz0 : 0 < z := by unfold z; positivity
  have hz1 : z ≤ 1 := (div_le_one (Real.sqrt_pos_of_pos ht0)).mpr
    (Real.sqrt_le_sqrt (by linarith))
  have hzsq : z ^ 2 = (t-1) / t := by
    unfold z
    rw [div_pow, Real.sq_sqrt hu.le, Real.sq_sqrt ht0.le]
  have hz2 : 1/2 ≤ z := by
    have hh : 1/2 ≤ z ^ 2 := by rw [hzsq, le_div_iff₀ ht0]; linarith
    nlinarith only [hh, mul_le_mul_of_nonneg_left hz1 hz0.le]
  have hprod : t * (1-z) * (1+z) = 1 := by
    calc
      _ = t * (1-z^2) := by ring
      _ = 1 := by rw [hzsq]; field_simp; ring
  have hp : 0 < 1+z := by positivity
  have hlo : 1/2 ≤ t * (1-z) := by
    rw [← mul_le_mul_iff_left₀ hp, hprod]
    linarith
  have hhi : t * (1-z) ≤ 2/3 := by
    rw [← mul_le_mul_iff_left₀ hp, hprod]
    linarith
  have hw : wt e t / wt e (t-1) = z * (t / (t-1)) ^ (-e) := by
    unfold wt z
    rw [Real.div_rpow ht0.le hu.le]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  obtain ⟨hl, hh⟩ := power_drop he ht
  have hd : t * (z - wt e t / wt e (t-1)) = z * (t * (1 - (t / (t-1)) ^ (-e))) := by
    rw [hw]
    ring
  have hd0 : 0 ≤ t * (z - wt e t / wt e (t-1)) := by
    rw [hd]
    exact mul_nonneg hz0.le hl
  have hd1 : t * (z - wt e t / wt e (t-1)) ≤ 2 * e := by
    rw [hd]
    exact (mul_le_of_le_one_left hl hz1).trans hh
  exact ⟨by linarith only [hlo, hd0], by linarith only [hhi, hd1, he'], hd1⟩

end RedCard
