import RedCard.Digits
import RedCard.Mass

/-! The leading constant, a bound for the squared mean, and a
general conversion of a three-quarter power error to a limit. -/
noncomputable section
namespace RedCard
open Filter Real Topology

/-- Coefficient of the number of red-black pairs, in squared dollars. -/
def varianceRate (a : ℝ) : ℝ :=
  2*a^2*(1-a^2) - π*(1-a^2)^2

/-- A rational enclosure.  With l = 1 - a², the expression
2l - (2 + π)l² is decreasing throughout the interval used below. -/
theorem variance_digits {a : ℝ} (ha : IsContact a) :
    0.143038 < varianceRate a ∧ varianceRate a < 0.143040 := by
  obtain ⟨hl,hu⟩ := contact_interval ha
  let l := 1-a^2
  have hlo : 0.294527674224 ≤ l := by unfold l; nlinarith [ha.1]
  have hhi : l ≤ 0.294529354071 := by unfold l; nlinarith
  rw [show varianceRate a = 2*l - (2+π)*l^2 by unfold l varianceRate; ring]
  constructor
  · have h1 := mul_le_mul_of_nonneg_right Real.pi_lt_d6.le (sq_nonneg l)
    have h2 := mul_nonneg (sub_nonneg.mpr hhi)
      (show 0 ≤ (2+3.141593)*(l+0.294529354071)-2 by linarith)
    linarith only [h1,h2]
  · have h1 := mul_le_mul_of_nonneg_right Real.pi_gt_d6.le (sq_nonneg l)
    have h2 := mul_nonneg (sub_nonneg.mpr hlo)
      (show 0 ≤ (2+3.141592)*(l+0.294527674224)-2 by linarith)
    linarith only [h1,h2]

/-- At the balanced start a uniform bound B for the comparison error
already determines the square of the mean to order √m. -/
theorem square_mean_bound {l B : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1) (hB : 0 < B)
    (m : ℕ) (hm : 1 ≤ m) (hD : |D l m m| ≤ B) :
    |(V m m)^2 - π*l^2*m| ≤ (B*(B+6)+2)*√m := by
  have hs : 1 ≤ √m := Real.one_le_sqrt.mpr (by exact_mod_cast hm)
  have hh := H_pos m m
  have he : |V m m + l*H m m| ≤ (B+6)*√m := by
    rw [abs_of_nonneg (add_nonneg (V_nonneg _ _) (by positivity))]
    have hV := (abs_le.mp hD).2
    unfold D at hV
    have hu := (mul_le_of_le_one_left hh.le hl').trans (H_diag_le m hm)
    linarith only [hV,hu,le_mul_of_one_le_right hB.le hs]
  have h₁ := mul_le_mul hD he (abs_nonneg _) hB.le
  rw [← abs_mul] at h₁
  obtain ⟨hd,hu⟩ := H_sq_bounds m
  have h₂ : |l^2*((H m m)^2 - π*m)| ≤ 2*√m := by
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hd))]
    have hsq : l^2 ≤ 1 := by nlinarith
    have ht := mul_le_of_le_one_left (sub_nonneg.mpr hd) hsq
    linarith only [ht,hu,Real.pi_lt_four,hs]
  rw [show (V m m)^2 - π*l^2*m =
      D l m m * (V m m + l*H m m) + l^2*((H m m)^2 - π*m) by unfold D; ring]
  refine (abs_add_le ..).trans ((add_le_add h₁ h₂).trans ?_)
  exact le_of_eq (by ring)

theorem quarter_power (m : ℕ) : (√(√m))^3 = (m:ℝ)^(3/4:ℝ) := by
  have hm := Nat.cast_nonneg (α := ℝ) m
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hm,
    ← Real.rpow_mul_natCast hm]
  norm_num

theorem limit_of_variance_bound {f : ℕ → ℝ} {d C : ℝ}
    (h : ∀ m : ℕ, 1 ≤ m → |f m - d*m| ≤ C*(m:ℝ)^(3/4:ℝ)) :
    Tendsto (fun m : ℕ => f m / m) atTop (𝓝 d) := by
  have hw : Tendsto (fun n : ℕ => C*(n:ℝ)^(-(1/4:ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/4 by norm_num) |>.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hw
  · exact Eventually.of_forall fun _ => norm_nonneg _
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr hm
  rw [Real.norm_eq_abs, show f m / m - d = (f m - d*m)/m by field_simp,
    abs_div, abs_of_pos hp, show -(1/4:ℝ) = 3/4-1 by norm_num,
    Real.rpow_sub_one hp.ne', ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h m hm) hp.le

end RedCard
