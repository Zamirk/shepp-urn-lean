import RedCard.Normal

/-!
# Local consistency of the normal approximation

The residual in the two-card spatial recurrence vanishes through order two
at step size zero. Its third derivative is bounded uniformly on a compact
rectangle. Three applications of the mean value theorem give a cubic bound.
-/

noncomputable section
namespace RedCard

private theorem bound_from_deriv {f f' : ℝ → ℝ} {C h : ℝ} (n : ℕ)
    (hd : ∀ x, HasDerivAt f (f' x) x) (h₀ : f 0 = 0)
    (hC : 0 < C) (hh : 0 < h)
    (hb : ∀ t, 0 < t → t < h → |f' t| ≤ C * t ^ n) :
    |f h| ≤ C * h ^ (n + 1) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f f' hh hc.continuousOn (fun x _ => hd x)
  rw [h₀, sub_zero, sub_zero, eq_div_iff hh.ne'] at he
  rw [← he, abs_mul, abs_of_pos hh, pow_succ, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((hb t ht.1 ht.2).trans ?_) hh.le
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2.le n) hC.le

theorem mills_bounded :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, 0 ≤ z → z ≤ 4 → |mills z| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 4)).exists_bound_of_continuousOn
    continuous_mills.continuousOn
  refine ⟨max C 1, lt_max_of_lt_right zero_lt_one, fun z hz hz' => le_max_of_le_left ?_⟩
  simpa only [Real.norm_eq_abs] using hC z ⟨hz, hz'⟩

/-- Linearization at the centre, used for odd deck sizes. -/
theorem mills_linear :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      |mills z - (Real.sqrt (Real.pi / 2) + z)| ≤ C * z ^ 2 := by
  obtain ⟨C, hC, hM⟩ := mills_bounded
  refine ⟨C, hC, fun z hz hz' => ?_⟩
  rcases hz.eq_or_lt with he | hp
  · subst z
    simp
  let f (x : ℝ) := mills x - (Real.sqrt (Real.pi / 2) + x)
  have hd (x : ℝ) : HasDerivAt f (x * mills x) x := by
    convert! (hasDerivAt_mills x).fun_sub ((hasDerivAt_id' x).const_add
      (Real.sqrt (Real.pi / 2))) using 1
    ring
  apply bound_from_deriv 1 hd (by simp [f]) hC hp
  intro t ht ht'
  rw [abs_mul, abs_of_pos ht, pow_one, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM t ht.le (by linarith)) ht.le

private def m₁ (x : ℝ) := 1 + x * mills x
private def m₂ (x : ℝ) := mills x + x * m₁ x
private def m₃ (x : ℝ) := 2 * m₁ x + x * m₂ x

private theorem deriv_m₁ (x : ℝ) : HasDerivAt m₁ (m₂ x) x := by
  convert! ((hasDerivAt_id' x).fun_mul (hasDerivAt_mills x)).const_add 1 using 1
  unfold m₂ m₁
  ring

private theorem deriv_m₂ (x : ℝ) : HasDerivAt m₂ (m₃ x) x := by
  convert! (hasDerivAt_mills x).fun_add ((hasDerivAt_id' x).fun_mul (deriv_m₁ x)) using 1
  unfold m₃ m₁
  ring

private theorem deriv_shift {f : ℝ → ℝ} {z h d : ℝ} (hf : HasDerivAt f d (z + h)) :
    HasDerivAt (fun x => f (z + x)) d h := by
  simpa only [mul_one, Function.comp_def] using hf.comp h ((hasDerivAt_id' h).const_add z)

private def residual (z h : ℝ) :=
  mills (z + h) - mills z - h / 2 * (z * mills (z + h) + (z + h) * mills z) - h - h ^ 3 / 4

private def first (z h : ℝ) :=
  (1 - z * h / 2) * m₁ (z + h) - z / 2 * mills (z + h) -
    (z / 2 + h) * mills z - 1 - 3 * h ^ 2 / 4

private def second (z h : ℝ) :=
  (1 - z * h / 2) * m₂ (z + h) - z * m₁ (z + h) - mills z - 3 * h / 2

private def third (z h : ℝ) :=
  (1 - z * h / 2) * m₃ (z + h) - (3 * z / 2) * m₂ (z + h) - 3 / 2

private theorem deriv_residual (z h : ℝ) :
    HasDerivAt (residual z) (first z h) h := by
  have hx := hasDerivAt_id' h
  have hm := deriv_shift (hasDerivAt_mills (z + h))
  have hs := (hm.const_mul z).fun_add ((hx.const_add z).mul_const (mills z))
  have ht := ((hm.sub_const (mills z)).fun_sub ((hx.div_const 2).fun_mul hs)).fun_sub hx
  convert! ht.fun_sub ((hx.fun_pow 3).div_const 4) using 1
  unfold first m₁
  ring

private theorem deriv_first (z h : ℝ) :
    HasDerivAt (first z) (second z h) h := by
  have hx := hasDerivAt_id' h
  have hl := (((hx.const_mul z).div_const 2).const_sub 1).fun_mul (deriv_shift (deriv_m₁ (z + h)))
  have hm := hl.fun_sub ((deriv_shift (hasDerivAt_mills (z + h))).const_mul (z / 2))
  have ht := (hm.fun_sub ((hx.const_add (z / 2)).mul_const (mills z))).sub_const 1
  convert! ht.fun_sub (((hx.fun_pow 2).const_mul 3).div_const 4) using 1
  unfold second m₁
  ring

private theorem deriv_second (z h : ℝ) :
    HasDerivAt (second z) (third z h) h := by
  have hx := hasDerivAt_id' h
  have hl := (((hx.const_mul z).div_const 2).const_sub 1).fun_mul (deriv_shift (deriv_m₂ (z + h)))
  have ht := (hl.fun_sub ((deriv_shift (deriv_m₁ (z + h))).const_mul z)).sub_const (mills z)
  convert! ht.fun_sub ((hx.const_mul 3).div_const 2) using 1
  unfold third
  ring

private theorem third_bounded :
    ∃ C : ℝ, 0 < C ∧ ∀ z h : ℝ, 0 ≤ z → z ≤ 4 → 0 ≤ h → h ≤ 4 → |third z h| ≤ C := by
  have hc : Continuous (fun x : ℝ × ℝ => third x.1 x.2) := by
    have hm := continuous_mills
    unfold third m₃ m₂ m₁
    fun_prop
  have hs := isCompact_Icc (a := (0 : ℝ)) (b := 4)
  obtain ⟨C, hC⟩ := (hs.prod hs).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 1, lt_max_of_lt_right zero_lt_one, fun z h hz hz' hh hh' =>
    le_max_of_le_left ?_⟩
  simpa only [Real.norm_eq_abs] using hC (z, h) ⟨⟨hz, hz'⟩, ⟨hh, hh'⟩⟩

/-- Uniform cubic error for the normal curve in the spatial recurrence. -/
theorem mills_step :
    ∃ C : ℝ, 0 < C ∧ ∀ z h : ℝ, 0 ≤ z → 0 < h → z + h ≤ 4 →
      |mills (z + h) - mills z - h / 2 * (z * mills (z + h) + (z + h) * mills z)
        - h - h ^ 3 / 4| ≤ C * h ^ 3 := by
  obtain ⟨C, hC, hT⟩ := third_bounded
  refine ⟨C, hC, fun z h hz hh hh' => ?_⟩
  have h₀ : residual z 0 = 0 := by simp [residual]
  have h₁ : first z 0 = 0 := by simp [first, m₁]; ring
  have h₂ : second z 0 = 0 := by simp [second, m₂]
  apply bound_from_deriv 2 (deriv_residual z) h₀ hC hh
  intro u hu hu'
  apply bound_from_deriv 1 (deriv_first z) h₁ hC hu
  intro v hv hv'
  apply bound_from_deriv 0 (deriv_second z) h₂ hC hv
  intro w hw hw'
  rw [pow_zero, mul_one]
  exact hT z w hz (by linarith) hw.le (by linarith)

end RedCard
