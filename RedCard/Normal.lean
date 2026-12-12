import RedCard.Base

/-!
# The normal curve and its contact with the stopping payoff

Multiplying the gap by the Gaussian density cancels its term involving
`mills` upon differentiation. The mean value theorem then gives both the
global lower bound and a quadratic upper bound on the same gap.
-/

namespace RedCard

/-- Ratio of the standard normal distribution function to its density. -/
noncomputable def mills (z : ℝ) : ℝ :=
  Real.exp (z ^ 2 / 2) *
    (Real.sqrt (Real.pi / 2) + ∫ y in (0 : ℝ)..z, Real.exp (-(y ^ 2) / 2))

@[simp] theorem mills_zero : mills 0 = Real.sqrt (Real.pi / 2) := by
  simp [mills]

theorem hasDerivAt_mills (z : ℝ) : HasDerivAt mills (1 + z * mills z) z := by
  have hc : Continuous (fun y : ℝ => Real.exp (-(y ^ 2) / 2)) := by fun_prop
  have hi := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 z)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he : HasDerivAt (fun x : ℝ => Real.exp (x ^ 2 / 2)) (Real.exp (z ^ 2 / 2) * z) z := by
    convert! (((hasDerivAt_id' z).pow 2).div_const 2).exp using 1
    simp only [Pi.pow_apply]
    ring
  have hone : Real.exp (z ^ 2 / 2) * Real.exp (-(z ^ 2) / 2) = 1 := by
    rw [← Real.exp_add, show z ^ 2 / 2 + -(z ^ 2) / 2 = 0 by ring, Real.exp_zero]
  convert! he.mul (hi.const_add (Real.sqrt (Real.pi / 2))) using 1
  unfold mills
  rw [hone]
  ring

theorem continuous_mills : Continuous mills :=
  continuous_iff_continuousAt.mpr fun z => (hasDerivAt_mills z).continuousAt

/-- The parameter at which the rescaled normal curve touches the payoff. -/
def IsContact (a : ℝ) : Prop :=
  0 < a ∧ a < 1 ∧ (1 - a ^ 2) * mills a = a

theorem IsContact.tangent {a : ℝ} (ha : IsContact a) :
    HasDerivAt (fun z => (1 - a ^ 2) * mills z) 1 a := by
  convert! (hasDerivAt_mills a).const_mul (1 - a ^ 2) using 1
  linear_combination -a * ha.2.2

private noncomputable def weightedGap (a z : ℝ) : ℝ :=
  ((1 - a ^ 2) * mills z - z) * Real.exp (-(z ^ 2) / 2)

private theorem hasDerivAt_weightedGap (a z : ℝ) :
    HasDerivAt (weightedGap a) ((z ^ 2 - a ^ 2) * Real.exp (-(z ^ 2) / 2)) z := by
  have he : HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2) / 2))
      (Real.exp (-(z ^ 2) / 2) * -z) z := by
    convert! ((((hasDerivAt_id' z).pow 2).neg).div_const 2).exp using 1
    simp only [Pi.pow_apply, Pi.neg_apply]
    ring
  have hg := ((hasDerivAt_mills z).const_mul (1 - a ^ 2)).sub (hasDerivAt_id' z)
  convert! hg.mul he using 1
  simp only [Pi.sub_apply]
  ring

private theorem IsContact.gap_formula {a : ℝ} (ha : IsContact a) (z : ℝ) :
    ∃ t : ℝ, ((a ≤ t ∧ t ≤ z) ∨ (z ≤ t ∧ t ≤ a)) ∧
      (1 - a ^ 2) * mills z - z =
        (t - a) * (z - a) * (t + a) * Real.exp ((z ^ 2 - t ^ 2) / 2) := by
  let d (t : ℝ) := (t ^ 2 - a ^ 2) * Real.exp (-(t ^ 2) / 2)
  have hc : Continuous (weightedGap a) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_weightedGap a t).continuousAt
  have ha0 : weightedGap a a = 0 := by simp [weightedGap, ha.2.2]
  have hm : ∃ t : ℝ, ((a ≤ t ∧ t ≤ z) ∨ (z ≤ t ∧ t ≤ a)) ∧
      weightedGap a z = d t * (z - a) := by
    rcases lt_trichotomy a z with h | h | h
    · obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (weightedGap a) d h hc.continuousOn
        (fun t _ => hasDerivAt_weightedGap a t)
      rw [ha0, sub_zero, eq_div_iff (sub_ne_zero.mpr h.ne')] at he
      exact ⟨t, .inl ⟨ht.1.le, ht.2.le⟩, he.symm⟩
    · subst z
      exact ⟨a, .inl ⟨le_rfl, le_rfl⟩, by simp [ha0]⟩
    · obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (weightedGap a) d h hc.continuousOn
        (fun t _ => hasDerivAt_weightedGap a t)
      rw [ha0, eq_div_iff (sub_ne_zero.mpr h.ne')] at he
      exact ⟨t, .inr ⟨ht.1.le, ht.2.le⟩, by linear_combination he⟩
  obtain ⟨t, ht, he⟩ := hm
  refine ⟨t, ht, ?_⟩
  apply mul_right_cancel₀ (Real.exp_pos (-(z ^ 2) / 2)).ne'
  change weightedGap a z = _
  rw [he, mul_assoc _ (Real.exp _) (Real.exp _),
    ← Real.exp_add, show (z ^ 2 - t ^ 2) / 2 + -(z ^ 2) / 2 = -(t ^ 2) / 2 by ring]
  unfold d
  ring

private theorem IsContact.gap_bounds {a : ℝ} (ha : IsContact a) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ (1 - a ^ 2) * mills z - z ∧
    (1 - a ^ 2) * mills z - z ≤
      (z - a) ^ 2 * (max a z + a) * Real.exp (z ^ 2 / 2) := by
  obtain ⟨t, ht, he⟩ := ha.gap_formula z
  have ha0 := ha.1
  have ht0 : 0 ≤ t := ht.elim (fun h => ha0.le.trans h.1) (fun h => hz.trans h.1)
  have ht1 : t ≤ max a z := ht.elim (fun h => le_max_of_le_right h.2)
    (fun h => le_max_of_le_left h.2)
  have hprod : 0 ≤ (t - a) * (z - a) ∧ (t - a) * (z - a) ≤ (z - a) ^ 2 := by
    rcases ht with ⟨h, h'⟩ | ⟨h, h'⟩
    · have hza := sub_nonneg.mpr (h.trans h')
      rw [sq]
      exact ⟨mul_nonneg (sub_nonneg.mpr h) hza,
        mul_le_mul_of_nonneg_right (sub_le_sub_right h' a) hza⟩
    · have hza := sub_nonpos.mpr (h.trans h')
      rw [sq]
      exact ⟨mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h') hza,
        mul_le_mul_of_nonpos_right (sub_le_sub_right h a) hza⟩
  rw [he]
  have h0 := hprod.1
  refine ⟨by positivity, ?_⟩
  have h2 := hprod.2
  have h3 : (z ^ 2 - t ^ 2) / 2 ≤ z ^ 2 / 2 := by linarith [sq_nonneg t]
  gcongr

/-- The rescaled curve majorizes the immediate reward on the positive half-line. -/
theorem IsContact.majorizes {a : ℝ} (ha : IsContact a) {z : ℝ} (hz : 0 ≤ z) :
    z ≤ (1 - a ^ 2) * mills z :=
  sub_nonneg.mp (ha.gap_bounds hz).1

/-- The gap is at most quadratic throughout the interval containing the boundary. -/
theorem IsContact.quadratic {a : ℝ} (ha : IsContact a) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 3) :
    (1 - a ^ 2) * mills z - z ≤ (4 * Real.exp (9 / 2)) * (z - a) ^ 2 := by
  have ha0 := ha.1
  have ha1 := ha.2.1
  have h1 : max a z + a ≤ 4 := by
    have : max a z ≤ 3 := max_le (by linarith) hz'
    linarith
  have h2 : z ^ 2 ≤ 9 := by nlinarith
  refine (ha.gap_bounds hz).2.trans ?_
  rw [mul_comm (4 * _), ← mul_assoc]
  gcongr

private theorem IsContact.le {a b : ℝ} (ha : IsContact a) (hb : IsContact b) : a ≤ b := by
  have hb0 := hb.1
  have hb1 := hb.2.1
  have hc : 0 < 1 - b ^ 2 := by nlinarith
  have hm : 0 < mills b := by
    apply pos_of_mul_pos_right _ hc.le
    rwa [hb.2.2]
  have h := ha.majorizes hb0.le
  have h' : (1 - b ^ 2) * mills b ≤ (1 - a ^ 2) * mills b := hb.2.2.le.trans h
  have h'' := (mul_le_mul_iff_left₀ hm).mp h'
  exact (sq_le_sq₀ ha.1.le hb0.le).mp (by linarith)

/-- There is exactly one contact parameter between zero and one. -/
theorem existsUnique_contact : ∃! a : ℝ, IsContact a := by
  let f (z : ℝ) := (1 - z ^ 2) * mills z - z
  have hc : Continuous f :=
    ((continuous_const.sub (continuous_id.pow 2)).mul continuous_mills).sub continuous_id
  have h0 : 0 < f 0 := by
    simp only [f, mills_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, one_mul]
    exact Real.sqrt_pos.mpr (half_pos Real.pi_pos)
  have h1 : f 1 < 0 := by norm_num [f]
  obtain ⟨a, ha, he⟩ := intermediate_value_Ioo' (zero_le_one : (0 : ℝ) ≤ 1) hc.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (f 1) (f 0) from ⟨h1, h0⟩)
  have h : IsContact a := ⟨ha.1, ha.2, sub_eq_zero.mp he⟩
  exact ⟨a, h, fun _ h' => le_antisymm (h'.le h) (h.le h')⟩

end RedCard
