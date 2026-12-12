import RedCard.MomentBase
import RedCard.Digits

/-! Initial values of the conserved functions on the diagonal. -/
noncomputable section
namespace RedCard
open Filter Real Topology

/-- F_(j+1)(0). The Gaussian integrals alternate between two products. -/
def initialCoef : ℕ → ℝ
  | 0 => √(π/2)
  | 1 => 1
  | j+2 => ((j:ℝ)+1)*initialCoef j

/-- Proposed moments of winnings divided by the square root of the deck size.
Both coefficient sequences are defined by finite recurrences. -/
def limitingRaw (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => (a^2)^j * (1-a^2) * initialCoef j / contactCoef a j

theorem limitingRaw_variance {a : ℝ} (ha : IsContact a) :
    0 < limitingRaw a 2 - (limitingRaw a 1)^2 := by
  have hh := cents ha
  have hh1 : 0 < 1-a^2 := by linarith
  have hh2 : 0 < a^2 - (1-a^2)*(π/2) := by
    linarith [mul_lt_mul_of_pos_left Real.pi_lt_four hh1]
  simp only [limitingRaw, initialCoef, pow_zero, pow_one, one_mul, mul_one, contactCoef,
    div_one, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ π/2)]
  linarith only [mul_pos hh1 hh2]

theorem deckSize_atTop :
    Tendsto (fun m : ℕ => (m:ℝ)+m) atTop atTop := by
  exact tendsto_atTop_mono (fun m => le_add_of_nonneg_right (Nat.cast_nonneg m))
    (tendsto_natCast_atTop_atTop (R := ℝ))

private theorem diag_H :
    Tendsto (fun m : ℕ => H m m / √((m:ℝ)+m)) atTop (𝓝 (√(π/2))) := by
  obtain ⟨C,hC,hd⟩ := grid_bound
  have ht : Tendsto (fun m : ℕ => C / ((m:ℝ)+m)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop deckSize_atTop
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun _ => norm_nonneg _
  filter_upwards [eventually_gt_atTop 0] with m hm
  have h := (hd m m (by omega) le_rfl (by rw [sub_self]; positivity)).1
  rw [sub_self, zero_div, mills_zero] at h
  have hp : 0 < √((m:ℝ)+m) := by positivity
  rw [Real.norm_eq_abs, show H m m / √((m:ℝ)+m) - √(π/2) =
      (H m m - √((m:ℝ)+m)*√(π/2)) / √((m:ℝ)+m) by field_simp,
    abs_div, abs_of_pos hp]
  apply (div_le_div_of_nonneg_right h hp.le).trans
  rw [div_div, ← sq, Real.sq_sqrt (by positivity)]

private theorem diag_ratio (k : ℝ) :
    Tendsto (fun m : ℕ => ((m:ℝ)+m+k) / ((m:ℝ)+m)) atTop (𝓝 1) := by
  have ht : Tendsto (fun m : ℕ => k / ((m:ℝ)+m)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop deckSize_atTop
  have h := ht.const_add 1
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [add_div, div_self (by positivity)]

theorem conserved_diag (j : ℕ) :
    Tendsto (fun m : ℕ => conserved (j+1) m m / (√((m:ℝ)+m))^(j+1))
      atTop (𝓝 (initialCoef j)) := by
  induction j using Nat.twoStepInduction with
  | zero => simpa [conserved, initialCoef] using diag_H
  | one =>
    rw [initialCoef]
    apply (diag_ratio 1).congr
    intro m
    simp [conserved, Real.sq_sqrt (by positivity : 0 ≤ (m:ℝ)+m)]
  | more j h₀ _ =>
    have h := ((diag_ratio ((j:ℝ)+2)).mul h₀).const_mul ((j:ℝ)+1)
    rw [one_mul] at h
    rw [initialCoef]
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    simp only [conserved.eq_4, sub_self, zero_mul, zero_add]
    rw [show j+2+1=j+1+2 by omega, pow_add _ (j+1) 2, Real.sq_sqrt (by positivity : 0 ≤ (m:ℝ)+m)]
    ring

end RedCard
