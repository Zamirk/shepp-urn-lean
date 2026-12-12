import RedCard.MomentDiagonal
import RedCard.MomentGap
import RedCard.Standard

/-! Balanced urns. A pointwise estimate at the optimal stop, integrated
by finite recursion, gives a common rate for each fixed order. -/
noncomputable section
namespace RedCard
open Filter Real Topology

theorem stopped_scale (f : ℕ → ℕ → ℝ) (c : ℝ) (r b : ℕ) :
    stopped (fun i j => c * f i j) r b = c * stopped f r b := by
  induction r generalizing b with
  | zero => simp [stopped]
  | succ r ih =>
    induction b with
    | zero => simp [stopped]
    | succ b jh =>
      simp only [stopped]
      split
      · rw [ih, jh]
        unfold drawAverage
        ring
      · rfl

theorem averaged_gap {a : ℝ} (ha : IsContact a) (j : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ m : ℕ, 1 ≤ m →
      |contactCoef a j * stopped (fun r b => ((b:ℝ)-r)^(j+1)) m m -
       (a^2)^j*(1-a^2)*conserved (j+1) m m| ≤ B * √(√m) * (√m)^j := by
  obtain ⟨K,C,hK,hC,gap⟩ := moment_gap ha j
  obtain ⟨e,he,_,D₀,hD,tube⟩ := tube_estimate ha
  have hk : 0 < K := by linarith
  refine ⟨C*(K+D₀),by positivity,?_⟩
  intro m hm
  have h := stopped_compare m ((a^2)^j*(1-a^2)) (C * √(√m) * (√m)^j)
    K (1-a^2) (fun r b => contactCoef a j * ((b:ℝ)-r)^(j+1))
    (conserved (j+1)) H (fun r b => (b:ℝ)-r)
    (fun r b => gap m r b hm) m m le_rfl (by rw [sub_self]; positivity)
  rw [stopped_scale (fun r b => ((b:ℝ)-r)^(j+1)), stopped_conserved,
    stopped_H, stopped_mean] at h
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hD' : |D (1-a^2) m m| ≤ D₀ :=
    (tube m hm m m (by omega) (by rw [sub_self,abs_zero]; positivity)).trans
      (mul_le_of_le_one_right hD.le (Real.rpow_le_one_of_one_le_of_nonpos hm' (by linarith)))
  have ht : K+(1-a^2)*H m m-V m m ≤ K+D₀ := by
    unfold D at hD'
    linarith [(abs_le.mp hD').1]
  exact h.trans ((mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (by ring))

private theorem moment_divide (m j : ℕ) (hm : 1 ≤ m) {U W B : ℝ} (hB : 0 < B)
    (h : |U-W| ≤ B * √(√m) * (√m)^j) :
    |U / √((m:ℝ)+m)^(j+1) - W / √((m:ℝ)+m)^(j+1)| ≤ B / √(√m) := by
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hs : √m ≤ √((m:ℝ)+m) := Real.sqrt_le_sqrt (by linarith)
  rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < √((m:ℝ)+m)^(j+1)),
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ B * √(√m) * (√m)^j * √(√m) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = B * (√m)^(j+1) := by
      rw [pow_succ]
      linear_combination B * (√m)^j * Real.sq_sqrt (Real.sqrt_nonneg (m:ℝ))
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs _) hB.le

/-- All fixed-order raw moments converge after scaling by the square root
of the initial card count. Order zero is the constant one. -/
theorem balanced_raw {a : ℝ} (ha : IsContact a) (i : ℕ) :
    Tendsto (rawMoment i) atTop (𝓝 (limitingRaw a i)) := by
  cases i with
  | zero =>
    have he (m : ℕ) : rawMoment 0 m = 1 := by
      rw [rawMoment_eq_stopped]
      simp only [pow_zero, div_one]
      simpa only [conserved] using stopped_conserved 0 m m
    simpa only [show rawMoment 0 = fun _ => 1 from funext he,limitingRaw] using
      (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ)))
  | succ j =>
    let q := (a^2)^j*(1-a^2)
    obtain ⟨B,hB,h⟩ := averaged_gap ha j
    have ht : Tendsto (fun m : ℕ => B / √(√m)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
    have he : Tendsto (fun m => contactCoef a j * rawMoment (j+1) m -
        q*(conserved (j+1) m m / √((m:ℝ)+m)^(j+1))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      · exact Eventually.of_forall fun _ => norm_nonneg _
      filter_upwards [eventually_ge_atTop 1] with m hm
      rw [Real.norm_eq_abs,rawMoment_eq_stopped,← mul_div_assoc,← mul_div_assoc]
      exact moment_divide m j hm hB (h m hm)
    have hc := contactCoef_pos ha j
    have hv := (he.add ((conserved_diag j).const_mul q)).div_const (contactCoef a j)
    rw [zero_add] at hv
    rw [limitingRaw]
    apply hv.congr
    intro m
    rw [sub_add_cancel, mul_div_cancel_left₀ _ hc.ne']

/-- Voepel Problem 3.1, balanced decks. Ordinary standardized moments
at all fixed orders under the actual stop-on-ties payoff recursion. -/
theorem voepel_balanced :
    ∃ a : ℝ, IsContact a ∧ (∀ b : ℝ, IsContact b → b = a) ∧
      ∀ j : ℕ, Tendsto (stdMoment j) atTop (𝓝 (standardize (limitingRaw a) j)) := by
  obtain ⟨a,ha,hu⟩ := existsUnique_contact
  exact ⟨a,ha,hu,std_limit _ (balanced_raw ha) (limitingRaw_variance ha)⟩

end RedCard
