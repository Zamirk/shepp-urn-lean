import RedCard.Digits
import RedCard.Offset

/-! The limiting gain and its first correction, as actual limits. -/
noncomputable section
namespace RedCard
open Filter Real Topology

/-- The expected incremental gain, in dollars, for an extra red card. -/
def gain (n : ℕ) := game (n+1) n - game n n

theorem gain_correction {a : ℝ} (ha : IsContact a) :
    Tendsto (fun n : ℕ => √n * (gain n - a^2))
      atTop (𝓝 ((1-a^2)*√π/2)) := by
  obtain ⟨e,he,_,h⟩ := expansion_exists ha
  obtain ⟨K,hK,N,hN⟩ := h 1 0
  have hw : Tendsto (fun n : ℕ => K*(n:ℝ)^(-e)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop he |>.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul K
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hw
  · exact Eventually.of_forall fun _ => norm_nonneg _
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hs : 0 < √n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hk := (hN n (by omega)).2
  rw [Nat.add_zero] at hk
  push_cast at hk
  rw [le_div_iff₀ hs, ← abs_of_pos hs, ← abs_mul] at hk
  rw [abs_of_pos hs, Nat.add_zero] at hk
  rw [Real.norm_eq_abs]
  apply le_trans _ hk
  apply le_of_eq
  congr 1
  unfold gain
  field_simp
  ring_nf

theorem gain_limit {a : ℝ} (ha : IsContact a) :
    Tendsto gain atTop (𝓝 (a^2)) := by
  have ht := (gain_correction ha).div_atTop
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have h := ht.add_const (a^2)
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < √n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  change √n * (gain n - a^2) / √n + a^2 = gain n
  field_simp
  ring

/-- No hypothesis on the parameter is needed here. -/
theorem extra_red_card :
    ∃ a : ℝ, IsContact a ∧ (∀ b : ℝ, IsContact b → b = a) ∧
      (0.70547 < a^2 ∧ a^2 < 0.70548) ∧
      Tendsto gain atTop (𝓝 (a^2)) ∧
      Tendsto (fun n : ℕ => √n * (gain n - a^2)) atTop (𝓝 ((1-a^2)*√π/2)) := by
  obtain ⟨a,ha,hu⟩ := existsUnique_contact
  exact ⟨a,ha,hu,cents ha,gain_limit ha,gain_correction ha⟩

end RedCard
