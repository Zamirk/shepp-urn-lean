import RedCard.CutSupport
import RedCard.CutLimit

/-!
# Removing the forced horizon on a biased deck

Whenever reds outnumber blacks the player must continue. In that region
the two expected values obey the same averaging rule. The even conserved
function propagates the comparison from the first nonnegative surplus.
-/

namespace RedCard
open Filter Topology

private theorem average_cut_gap (k r b : ℕ) {u v w u' v' w' : ℝ}
    (hu : (k : ℝ) * |u - v| ≤ 2 * w) (hv : (k : ℝ) * |u' - v'| ≤ 2 * w') :
    (k : ℝ) * |drawAverage r b u u' - drawAverage r b v v'| ≤
      2 * drawAverage r b w w' := by
  have ht : 0 < (r : ℝ) + b + 2 := by positivity
  have hr : 0 < (r : ℝ) + 1 := by positivity
  have hb : 0 < (b : ℝ) + 1 := by positivity
  have he : drawAverage r b u u' - drawAverage r b v v' =
      drawAverage r b (u - v) (u' - v') := by unfold drawAverage; ring
  rw [he]
  unfold drawAverage
  rw [abs_div, abs_of_pos ht, ← mul_div_assoc, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ ht.le
  apply (mul_le_mul_of_nonneg_left (abs_add_le ..) (Nat.cast_nonneg k)).trans
  rw [abs_mul, abs_mul, abs_of_pos hr, abs_of_pos hb]
  linear_combination ((r : ℝ) + 1) * hu + ((b : ℝ) + 1) * hv

private theorem atOrder_continue (j r b : ℕ) (h : b < r) :
    atOrder j (r + 1) (b + 1) =
      drawAverage r b (atOrder j r (b + 1)) (atOrder j (r + 1) b) := by
  have hc : (b : ℝ) - r < V (r + 1) (b + 1) :=
    (sub_neg.mpr (Nat.cast_lt.mpr h)).trans_le (V_nonneg _ _)
  unfold atOrder
  rw [stopped, if_pos hc]

private theorem atOrder_red (j r : ℕ) : atOrder j r 0 = ((0 : ℝ) ^ j) := by
  cases r <;> simp [atOrder, stopped]

/-- Comparison with forced draws down to k cards. The right side is
uniformly bounded in deck size along every fixed red-majority ray. -/
theorem order_cut_gap (j k r b : ℕ) (hk : k ≤ r + b) :
    (k : ℝ) * |atOrder j r b - cut (atOrder j) k r b| ≤
      2 * conserved (2 * (j + 1)) r b := by
  induction r generalizing b with
  | zero => exact early_gap j k 0 b hk (Nat.zero_le _)
  | succ r ih =>
    induction b with
    | zero =>
      rw [cut_red _ _ _ (by omega), atOrder_red, atOrder_red, sub_self, abs_zero, mul_zero]
      exact mul_nonneg (by norm_num) (conserved_nonneg _ _ _)
    | succ b jh =>
      rcases le_or_gt r b with hrb | hbr
      · exact early_gap j k _ _ hk (Nat.succ_le_succ hrb)
      rcases hk.eq_or_lt with he | hl
      · rw [cut_eq _ _ _ _ he.symm, sub_self, abs_zero, mul_zero]
        exact mul_nonneg (by norm_num) (conserved_nonneg _ _ _)
      rw [atOrder_continue j r b hbr, cut_step _ _ _ _ hl, conserved_harmonic]
      exact average_cut_gap k r b (ih _ (by omega)) (jh (by omega))

/-- The finite-deck order-j moment and the binomial mixtures converge to
the same limit. The second limit comes with a truncation estimate. -/
theorem biased_raw_bound (j R B : ℕ) (hB : 0 < B) (hR : B < R) :
    ∃ L C : ℝ, 0 < C ∧
      Tendsto (fun m : ℕ => atOrder j (R * m) (B * m)) atTop (𝓝 L) ∧
      Tendsto (fun k : ℕ => independentCut (atOrder j) k R B) atTop (𝓝 L) ∧
      ∀ k : ℕ, 1 ≤ k → |L - independentCut (atOrder j) k R B| ≤ C / k := by
  obtain ⟨C, hC, h⟩ := conserved_bias (2 * (j + 1)) R B hB hR
  have hcut (k : ℕ) (hk : 1 ≤ k) :
      ∀ᶠ m : ℕ in atTop, |atOrder j (R * m) (B * m) -
        cut (atOrder j) k (R * m) (B * m)| ≤ (2 * C) / k := by
    filter_upwards [eventually_ge_atTop k] with m hm
    have hkm : k ≤ R * m + B * m :=
      hm.trans ((Nat.le_mul_of_pos_left m (hB.trans hR)).trans (Nat.le_add_right _ _))
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact (order_cut_gap j k _ _ hkm).trans
      (mul_le_mul_of_nonneg_left (h m (hk.trans hm)) (by norm_num))
  obtain ⟨L, hL⟩ := limit_from_cuts
    (fun m => atOrder j (R * m) (B * m)) (fun k => independentCut (atOrder j) k R B)
    (fun k m => cut (atOrder j) k (R * m) (B * m)) (2 * C) hcut
    (fun k => cut_tendsto (atOrder j) k R B hB hR)
  exact ⟨L, 2 * C, by positivity, hL⟩

theorem biased_raw (j R B : ℕ) (hB : 0 < B) (hR : B < R) :
    ∃ L : ℝ, Tendsto (fun m : ℕ => atOrder j (R * m) (B * m)) atTop (𝓝 L) ∧
      Tendsto (fun k : ℕ => independentCut (atOrder j) k R B) atTop (𝓝 L) := by
  obtain ⟨L, _, _, h₁, h₂, _⟩ := biased_raw_bound j R B hB hR
  exact ⟨L, h₁, h₂⟩

end RedCard
