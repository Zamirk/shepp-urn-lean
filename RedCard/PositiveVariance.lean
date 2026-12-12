import RedCard.Standard

/-!
# Nondegeneracy and standardization for a strict red majority

The payout is the initial red surplus plus the final black surplus. Centering
cancels the deterministic shift. Two linear lower bounds on the expected
squared error give a strictly positive variance bound for each fixed ratio
with more red cards than black cards.
-/
noncomputable section
namespace RedCard
open Filter Real Topology

/-- Raw moment of the black surplus at the optimal stop. -/
def surplusMoment (j r b : ℕ) : ℝ :=
  stopped (fun u v => ((v:ℝ)-u)^j) r b

/-- The standardized moment of the actual payout for any initial deck.
A red draw pays one, a black draw costs one, and ties stop play. -/
def stdPayoff (j r b : ℕ) : ℝ :=
  let μ := payoffExpectation r b (fun v => v)
  let variance := payoffExpectation r b (fun u => (u - μ)^2)
  payoffExpectation r b (fun u => ((u - μ) / √variance)^j)

/-- The two formulations coincide for a balanced deck. -/
theorem stdPayoff_diag (j m : ℕ) : stdPayoff j m m = stdMoment j m := rfl

theorem surplusMoment_mean (r b : ℕ) : surplusMoment 1 r b = V r b := by
  simp only [surplusMoment, pow_one, stopped_mean]

/-- Subtracting the initial red surplus from the total payout leaves exactly
the black surplus at the stopping time. -/
theorem payoff_shift_moment (j r b : ℕ) :
    payoffExpectation r b (fun u => (u - ((r:ℝ)-b))^j) = surplusMoment j r b := by
  rw [payoff_eq_stopped]
  simp only [surplusMoment, add_sub_cancel_left]

theorem payoff_variance_surplus (r b : ℕ) :
    payoffExpectation r b (fun u => (u - payoffExpectation r b (fun v => v))^2) =
      surplusMoment 2 r b - (surplusMoment 1 r b)^2 := by
  rw [payoff_mean, payoff_eq_stopped, surplusMoment_mean]
  simp only [game, add_sub_add_left_eq_sub, stopped_centered, surplusMoment]
  ring

/-- A deterministic shift has no effect after centering. -/
theorem stdPayoff_eq (j r b : ℕ) :
    stdPayoff j r b = standardize (fun i => surplusMoment i r b) j := by
  let μ := payoffExpectation r b (fun v => v)
  let σ := √(payoffExpectation r b (fun u => (u - μ)^2))
  have hσ : σ = √(surplusMoment 2 r b - (surplusMoment 1 r b)^2) := by
    unfold σ μ
    rw [payoff_variance_surplus]
  have hid (u : ℝ) : ((u - μ) / σ)^j =
      (u - ((r:ℝ)-b) - surplusMoment 1 r b)^j / σ^j := by
    unfold μ
    rw [div_pow, payoff_mean, surplusMoment_mean, game, sub_add_eq_sub_sub]
  change payoffExpectation r b (fun u => ((u - μ) / σ)^j) = _
  simp_rw [hid]
  rw [payoffExpectation_div r b (fun u => (u - ((r:ℝ)-b) - surplusMoment 1 r b)^j),
      payoffExpectation_centered r b (fun u => u - ((r:ℝ)-b)), hσ]
  simp only [payoff_shift_moment, standardize]

/-- At a stop with both colours present there is at least one more black
card than red. At equality the red child alone guarantees a positive value. -/
private theorem black_excess {r b : ℕ}
    (h : ¬ (b:ℝ)-r < V (r+1) (b+1)) : r < b := by
  have hle := le_of_not_gt h
  have hbr : (r:ℝ) ≤ b := by linarith [V_nonneg (r+1) (b+1)]
  have hc := V_payoff r (b+1)
  push_cast at hc
  have hp : 0 < V r (b+1) := by linarith
  have hp' : 0 < V (r+1) (b+1) := by
    rw [V]
    exact lt_max_of_lt_right (div_pos (add_pos_of_pos_of_nonneg (by positivity)
      (mul_nonneg (by positivity) (V_nonneg _ _))) (by positivity))
  exact_mod_cast (show (r:ℝ) < b by linarith)

/-- A bound of the form (A r + B b) / (r+b) is preserved by a draw.
Clearing denominators makes the statement valid at the empty deck too. -/
private theorem affine_lower (g : ℕ → ℕ → ℝ) (A B : ℝ)
    (hred : A ≤ g 0 0)
    (hstop : ∀ r b : ℕ, r < b → A*r + B*b ≤ ((r:ℝ)+b) * g r b) (r b : ℕ) :
    A*r + B*b ≤ ((r:ℝ)+b) * stopped g r b := by
  induction r generalizing b with
  | zero =>
    rw [stopped]
    cases b with
    | zero => simp
    | succ b => exact hstop 0 _ (by omega)
  | succ r ih =>
    induction b with
    | zero =>
      rw [stopped]
      simp only [Nat.cast_zero, mul_zero, add_zero]
      rw [mul_comm A]
      exact mul_le_mul_of_nonneg_left hred (by positivity)
    | succ b jh =>
      rw [stopped]
      split
      next h =>
        have hr := ih (b+1)
        unfold drawAverage
        push_cast at hr jh ⊢
        rw [show (r:ℝ)+1+(b+1) = r+b+2 by ring, mul_div_cancel₀ _ (by positivity)]
        apply le_of_mul_le_mul_left _ (show 0 < (r:ℝ)+b+1 by positivity)
        linear_combination ((r:ℝ)+1)*hr + ((b:ℝ)+1)*jh
      next h => exact hstop _ _ (Nat.succ_lt_succ (black_excess h))

/-- If the centre is low, a positive surplus costs at least a quarter.
If the centre is high, a zero surplus costs at least a quarter. -/
private theorem squared_error_lower (μ : ℝ) (r b : ℕ) :
    min ((r:ℝ)-b) b ≤ 4*((r:ℝ)+b) * stopped (fun i j => ((j:ℝ)-i-μ)^2) r b := by
  let g (i j : ℕ) := ((j:ℝ)-i-μ)^2
  rcases le_total μ (1/2) with hμ | hμ
  · have hs : ∀ i j : ℕ, i < j → (0:ℝ)*i + (1/4:ℝ)*j ≤ ((i:ℝ)+j)*g i j := by
      intro i j hij
      have hh : (i:ℝ) + 1 ≤ j := by exact_mod_cast (show i + 1 ≤ j by omega)
      have hd : 1/2 ≤ (j:ℝ) - i - μ := by linarith
      have hg : 1/4 ≤ g i j := by unfold g; nlinarith
      linarith only [Nat.cast_nonneg (α := ℝ) i,
        mul_le_mul_of_nonneg_left hg (show 0 ≤ (i:ℝ)+j by positivity)]
    apply (min_le_right ((r:ℝ)-b) b).trans
    have hl := affine_lower g 0 (1/4) (by unfold g; positivity) hs r b
    change (b:ℝ) ≤ 4*((r:ℝ)+b) * stopped g r b
    linarith
  · have hs : ∀ i j : ℕ, i < j → (1/4:ℝ)*i + (-1/4:ℝ)*j ≤ ((i:ℝ)+j)*g i j := by
      intro i j hij
      have hh : (i:ℝ) < j := by exact_mod_cast hij
      exact le_trans (by linarith : (1/4:ℝ)*i + (-1/4:ℝ)*j ≤ 0)
        (by unfold g; positivity)
    have hr : 1/4 ≤ g 0 0 := by
      simp only [g, Nat.cast_zero]
      nlinarith
    apply (min_le_left ((r:ℝ)-b) b).trans
    have hl := affine_lower g (1/4) (-1/4) hr hs r b
    change (r:ℝ)-b ≤ 4*((r:ℝ)+b) * stopped g r b
    linarith

/-- A finite-deck lower bound depending only on the ratio of the two counts. -/
theorem surplus_variance_lower (r b : ℕ) :
    min ((r:ℝ)-b) b ≤ 4*((r:ℝ)+b) * (surplusMoment 2 r b - (surplusMoment 1 r b)^2) := by
  have hh := squared_error_lower (V r b) r b
  rw [stopped_centered] at hh
  rw [surplusMoment_mean, surplusMoment]
  convert! hh using 1
  ring

/-- A limiting raw moment sequence for a fixed strict red majority always
has strictly positive variance, so its standardized moments are defined. -/
theorem surplus_variance (R B : ℕ) (hB : 0 < B) (hR : B < R) (u : ℕ → ℝ)
    (h : ∀ j, Tendsto (fun m : ℕ => surplusMoment j (R*m) (B*m)) atTop (𝓝 (u j))) :
    0 < u 2 - (u 1)^2 := by
  have hlim := ((h 2).sub ((h 1).pow 2)).const_mul (4*((R:ℝ)+B))
  have hc : 0 < min ((R:ℝ)-B) B :=
    lt_min (sub_pos.mpr (Nat.cast_lt.mpr hR)) (Nat.cast_pos.mpr hB)
  apply pos_of_mul_pos_right (a := 4*((R:ℝ)+B)) _ (by positivity)
  apply lt_of_lt_of_le hc
  apply ge_of_tendsto hlim
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have hm0 : 0 < (m:ℝ) := by positivity
  apply le_of_mul_le_mul_right _ hm0
  have hs := surplus_variance_lower (R*m) (B*m)
  push_cast at hs
  calc
    _ ≤ min ((R:ℝ)*m - (B:ℝ)*m) ((B:ℝ)*m) := by
      rw [← sub_mul]
      exact le_min (mul_le_mul_of_nonneg_right (min_le_left _ _) hm0.le)
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hm0.le)
    _ ≤ _ := hs.trans (by ring_nf; exact le_rfl)

/-- For a fixed red majority, convergence of surplus moments gives
convergence of standardized moments of the original total payout. -/
theorem surplus_std_limit (R B : ℕ) (hB : 0 < B) (hR : B < R) (u : ℕ → ℝ)
    (h : ∀ i, Tendsto (fun m : ℕ => surplusMoment i (R*m) (B*m)) atTop (𝓝 (u i)))
    (j : ℕ) :
    Tendsto (fun m : ℕ => stdPayoff j (R*m) (B*m)) atTop (𝓝 (standardize u j)) := by
  simp_rw [stdPayoff_eq]
  exact tendsto_standardize (fun m i => surplusMoment i (R*m) (B*m)) u h
    (surplus_variance R B hB hR u h) j

end RedCard
