import RedCard.Variance

/-!
# Relating the stopped surplus to the payoff recursion in Voepel

This file uses a test function of the payout, so it avoids any use of
generating functions or differentiation. A red adds one to the payout.
Voepel's m counts negative balls and p counts positive ones. Our order
is r = p and b = m. We draw exactly when taking one more draw and
continuing optimally has strictly positive expected additional value.
-/
noncomputable section
namespace RedCard
open Filter Real Topology

/-- Expected extra profit from committing to one more draw, then playing
optimally. Both colours are present, in counts r+1 and b+1. -/
def oneDraw (r b : ℕ) : ℝ :=
  drawAverage r b (1 + game r (b+1)) (game (r+1) b - 1)

/-- The payoff version of the recurrence in Voepel, Eq. (2.3).
The test function is evaluated on actual total profit from this deck.
If only red cards remain, cash all of them. If only black remain, stop.
At equality the expected additional gain is zero and play ends. -/
def payoffExpectation : ℕ → ℕ → (ℝ → ℝ) → ℝ
  | 0, _, f => f 0
  | r+1, 0, f => f ((r:ℝ)+1)
  | r+1, b+1, f =>
    if 0 < oneDraw r b then
      drawAverage r b (payoffExpectation r (b+1) (fun u => f (1+u)))
        (payoffExpectation (r+1) b (fun u => f (u-1)))
    else f 0

/-- Strict positivity of the additional draw is exactly the continuation
test of the shifted value recursion. -/
theorem oneDraw_pos (r b : ℕ) :
    0 < oneDraw r b ↔ (b:ℝ)-r < V (r+1) (b+1) := by
  have he : game (r+1) (b+1) = max 0 (oneDraw r b) := bellman r b
  rw [← show 0 < game (r+1) (b+1) ↔ 0 < oneDraw r b by
    rw [he,lt_max_iff]; simp]
  unfold game
  push_cast
  constructor <;> intro h <;> linarith

/-- The two ways of tracking profit agree for every test function,
including nonlinear ones, and for all initial colour counts. -/
theorem payoff_eq_stopped (r b : ℕ) (f : ℝ → ℝ) :
    payoffExpectation r b f =
      stopped (fun i j => f (((r:ℝ)-b) + ((j:ℝ)-i))) r b := by
  induction r generalizing b f with
  | zero => simp [payoffExpectation,stopped]
  | succ r ih =>
    induction b generalizing f with
    | zero => simp [payoffExpectation,stopped]
    | succ b jh =>
      rw [payoffExpectation, stopped]
      by_cases h : 0 < oneDraw r b
      · rw [if_pos h, if_pos ((oneDraw_pos r b).mp h), ih, jh]
        apply congrArg₂ (drawAverage r b)
        · apply congrArg (fun g => stopped g r (b+1))
          funext i j
          apply congrArg f
          push_cast
          ring
        · apply congrArg (fun g => stopped g (r+1) b)
          funext i j
          apply congrArg f
          push_cast
          ring
      · rw [if_neg h, if_neg (mt (oneDraw_pos r b).mpr h)]
        apply congrArg f
        ring

/-- The direct recursion recovers the optimal expected value. -/
theorem payoff_mean (r b : ℕ) :
    payoffExpectation r b (fun u => u) = game r b := by
  have shift (i j : ℕ) (c : ℝ) :
      stopped (fun v w => c + ((w:ℝ)-v)) i j = c + V i j := by
    induction i generalizing j with
    | zero => simp [stopped,V]
    | succ i hi =>
      induction j with
      | zero => simp [stopped,V]
      | succ j hj =>
        rw [stopped]
        split
        next h =>
          rw [hi, hj, V_continues h]
          unfold drawAverage
          field_simp
          ring
        next h =>
          have hv := V_payoff (i+1) (j+1)
          push_cast at hv ⊢
          linarith
  rw [payoff_eq_stopped,shift]
  rfl

/-- Central second moment of the payout from a balanced deck. -/
def voepelVariance (m : ℕ) : ℝ :=
  let μ := payoffExpectation m m (fun u => u)
  payoffExpectation m m (fun u => (u - μ)^2)

theorem voepelVariance_eq (m : ℕ) : voepelVariance m = urnVariance m := by
  unfold voepelVariance urnVariance
  simp only [payoff_eq_stopped,sub_self,zero_add]

/-- Problem 3.2 expressed directly in terms of Voepel's payoff recursion. -/
theorem voepel_formula :
    ∃ a : ℝ, IsContact a ∧ (∀ b : ℝ, IsContact b → b = a) ∧
      (0.143038 < varianceRate a ∧ varianceRate a < 0.143040) ∧
      Tendsto (fun m : ℕ => voepelVariance m / m) atTop (𝓝 (varianceRate a)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
        |voepelVariance m - varianceRate a * m| ≤ C * (m:ℝ)^(3/4:ℝ) := by
  simpa only [voepelVariance_eq] using voepel_3_2

end RedCard
