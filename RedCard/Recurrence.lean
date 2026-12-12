import RedCard.Game

/-!
# Connecting the public recurrence to the shifted game

The original question is [Tad's card game](https://math.stackexchange.com/questions/1463216).
The two definitions below transcribe the recurrence from
[Trlstanc's proposed formalization, PR 112119](https://github.com/lefttosolve2/open-math-agents/pull/112119)
at commit `e0b572dabedf10de5b8c97883cd236195ff56bca`.
We prove equivalence at every pair of remaining counts, including the empty deck.
-/

noncomputable section
namespace RedCard

/-- Value of play when the initial excess of reds was Δ. The first argument
after Δ counts the remaining red cards and the second counts black cards. -/
def fDelta (Δ : ℤ) : ℕ → ℕ → ℝ
  | 0, 0 => (Δ : ℝ)
  | 0, b+1 => max ((b + 1 : ℝ) + Δ) (fDelta Δ 0 b)
  | r+1, 0 => max (-(r + 1 : ℝ) + Δ) (fDelta Δ r 0)
  | r+1, b+1 =>
    max ((b + 1 : ℝ) - (r + 1 : ℝ) + Δ)
      (((r + 1 : ℝ) / ((r + 1 : ℝ) + (b + 1 : ℝ))) * fDelta Δ r (b+1) +
       ((b + 1 : ℝ) / ((r + 1 : ℝ) + (b + 1 : ℝ))) * fDelta Δ (r+1) b)

/-- Start the public recurrence at the actual initial imbalance. -/
def gameValue (r b : ℕ) : ℝ := fDelta ((r : ℤ) - b) r b

/-- For every possible initial imbalance, the public value is the shifted
Bellman value plus that imbalance. -/
theorem fDelta_eq (Δ : ℤ) (r b : ℕ) : fDelta Δ r b = (Δ : ℝ) + V r b := by
  induction r generalizing b with
  | zero =>
    induction b with
    | zero => simp [fDelta, V]
    | succ b ih =>
      rw [fDelta, ih, V, V]
      push_cast
      rw [max_eq_left (by linarith)]
      ring
  | succ r ih =>
    induction b with
    | zero =>
      have hr : V r 0 = 0 := by cases r <;> simp [V]
      rw [fDelta, ih, hr, V, max_eq_right (by linarith [Nat.cast_nonneg r (α := ℝ)])]
    | succ b hb =>
      rw [fDelta, ih, hb, V, add_max]
      congr 1
      · ring
      · rw [show (r + 1 : ℝ) + (b + 1 : ℝ) = r + b + 2 by ring]
        field_simp
        ring

/-- The two formulations agree for all initial decks. -/
theorem game_eq_gameValue (r b : ℕ) : game r b = gameValue r b := by
  rw [gameValue, fDelta_eq, game, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]

end RedCard
