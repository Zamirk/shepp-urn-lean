import RedCard.Base

/-! The exact Bellman game. The two naturals are the red and black counts.
We use the shifted payoff b - r. The shift is undone in game.
The comparison function is defined by a one-colour recurrence, avoiding
division by binomial coefficients at impossible states. -/
noncomputable section
namespace RedCard
open Real

/-- Best expected final black surplus. -/
def V : ℕ → ℕ → ℝ
  | 0, b => b
  | _ + 1, 0 => 0
  | r+1, b+1 => max ((b : ℝ) - r)
      (((r + 1 : ℝ) * V r (b+1) + (b + 1 : ℝ) * V (r+1) b) / (r+b+2 : ℝ))

def game (r b : ℕ) : ℝ := (r : ℝ) - b + V r b

@[simp] theorem onlyRed (r : ℕ) : game r 0 = r := by
  cases r <;> simp [game, V]
@[simp] theorem onlyBlack (b : ℕ) : game 0 b = 0 := by simp [game, V]

/-- With both colours present the player may stop, or draw and receive +1 or -1. -/
theorem bellman (r b : ℕ) :
    game (r+1) (b+1) =
    max 0 (((r+1 : ℝ) * (1 + game r (b+1)) + (b+1 : ℝ) * (game (r+1) b - 1)) /
      (r+b+2 : ℝ)) := by
  unfold game
  rw [V, add_max]
  push_cast
  congr 1
  · ring
  · field_simp
    ring

theorem V_payoff (r b : ℕ) : (b : ℝ) - r ≤ V r b := by
  cases r with
  | zero => simp [V]
  | succ r =>
    cases b with
    | zero => simp [V]; linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]
    | succ b =>
      rw [V]
      push_cast
      exact le_max_of_le_left (by linarith)

theorem V_nonneg (r b : ℕ) : 0 ≤ V r b := by
  induction r generalizing b with
  | zero => simp [V]
  | succ r ih =>
    induction b with
    | zero => simp [V]
    | succ b hb =>
      rw [V]
      exact le_max_of_le_right (div_nonneg
        (add_nonneg (mul_nonneg (by positivity) (ih _))
          (mul_nonneg (by positivity) hb)) (by positivity))

theorem V_continues {r b : ℕ} (h : (b : ℝ) - r < V (r+1) (b+1)) :
    V (r+1) (b+1) =
    ((r+1 : ℝ) * V r (b+1) + (b+1 : ℝ) * V (r+1) b) / (r+b+2 : ℝ) := by
  rw [V] at h ⊢
  exact max_eq_right ((lt_max_iff.mp h).resolve_left (lt_irrefl _)).le

/-- The comparison function with scale one, built by adding black cards. -/
def H (r : ℕ) : ℕ → ℝ
  | 0 => 1
  | b+1 => 2 * (b+1 : ℝ) / (r+b+1 : ℝ) * H r b + 1

@[simp] theorem H_zero (r : ℕ) : H r 0 = 1 := by rw [H]
theorem H_pos (r b : ℕ) : 0 < H r b := by
  induction b with
  | zero => simp
  | succ b ih => rw [H]; positivity

theorem H_add_red (r b : ℕ) :
    H (r+1) b = 2 * (r+1 : ℝ) / (r+b+1 : ℝ) * H r b - 1 := by
  induction b with
  | zero =>
    simp only [H_zero, Nat.cast_zero]
    field_simp
    ring
  | succ b ih =>
    rw [H, ih, H.eq_2 r b]
    push_cast
    field_simp
    ring

theorem H_harmonic (r b : ℕ) :
    H (r+1) (b+1) =
    ((r+1 : ℝ) * H r (b+1) + (b+1 : ℝ) * H (r+1) b) / (r+b+2 : ℝ) := by
  have h := H_add_red r (b+1)
  have k : H (r+1) (b+1) = _ := H.eq_2 _ _
  push_cast at h k
  rw [show (r:ℝ)+(b+1)+1 = r+b+2 by ring] at h
  rw [show (r:ℝ)+1+b+1 = r+b+2 by ring] at k
  field_simp at h k ⊢
  linarith

theorem H_diag (n : ℕ) :
    H (n+1) (n+1) = (2 * n + 2 : ℝ) / (2 * n + 1) * H n n := by
  rw [H, H_add_red n n]
  push_cast
  field_simp
  ring

theorem H_extra (n : ℕ) :
    H (n+1) n = H n n + H n n / (2 * n + 1) - 1 := by
  rw [H_add_red]
  field_simp
  ring

/-- This difference is the actual error, including on the axes. -/
def D (l : ℝ) (r b : ℕ) : ℝ := V r b - l * H r b

theorem D_harmonic (l : ℝ) (r b : ℕ) (h : (b : ℝ) - r < V (r+1) (b+1)) :
    D l (r+1) (b+1) =
    ((r+1 : ℝ) * D l r (b+1) + (b+1 : ℝ) * D l (r+1) b) / (r+b+2 : ℝ) := by
  unfold D
  rw [V_continues h, H_harmonic]
  ring

theorem gain_exact (l : ℝ) (n : ℕ) :
    game (n+1) n - game n n = 1 - l + l * (H n n / (2*n+1)) +
      (D l (n+1) n - D l n n) := by
  unfold game D
  rw [H_extra]
  push_cast
  ring

end RedCard
