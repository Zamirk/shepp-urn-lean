import RedCard.Cut
import RedCard.MomentTail

/-!
# Support bounds for the forced draw horizon

An order-j moment of the surplus is bounded in absolute value by the jth
power of the number of cards. On a deck with nonnegative black surplus,
the cost of forcing draws down to k cards can therefore be bounded by an
even conserved quantity divided by k.
-/

noncomputable section
namespace RedCard

/-- Raw moment of the surplus at the optimal stop. For a biased deck this
is the moment of profit after subtracting the sure payoff from finishing. -/
def atOrder (j r b : ℕ) : ℝ := stopped (fun u v => ((v : ℝ) - u)^j) r b

private lemma average_abs {u v C : ℝ} (r b : ℕ) (hu : |u| ≤ C) (hv : |v| ≤ C) :
    |drawAverage r b u v| ≤ C := by
  unfold drawAverage
  have ht : 0 < (r : ℝ) + b + 2 := by positivity
  rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (r : ℝ)+1),
    abs_of_pos (by positivity : 0 < (b : ℝ)+1)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (r : ℝ)+1))
    (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (b : ℝ)+1))).trans_eq (by ring)

private lemma immediate_abs (j r b : ℕ) : |((b : ℝ)-r)^j| ≤ (r+b : ℝ)^j := by
  rw [abs_pow]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) b]

/-- Every possible terminal surplus lies between minus and plus the number
of cards present at the start of play. -/
theorem order_abs (j r b : ℕ) : |atOrder j r b| ≤ (r+b : ℝ)^j := by
  unfold atOrder
  induction r generalizing b with
  | zero =>
    rw [stopped]
    exact immediate_abs j 0 b
  | succ r ih =>
    induction b with
    | zero =>
      rw [stopped]
      exact (immediate_abs j 0 0).trans
        (pow_le_pow_left₀ (by positivity) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) r]) _)
    | succ b hb =>
      rw [stopped]
      split
      · apply average_abs
        · exact (ih (b+1)).trans
            (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _)
        · exact hb.trans (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _)
      · exact immediate_abs j (r+1) (b+1)

/-- After the forced draws there are only k cards from which to form
the terminal surplus. -/
theorem cut_abs (j k r b : ℕ) (h : k ≤ r+b) :
    |cut (atOrder j) k r b| ≤ (k : ℝ)^j := by
  induction r generalizing b with
  | zero =>
    rw [cut_black _ _ _ (by omega)]
    simpa using order_abs j 0 k
  | succ r ih =>
    induction b with
    | zero =>
      rw [cut_red _ _ _ (by omega)]
      simpa using order_abs j k 0
    | succ b hb =>
      rcases h.eq_or_lt with he | hl
      · rw [cut_eq _ _ _ _ he.symm]
        have he' := order_abs j (r+1) (b+1)
        rw [← Nat.cast_add, he.symm] at he'
        exact he'
      · rw [cut_step _ _ _ _ hl]
        exact average_abs r b (ih _ (by omega)) (hb (by omega))

/-- The extra factor k is absorbed by the available deck size. The
conserved upper bound can then be averaged back to the initial deck. -/
theorem early_gap (j k r b : ℕ) (hk : k ≤ r+b) (he : r ≤ b) :
    (k : ℝ) * |atOrder j r b - cut (atOrder j) k r b| ≤
      2 * conserved (2*(j+1)) r b := by
  have ht : (k : ℝ) ≤ r + (b : ℝ) := by exact_mod_cast hk
  have hc := (cut_abs j k r b hk).trans (pow_le_pow_left₀ (by positivity) ht j)
  have hg := (abs_sub _ _).trans (add_le_add (order_abs j r b) hc)
  calc
    _ ≤ (r+b : ℝ) * ((r+b : ℝ)^j + (r+b : ℝ)^j) :=
      mul_le_mul ht hg (abs_nonneg _) (by positivity)
    _ = 2 * (r+b : ℝ)^(j+1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (conserved_tail j r b he) (by norm_num)

end RedCard
