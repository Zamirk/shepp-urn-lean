import RedCard.Stop

/-!
# Expectations at the optimal stop

The game uses the stop-on-ties convention. We recurse directly over the
two remaining counts, keeping all expectations finite. This gives a
finite-deck version of optional stopping without any limiting argument.
-/

noncomputable section
namespace RedCard
open Real

/-- The expected value of a draw with r+1 reds and b+1 blacks remaining. -/
def drawAverage (r b : ℕ) (u v : ℝ) : ℝ :=
  ((r + 1 : ℝ) * u + (b + 1 : ℝ) * v) / (r + b + 2 : ℝ)

/-- Expected value of g evaluated at the remaining red and black counts when
the optimal player stops. All remaining reds are drawn in a red-only deck. -/
def stopped (g : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, b => g 0 b
  | _ + 1, 0 => g 0 0
  | r + 1, b + 1 =>
      if (b : ℝ) - r < V (r + 1) (b + 1) then
        drawAverage r b (stopped g r (b + 1)) (stopped g (r + 1) b)
      else g (r + 1) (b + 1)

private theorem payoff_of_stop {r b : ℕ}
    (h : ¬ (b : ℝ) - r < V (r + 1) (b + 1)) :
    V (r + 1) (b + 1) = ((b + 1 : ℕ) : ℝ) - (r + 1 : ℕ) := by
  refine le_antisymm ?_ (V_payoff _ _)
  push_cast
  linarith

private theorem stopped_identification (g f : ℕ → ℕ → ℝ)
    (hstop : ∀ r b, V r b = (b : ℝ) - r → g r b = f r b)
    (hred : ∀ r, g 0 0 = f (r + 1) 0)
    (hstep : ∀ r b : ℕ, (b : ℝ) - r < V (r + 1) (b + 1) →
      f (r + 1) (b + 1) = drawAverage r b (f r (b + 1)) (f (r + 1) b))
    (r b : ℕ) : stopped g r b = f r b := by
  induction r generalizing b with
  | zero =>
    rw [stopped]
    exact hstop 0 b (by simp [V])
  | succ r ih =>
    induction b with
    | zero => rw [stopped, hred]
    | succ b jh =>
      rw [stopped]
      split
      next h => rw [ih, jh, hstep r b h]
      next h => exact hstop _ _ (payoff_of_stop h)

/-- The stopped surplus has expected value V. For a balanced initial deck
this is also the expected payoff. -/
theorem stopped_mean (r b : ℕ) :
    stopped (fun i j => (j : ℝ) - i) r b = V r b :=
  stopped_identification _ V (fun _ _ h => h.symm) (by intro i; simp [V])
    (fun _ _ h => V_continues h) r b

/-- H is unchanged in expectation at the optimal stop. -/
theorem stopped_H (r b : ℕ) : stopped H r b = H r b :=
  stopped_identification H H (fun _ _ _ => rfl) (by intro i; simp)
    (fun i j _ => H_harmonic i j) r b

/-- The second conserved quantity, t + x H. -/
def timeSurplus (r b : ℕ) : ℝ := ((r : ℝ) + b) + ((b : ℝ) - r) * H r b

private theorem timeSurplus_step (r b : ℕ) :
    timeSurplus (r + 1) (b + 1) =
      drawAverage r b (timeSurplus r (b + 1)) (timeSurplus (r + 1) b) := by
  have hr := H_add_red r (b + 1)
  have hb : H (r + 1) (b + 1) = _ := H.eq_2 _ _
  unfold timeSurplus drawAverage
  push_cast at hr hb ⊢
  rw [show (r : ℝ) + (b + 1) + 1 = r + b + 2 by ring] at hr
  rw [show (r : ℝ) + 1 + b + 1 = r + b + 2 by ring] at hb
  field_simp at hr hb ⊢
  linear_combination ((b : ℝ) - r + 1) / 2 * hr + ((b : ℝ) - r - 1) / 2 * hb

theorem stopped_time (r b : ℕ) :
    stopped (fun i j => ((i : ℝ) + j) + ((j : ℝ) - i) * H i j) r b =
      ((r : ℝ) + b) + ((b : ℝ) - r) * H r b :=
  stopped_identification timeSurplus timeSurplus (fun _ _ _ => rfl)
    (by intro i; simp [timeSurplus]) (fun i j _ => timeSurplus_step i j) r b

/-- A comparison at both children passes to their weighted average.
No sign hypothesis on p, q, C or l is required. -/
private theorem mix_bound (r b : ℕ) {q p C l u v w y u' v' w' y' : ℝ}
    (hr : |u - q * v| ≤ p * (C + l * w - y))
    (hb : |u' - q * v'| ≤ p * (C + l * w' - y')) :
    |drawAverage r b u u' - q * drawAverage r b v v'| ≤
      p * (C + l * drawAverage r b w w' - drawAverage r b y y') := by
  let R : ℝ := (r : ℝ) + 1
  let B : ℝ := (b : ℝ) + 1
  let t : ℝ := (r : ℝ) + b + 2
  have hr0 : 0 < R := by unfold R; positivity
  have hb0 : 0 < B := by unfold B; positivity
  have ht0 : 0 < t := by unfold t; positivity
  calc
    _ = |(R * (u - q * v) + B * (u' - q * v')) / t| := by
      unfold drawAverage R B t
      congr 1
      ring
    _ ≤ (R * (p * (C + l * w - y)) + B * (p * (C + l * w' - y'))) / t := by
      rw [abs_div, abs_of_pos ht0]
      apply div_le_div_of_nonneg_right _ ht0.le
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul B, abs_of_pos hr0, abs_of_pos hb0]
      exact add_le_add (mul_le_mul_of_nonneg_left hr hr0.le) (mul_le_mul_of_nonneg_left hb hb0.le)
    _ = _ := by
      unfold drawAverage R B t
      field_simp
      ring

/-- After a continuation the two children remain inside the wider strip,
even if the next draw crosses the optimal boundary. -/
private theorem children_strip (r b : ℕ) (h : (b : ℝ) - r < V (r + 1) (b + 1)) :
    ((b + 1 : ℕ) : ℝ) - r ≤ 4 * √((r : ℝ) + (b + 1 : ℕ)) ∧
      (b : ℝ) - (r + 1 : ℕ) ≤ 4 * √(((r + 1 : ℕ) : ℝ) + b) := by
  have hprev : (b : ℝ) - r < 2 * √((r : ℝ) + b + 2) := by
    by_contra! hhigh
    have hc := stop_high (r + 1) (b + 1) (by
      push_cast
      rw [show (r : ℝ) + 1 + (b + 1) = r + b + 2 by ring]
      linarith)
    push_cast at hc
    linarith
  have h1 : 1 ≤ √((r : ℝ) + b + 1) := Real.one_le_sqrt.mpr (by
    linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) b])
  have h2 : √((r : ℝ) + b + 2) ≤ 3 / 2 * √((r : ℝ) + b + 1) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) b]
  push_cast
  rw [show (r : ℝ) + (b + 1) = r + b + 1 by ring,
      show (r : ℝ) + 1 + b = r + b + 1 by ring]
  constructor <;> linarith

private theorem stopped_compare (m : ℕ) (q p C l : ℝ) (g j k u : ℕ → ℕ → ℝ)
    (h : ∀ r b : ℕ, r + b ≤ m + m → r ≤ b → (b : ℝ) - r ≤ 4 * √(r + b : ℝ) →
      |g r b - q * j r b| ≤ p * (C + l * k r b - u r b))
    (r b : ℕ) (ht : r + b ≤ m + m) (hx : (b : ℝ) - r ≤ 4 * √(r + b : ℝ)) :
    |stopped g r b - q * stopped j r b| ≤
      p * (C + l * stopped k r b - stopped u r b) := by
  induction r generalizing b with
  | zero =>
    simp only [stopped]
    exact h 0 b ht (Nat.zero_le _) hx
  | succ r ih =>
    induction b with
    | zero =>
      simp only [stopped]
      exact h 0 0 (by omega) le_rfl (by simp)
    | succ b jh =>
      simp only [stopped]
      by_cases hc : (b : ℝ) - r < V (r + 1) (b + 1)
      · simp only [if_pos hc]
        obtain ⟨h₁, h₂⟩ := children_strip r b hc
        exact mix_bound r b (ih (b + 1) (by omega) h₁) (jh (by omega) h₂)
      · simp only [if_neg hc]
        have hv := V_nonneg (r + 1) (b + 1)
        rw [payoff_of_stop hc] at hv
        have hbr : r + 1 ≤ b + 1 := by exact_mod_cast sub_nonneg.mp hv
        exact h _ _ ht hbr hx

/-- A pointwise estimate at reachable terminal states bounds the second
moment for a balanced deck. The conserved quantities can be evaluated
at the initial state, leaving only the second moment as an expectation. -/
theorem stopped_bound (m : ℕ) (q p C l : ℝ)
    (h : ∀ r b : ℕ, r + b ≤ m + m → r ≤ b → (b : ℝ) - r ≤ 4 * Real.sqrt (r + b : ℝ) →
      |((b : ℝ) - r) ^ 2 - q * ((r + b : ℝ) + ((b : ℝ) - r) * H r b)| ≤
        p * (C + l * H r b - ((b : ℝ) - r))) :
    |stopped (fun r b => ((b : ℝ) - r) ^ 2) m m - q * ((m : ℝ) + m)| ≤
      p * (C + l * H m m - V m m) := by
  have h₀ := stopped_compare m q p C l (fun i j => ((j : ℝ) - i) ^ 2)
    (fun i j => ((i : ℝ) + j) + ((j : ℝ) - i) * H i j) H (fun i j => (j : ℝ) - i)
    h m m le_rfl (by rw [sub_self]; positivity)
  rw [stopped_time, stopped_H, stopped_mean, sub_self, zero_mul, add_zero] at h₀
  exact h₀

/-- The expected squared displacement about u. At u = V this gives the
variance as the second raw moment less the squared mean. -/
theorem stopped_centered (r b : ℕ) (u : ℝ) :
    stopped (fun i j => (((j : ℝ) - i) - u) ^ 2) r b =
      stopped (fun i j => ((j : ℝ) - i) ^ 2) r b - 2 * u * V r b + u ^ 2 := by
  induction r generalizing b with
  | zero =>
    simp only [stopped, V, Nat.cast_zero]
    ring
  | succ r ih =>
    induction b with
    | zero =>
      simp only [stopped, V, Nat.cast_zero]
      ring
    | succ b jh =>
      simp only [stopped]
      by_cases hc : (b : ℝ) - r < V (r + 1) (b + 1)
      · simp only [if_pos hc]
        rw [ih, jh, V_continues hc]
        unfold drawAverage
        field_simp
        ring
      · simp only [if_neg hc]
        rw [payoff_of_stop hc]
        ring

end RedCard
