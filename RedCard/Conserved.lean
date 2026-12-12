import RedCard.Stopped

/-!
# A family of conserved quantities for the urn

Order one is H and order two is the time-surplus function plus one.
Higher orders are defined entirely by recurrence. A simultaneous induction
tracks the ordinary and signed averages of the two successor states.
-/

noncomputable section
namespace RedCard

/-- The order-j conserved function at r remaining reds and b remaining blacks. -/
def conserved : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 1
  | 1, r, b => H r b
  | 2, r, b => ((b : ℝ) - r) * H r b + ((r + b : ℝ) + 1)
  | j + 3, r, b => ((b : ℝ) - r) * conserved (j + 2) r b +
      ((j : ℝ) + 1) * ((r + b : ℝ) + j + 2) * conserved (j + 1) r b

/-- For order n+1 the signed average is n times the previous order,
except at order one where the signed average is one. -/
private def signedTerm : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 1
  | n + 1, r, b => ((n : ℝ) + 1) * conserved (n + 1) r b

private theorem next_conserved (n r b : ℕ) :
    conserved (n + 2) r b = ((b : ℝ) - r) * conserved (n + 1) r b +
      ((r + b : ℝ) + n + 1) * signedTerm n r b := by
  cases n with
  | zero => simp [conserved, signedTerm]
  | succ n =>
    rw [conserved.eq_4, signedTerm.eq_2]
    push_cast
    ring

private theorem red_only (n r : ℕ) :
    conserved (n + 1) r 0 = (n.factorial : ℝ) ∧ signedTerm n r 0 = (n.factorial : ℝ) := by
  induction n with
  | zero => simp [conserved, signedTerm]
  | succ n ih =>
    rw [next_conserved, signedTerm.eq_2, ih.1, ih.2, Nat.factorial_succ]
    push_cast
    constructor <;> ring

/-- At the empty deck and at every red-only deck the positive orders
are factorials. -/
theorem conserved_red (n r : ℕ) : conserved (n + 1) r 0 = (n.factorial : ℝ) :=
  (red_only n r).1

/- In `averages`, c is the parent value and u,v are the two child values,
with the red draw first. d,e,f denote the corresponding signed terms.
All identities have been multiplied through by the positive deck size t.
The last identity also covers order one, where d=e=f=1. -/
private def averages (R B t x n c u v d e f : ℝ) : Prop :=
  R * u + B * v = t * c ∧
  R * u - B * v = t * d ∧
  R * e + B * f = t * d ∧
  (t + n) * (R * e - B * f) = t * (n * c - x * d)

private theorem averages_next {R B t x n c u v d e f : ℝ}
    (h : averages R B t x n c u v d e f) :
    averages R B t x (n + 1)
      (x * c + (t + n + 1) * d)
      ((x + 1) * u + (t + n) * e)
      ((x - 1) * v + (t + n) * f)
      ((n + 1) * c) ((n + 1) * u) ((n + 1) * v) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination x * h₁ + h₂ + (t + n) * h₃
  · linear_combination x * h₂ + h₁ + h₄
  · linear_combination (n + 1) * h₁
  · linear_combination (t + n + 1) * (n + 1) * h₂

private theorem conserved_averages (n r b : ℕ) :
    averages (r + 1) (b + 1) (r + b + 2) ((b : ℝ) - r) n
      (conserved (n + 1) (r + 1) (b + 1))
      (conserved (n + 1) r (b + 1))
      (conserved (n + 1) (r + 1) b)
      (signedTerm n (r + 1) (b + 1))
      (signedTerm n r (b + 1))
      (signedTerm n (r + 1) b) := by
  induction n with
  | zero =>
    simp only [Nat.zero_add, Nat.cast_zero, conserved.eq_2, signedTerm.eq_1]
    have hr := H_add_red r (b + 1)
    have hb : H (r + 1) (b + 1) = _ := H.eq_2 _ _
    push_cast at hr hb
    rw [show (r : ℝ) + (b + 1) + 1 = r + b + 2 by ring] at hr
    rw [show (r : ℝ) + 1 + b + 1 = r + b + 2 by ring] at hb
    field_simp at hr hb
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · ring
    · ring
  | succ n ih =>
    rw [next_conserved, next_conserved n r (b + 1), next_conserved n (r + 1) b,
      signedTerm.eq_2, signedTerm.eq_2, signedTerm.eq_2]
    push_cast
    convert! averages_next ih using 1 <;> ring

/-- For any order, a draw from a deck with both colours preserves the
expected value of the conserved function. -/
theorem conserved_harmonic (j r b : ℕ) :
    conserved j (r + 1) (b + 1) =
      drawAverage r b (conserved j r (b + 1)) (conserved j (r + 1) b) := by
  unfold drawAverage
  rw [eq_div_iff (by positivity)]
  cases j with
  | zero => simp only [conserved.eq_1]; ring
  | succ n =>
    rw [mul_comm]
    exact (conserved_averages n r b).1.symm

/-- Under optimal play with stopping on ties the order-j function at the
final deck has expectation equal to its initial value. -/
theorem stopped_conserved (j r b : ℕ) : stopped (conserved j) r b = conserved j r b := by
  induction r generalizing b with
  | zero => rw [stopped]
  | succ r ih =>
    induction b with
    | zero =>
      rw [stopped]
      cases j with
      | zero => simp [conserved]
      | succ n => rw [conserved_red, conserved_red]
    | succ b jh =>
      rw [stopped]
      split
      · rw [ih, jh, ← conserved_harmonic]
      · rfl

end RedCard
