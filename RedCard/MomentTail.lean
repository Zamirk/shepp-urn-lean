import RedCard.Conserved

/-!
# Tail control from conserved quantities

On decks with a nonnegative black surplus, an even conserved quantity
dominates a power of the remaining deck size. Along rays with strictly
more red cards, all conserved quantities stay bounded. These two estimates
allow control of late visits to the stopping set without a probability model.
-/

namespace RedCard

private lemma conserved_black_nonneg (j b : ℕ) : 0 ≤ conserved j 0 b := by
  cases j with
  | zero => simp [conserved]
  | succ n =>
    induction n using Nat.twoStepInduction with
    | zero => exact (H_pos 0 b).le
    | one =>
      rw [conserved.eq_3, Nat.cast_zero, sub_zero]
      have h := H_pos 0 b
      positivity
    | more n h₀ h₁ =>
      rw [conserved.eq_4, Nat.cast_zero, sub_zero]
      positivity

/-- All orders are nonnegative, even at decks with negative surplus.
Use the two axes and the averaging law to handle the interior. -/
theorem conserved_nonneg (j r b : ℕ) : 0 ≤ conserved j r b := by
  induction r generalizing b with
  | zero => exact conserved_black_nonneg j b
  | succ r ih =>
    induction b with
    | zero =>
      cases j with
      | zero => simp [conserved]
      | succ n => rw [conserved_red]; positivity
    | succ b hb =>
      rw [conserved_harmonic]
      unfold drawAverage
      exact div_nonneg (add_nonneg (mul_nonneg (by positivity) (ih _))
        (mul_nonneg (by positivity) hb)) (by positivity)

/-- At every stop, even orders bound the corresponding powers of the
remaining deck size. -/
theorem conserved_tail (j r b : ℕ) (h : r ≤ b) :
    (r+b : ℝ)^(j+1) ≤ conserved (2*(j+1)) r b := by
  have hx : 0 ≤ (b : ℝ) - r := sub_nonneg.mpr (Nat.cast_le.mpr h)
  induction j with
  | zero =>
    rw [pow_one, show 2*(0+1) = 2 by decide, conserved.eq_3]
    exact le_add_of_nonneg_of_le (mul_nonneg hx (H_pos r b).le) (by linarith)
  | succ j ih =>
    rw [pow_succ, show 2*(j.succ+1) = (2*j+1)+3 by omega, conserved.eq_4]
    refine le_add_of_nonneg_of_le (mul_nonneg hx (conserved_nonneg _ _ _)) ?_
    rw [show 2*j+1+1 = 2*(j+1) by omega, mul_comm _ (r+b : ℝ)]
    refine mul_le_mul ?_ ih (by positivity) (by positivity)
    apply le_trans _ (le_mul_of_one_le_left (by positivity) (by
      linarith [Nat.cast_nonneg (α := ℝ) (2*j+1)]))
    linarith [Nat.cast_nonneg (α := ℝ) (2*j+1)]

/-- Nonnegativity two orders ahead turns the recurrence into an upper
bound at a deck with more reds than blacks. A common slack factor lets the
same inequality handle order zero. -/
private lemma bias_step (j r b : ℕ) :
    ((r : ℝ) - b) * conserved (j+1) r b ≤
      ((j : ℝ)+1) * ((r+b : ℝ)+j+1) * conserved j r b := by
  cases j with
  | zero =>
    have h := conserved_nonneg 2 r b
    rw [conserved.eq_3] at h
    simp only [Nat.zero_add, Nat.cast_zero, conserved.eq_1, conserved.eq_2]
    linarith
  | succ j =>
    have h := conserved_nonneg (j+3) r b
    rw [conserved.eq_4] at h
    push_cast
    have hp : 0 ≤ ((r+b : ℝ)+j+2)*conserved (j+1) r b :=
      mul_nonneg (by positivity) (conserved_nonneg _ _ _)
    linarith only [h,hp]

/-- Every fixed order is bounded uniformly in the multiplier m on a ray
whose red count exceeds its black count. -/
theorem conserved_bias (j R B : ℕ) (hB : 0 < B) (hR : B < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → conserved j (R*m) (B*m) ≤ C := by
  have hB' : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hd : (1 : ℝ) ≤ (R : ℝ) - B := by
    have hs : (B : ℝ) + 1 ≤ R := by exact_mod_cast hR
    linarith
  induction j with
  | zero => exact ⟨1,by norm_num,fun _ _ => by simp [conserved]⟩
  | succ j ih =>
    obtain ⟨C,hC,h⟩ := ih
    refine ⟨((j : ℝ)+1)*((R+B : ℝ)+j+1)*C, by positivity, ?_⟩
    intro m hm
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hstep := bias_step j (R*m) (B*m)
    rw [Nat.cast_mul, Nat.cast_mul] at hstep
    have hscale : (m : ℝ) ≤ (R : ℝ)*m - (B : ℝ)*m := by
      rw [← sub_mul]
      exact le_mul_of_one_le_left (by positivity) hd
    have ht : (R : ℝ)*m + (B : ℝ)*m + j + 1 ≤ ((R+B : ℝ)+j+1)*m := by
      linarith only [le_mul_of_one_le_right (by positivity : 0 ≤ (j:ℝ)+1) hm']
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hm : (0 : ℝ) < m)
    refine (mul_le_mul_of_nonneg_right hscale (conserved_nonneg _ _ _)).trans
      (hstep.trans ?_)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (j:ℝ)+1))
      (h m hm) (conserved_nonneg _ _ _) (by positivity)).trans_eq (by ring)

end RedCard
