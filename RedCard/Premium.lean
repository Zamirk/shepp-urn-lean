import RedCard.Game
import RedCard.Digits

/-!
# An explicit finite upper bound when red cards are in the majority

The same harmonic function used for asymptotics gives a bound for every
finite deck. No diffusion approximation is needed.
-/

namespace RedCard

private theorem harmonic_diff (b r : ℕ) (hbr : r ≤ b) :
    2*((b:ℝ)-r) ≤ H r b - H b r := by
  induction b generalizing r with
  | zero =>
    have : r = 0 := by omega
    simp [this]
  | succ b ih =>
    rcases hbr.eq_or_lt with he|hl
    · simp [he]
    rcases (Nat.le_of_lt_succ hl).eq_or_lt with he|hl'
    · subst r
      rw [H.eq_2, H_add_red]
      push_cast
      linarith
    have hm := ih (r+1) hl'
    have hbr' : (r:ℝ)+1 ≤ b := by exact_mod_cast hl'
    push_cast at hm
    have hid : H r (b+1) - H (b+1) r =
        2 + ((b:ℝ)+1)/((r:ℝ)+1) * (H (r+1) b - H b (r+1) + 2) := by
      rw [H.eq_2, H_add_red, H_add_red, H.eq_2]
      rw [add_comm (b:ℝ) r]
      field_simp
      ring
    rw [hid]
    push_cast
    have step := mul_le_mul_of_nonneg_right
      (show (1:ℝ) ≤ ((b:ℝ)+1)/(r+1) by rw [le_div_iff₀ (by positivity)]; linarith)
      (show 0 ≤ H (r+1) b - H b (r+1) + 2 by linarith)
    linarith

private theorem harmonic_stop (r b : ℕ) : 2*((b:ℝ)-r)+1 ≤ H r b := by
  have one (u v : ℕ) : 1 ≤ H u v := by
    cases v with
    | zero => simp
    | succ v =>
      rw [H]
      have := H_pos u v
      exact le_add_of_nonneg_left (by positivity)
  rcases le_total r b with h|h
  · linarith [harmonic_diff b r h, one b r]
  · have h' : (b:ℝ) ≤ r := by exact_mod_cast h
    linarith [one r b]

/-- Twice the expected surplus plus one is bounded by the harmonic comparison. -/
theorem surplus_harmonic (r b : ℕ) : 2 * V r b + 1 ≤ H r b := by
  induction r generalizing b with
  | zero =>
    induction b with
    | zero => simp [V]
    | succ b ih =>
      rw [V] at ih
      rw [V, H]
      push_cast
      rw [zero_add, show 2 * ((b:ℝ) + 1) / (b+1) = 2 by
        field_simp]
      linarith [Nat.cast_nonneg (α := ℝ) b]
  | succ r ih =>
    induction b with
    | zero => simp [V]
    | succ b jh =>
      have hr := ih (b+1)
      rw [V]
      have hd : (0:ℝ) < r+b+2 := by positivity
      have hm := mul_le_mul_of_nonneg_left hr (show (0:ℝ) ≤ r+1 by positivity)
      have hn := mul_le_mul_of_nonneg_left jh (show (0:ℝ) ≤ b+1 by positivity)
      rcases le_total ((b:ℝ)-r)
        (((r+1:ℝ)*V r (b+1) + (b+1:ℝ)*V (r+1) b) / (r+b+2:ℝ)) with h|h
      · rw [max_eq_right h, H_harmonic]
        field_simp
        linarith only [hm, hn]
      · rw [max_eq_left h]
        have hv := harmonic_stop (r+1) (b+1)
        push_cast at hv
        linarith only [hv]

private theorem harmonic_cap (r b : ℕ) (h : b ≤ r) :
    (H r b - 1) * ((r:ℝ)+2-b) ≤ 2*b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hbr : (b:ℝ)+1 ≤ r := by exact_mod_cast h
    have hu := ih (by omega)
    rw [H]
    push_cast
    rw [add_sub_cancel_right]
    have hp : (0:ℝ) < r+2-b := by linarith
    have hq : (0:ℝ) < r+2-(b+1) := by linarith
    have hb : (0:ℝ) < b+1 := by positivity
    have hm : H r b * ((r:ℝ)+2-b) ≤ r+b+2 := by linarith
    have hstep : H r b * ((r:ℝ)+2-(b+1)) ≤ r+b+1 := by
      apply le_of_mul_le_mul_right _ hp
      nlinarith only [mul_le_mul_of_nonneg_right hm hq.le, Nat.cast_nonneg (α := ℝ) b]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hstep hb.le, hstep]

/-- Advantage of optimal stopping over taking every card, bounded for any
finite deck with a weak red majority. -/
theorem majority_premium (r b : ℕ) (h : b ≤ r) :
    game r b - ((r:ℝ)-b) ≤ (b:ℝ) / (r+2-b:ℝ) := by
  have hbr : (b:ℝ) ≤ r := by exact_mod_cast h
  have hp : (0:ℝ) < r+2-b := by linarith
  rw [game, add_sub_cancel_left, le_div_iff₀ hp]
  linarith only [harmonic_cap r b h, mul_le_mul_of_nonneg_right (surplus_harmonic r b) hp.le]

/-- For three red cards per black the premium is always below half a dollar. -/
theorem three_red_premium (b : ℕ) : game (3*b) b - 2*b < (1:ℝ)/2 := by
  have h := majority_premium (3*b) b (by omega)
  push_cast at h
  rw [show (3:ℝ)*b-b = 2*b by ring] at h
  refine lt_of_le_of_lt h ?_
  rw [div_lt_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) b] :
    (0:ℝ) < 3*b+2-b)]
  linarith

/-- At every fixed black fraction below 1 − a² the smooth extrapolation
overstates the game value by at least a positive, scale-independent amount.
Here the fraction is represented by B/(R+B), with m copies of each group. -/
theorem extrapolation_gap (a : ℝ)
    (R B m : ℕ) (h : B < R) (hm : 0 < m)
    (hp : (B:ℝ) < (1-a^2)*(R+B)) :
    0 < ((1-a^2)*(R+B)-B) / (R-B:ℝ) ∧
    ((1-a^2)*(R+B)-B) / (R-B:ℝ) ≤
      (1-a^2)*(R+B) / (R-B:ℝ) -
        (game (R*m) (B*m) - ((R:ℝ)*m-B*m)) := by
  have hd : (0:ℝ) < (R:ℝ)-B := sub_pos.mpr (by exact_mod_cast h)
  have hn : (0:ℝ) < m := by exact_mod_cast hm
  have h₁ := majority_premium (R*m) (B*m) (Nat.mul_le_mul_right _ h.le)
  push_cast at h₁
  have h₂ : (B:ℝ)*m / (R*m+2-B*m:ℝ) ≤ (B:ℝ)/(R-B:ℝ) := by
    have hu : (0:ℝ) < (R:ℝ)*m+2-B*m := by nlinarith [mul_pos hd hn]
    rw [div_le_div_iff₀ hu hd]
    nlinarith [Nat.cast_nonneg (α := ℝ) B]
  refine ⟨div_pos (sub_pos.mpr hp) hd, ?_⟩
  rw [sub_div]
  linarith only [h₁.trans h₂]

/-- At a 3-to-1 red majority the smooth extrapolation exceeds the exact
premium by more than 8.904 cents on every nonempty deck. -/
theorem three_red_gap {a : ℝ} (ha : IsContact a) (b : ℕ) :
    0.08904 < 2*(1-a^2) - (game (3*b) b - 2*b) := by
  linarith only [(cents ha).2, three_red_premium b]

end RedCard
