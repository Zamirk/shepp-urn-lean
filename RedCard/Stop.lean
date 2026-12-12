import RedCard.Game

/-! A quadratic bound for the value at any state. Above the stated
threshold a draw cannot pay for the possible gain at the next state. -/
noncomputable section
namespace RedCard
open Real

/-- Here s is the square root of the number of cards remaining. -/
private def Q (s x : ℝ) := s + x ^ 2 / (4 * s)

private lemma Q_gap {s : ℝ} (hs : 0 < s) (x : ℝ) :
    Q s x - x = (2 * s - x) ^ 2 / (4 * s) := by
  unfold Q
  field_simp
  ring

private lemma Q_ge {s : ℝ} (hs : 0 < s) (x : ℝ) : x ≤ Q s x := by
  rw [← sub_nonneg, Q_gap hs]
  positivity

/-- At each step we bound the value by the full quadratic and prove it equals
the immediate payoff above the threshold. -/
private lemma step_bound (r b t x a s u v : ℝ)
    (hr : 0 ≤ r) (hb : 0 ≤ b) (ht : 2 ≤ t) (ht' : r + b = t) (hx : b - r = x)
    (ha : a ^ 2 = t) (hs : s ^ 2 = t - 1) (ha0 : 0 ≤ a) (hs0 : 0 ≤ s)
    (hu : u ≤ Q s (x + 1) ∧ (2 * s ≤ x + 1 → u = x + 1))
    (hv : v ≤ Q s (x - 1) ∧ (2 * s ≤ x - 1 → v = x - 1)) :
    max x ((r * u + b * v) / t) ≤ Q a x ∧
      (2 * a ≤ x → max x ((r * u + b * v) / t) = x) := by
  have ht0 : 0 < t := by linarith
  have hs1 : 1 ≤ s := by nlinarith
  have hsa : s ≤ a := by nlinarith
  have has : a ≤ 2 * s := by nlinarith
  have hsp : 0 < s := by linarith
  have hap : 0 < a := by linarith
  constructor
  · -- The second moment of the new surplus is (1 - 2/t)x² + 1.
    refine max_le (Q_ge hap x) ?_
    have hconst : s + 1 / (4 * s) ≤ a := by
      rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
      nlinarith only [ha, hs, mul_le_mul_of_nonneg_left
        (show a + s ≤ 4 * s by linarith) (sub_nonneg.mpr hsa)]
    have hcoef : (t - 2) * a ≤ t * s := by
      calc
        (t - 2) * a ≤ (t - 1) * a := by linarith
        _ = s ^ 2 * a := by rw [hs]
        _ ≤ a ^ 2 * s := by nlinarith only [mul_le_mul_of_nonneg_left hsa
                                            (show 0 ≤ s * a by positivity)]
        _ = t * s := by rw [ha]
    have hquad : (t - 2) * x ^ 2 / (4 * s * t) ≤ x ^ 2 / (4 * a) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right hcoef (sq_nonneg x)]
    calc
      (r * u + b * v) / t ≤ (r * Q s (x + 1) + b * Q s (x - 1)) / t :=
        div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hu.1 hr)
          (mul_le_mul_of_nonneg_left hv.1 hb)) ht0.le
      _ = s + 1 / (4 * s) + (t - 2) * x ^ 2 / (4 * s * t) := by
        subst t x
        unfold Q
        field_simp
        ring
      _ ≤ Q a x := add_le_add hconst hquad
  · -- A red draw stays above the threshold. A black draw may miss it by at most one.
    intro h
    apply max_eq_left
    have hu' := hu.2 (by linarith)
    have hv' : v ≤ x - 1 + 1 / (4 * s) := by
      rcases le_total (2 * s) (x - 1) with hi | lo
      · rw [hv.2 hi]
        exact le_add_of_nonneg_right (by positivity)
      · refine hv.1.trans ?_
        rw [← sub_le_iff_le_add', Q_gap hsp]
        apply div_le_div_of_nonneg_right _ (by positivity)
        have h1 : 2 * s - (x - 1) ≤ 1 := by linarith
        nlinarith [sub_nonneg.mpr lo]
    have hc : b * (1 / (4 * s)) ≤ x := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      have tb : b ≤ a ^ 2 := by linarith
      nlinarith only [tb, mul_le_mul_of_nonneg_left has ha0,
        mul_le_mul_of_nonneg_right h hs0, mul_nonneg ha0 hs0]
    rw [hu', div_le_iff₀ ht0]
    have hid : x * (r + b) = x * t := by rw [ht']
    nlinarith only [hid, hx, hc, mul_le_mul_of_nonneg_left hv' hb]

private theorem V_bound (r b : ℕ) :
    V r b ≤ Q (√(r+b : ℝ)) ((b:ℝ) - r) ∧
      (2 * √(r+b : ℝ) ≤ (b:ℝ) - r → V r b = (b:ℝ) - r) := by
  induction r generalizing b with
  | zero =>
    cases b with
    | zero => simp [V, Q]
    | succ b =>
      simp only [V, Nat.cast_zero, sub_zero, zero_add]
      exact ⟨Q_ge (by positivity) _, fun _ => trivial⟩
  | succ r ih =>
    induction b with
    | zero =>
      simp only [V, Nat.cast_zero, zero_sub, add_zero]
      constructor
      · unfold Q
        positivity
      · intro h
        have hpos : 0 < ((r+1 : ℕ) : ℝ) := by positivity
        linarith [Real.sqrt_nonneg ((r+1 : ℕ) : ℝ)]
    | succ b jh =>
      have h := ih (b+1)
      rw [V]
      push_cast at h jh ⊢
      rw [show (r:ℝ) + (b+1) = r+b+1 by ring,
          show (b:ℝ) + 1 - r = (b:ℝ) - r + 1 by ring] at h
      rw [show (r:ℝ) + 1 + b = r+b+1 by ring,
          show (b:ℝ) - (r+1) = (b:ℝ) - r - 1 by ring] at jh
      rw [show (r:ℝ) + 1 + (b+1) = r+b+2 by ring,
          show (b:ℝ) + 1 - (r+1) = (b:ℝ) - r by ring]
      exact step_bound (r+1) (b+1) (r+b+2) ((b:ℝ)-r)
        (√(r+b+2 : ℝ)) (√(r+b+1 : ℝ)) _ _
        (by positivity) (by positivity) (le_add_of_nonneg_left (by positivity))
        (by ring) (by ring)
        (Real.sq_sqrt (by positivity)) (by rw [Real.sq_sqrt (by positivity)]; ring)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) h jh

/-- It is optimal to stop when the black surplus reaches twice the square root
of the number of cards left in the deck. -/
theorem stop_high (r b : ℕ) (h : 2 * Real.sqrt (r+b : ℝ) ≤ (b:ℝ) - r) :
    V r b = (b:ℝ) - r := (V_bound r b).2 h

end RedCard
