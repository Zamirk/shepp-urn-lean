import RedCard.Barrier
import RedCard.Stop

/-! A deterministic comparison principle for the error in the actual game. -/
noncomputable section
namespace RedCard
open Real

theorem D_step_max (l : ℝ) (r b : ℕ) :
    D l (r+1) (b+1) = max ((b:ℝ)-r-l*H (r+1) (b+1))
      (((r+1 : ℝ)* D l r (b+1) + (b+1 : ℝ)* D l (r+1) b)/(r+b+2 : ℝ)) := by
  unfold D
  rw [V, sub_eq_add_neg, max_add, H_harmonic]
  congr 1; ring

private theorem next_sqrt {t : ℝ} (ht : 16 < t) :
    3 < √(t-1) ∧ √t ≤ √(t-1)+1 := by
  have a := Real.sq_sqrt (by linarith : 0 ≤ t-1)
  have b := Real.sqrt_nonneg (t-1)
  have c := Real.sq_sqrt (by linarith : 0 ≤ t)
  constructor <;> nlinarith

/-- All estimates are statewise. No optional stopping hypotheses are needed. -/
theorem compare_game (a l : ℝ) (ha : 0 < a) (ha' : a < 1)
    (E : ℕ → ℕ → ℝ)
    (small : ∀ r b : ℕ, 1 ≤ (r+b:ℝ) → (r+b:ℝ) ≤ 16 →
      (b:ℝ)-r ≤ 3*√(r+b:ℝ) → |D l r b| ≤ E r b)
    (axis : ∀ r : ℕ, 16 < (r:ℝ) → |D l r 0| ≤ E r 0)
    (top : ∀ r b : ℕ, 16 < (r+b:ℝ) → (b:ℝ)-r ≤ 3*√(r+b:ℝ) →
      (b:ℝ)-r-l*H r b ≤ E r b)
    (bottom : ∀ r b : ℕ, 16 < (r+b:ℝ) → a*√(r+b:ℝ) ≤ (b:ℝ)-r →
      (b:ℝ)-r ≤ a*√(r+b:ℝ)+2 → l*H r b-((b:ℝ)-r) ≤ E r b)
    (step : ∀ r b : ℕ, (b:ℝ)-r ≤ 2*√(r+b+2:ℝ) →
      ((r+1 : ℝ)*E r (b+1) + (b+1 : ℝ)*E (r+1) b)/(r+b+2 : ℝ) ≤ E (r+1) (b+1))
    (r b : ℕ) (ht : 1 ≤ (r+b:ℝ)) :
    ((b:ℝ)-r ≤ 3*√(r+b:ℝ) → D l r b ≤ E r b) ∧
    ((b:ℝ)-r ≤ a*√(r+b:ℝ)+2 → -D l r b ≤ E r b) := by
  induction r generalizing b with
  | zero =>
    by_cases h : (0:ℕ) + (b:ℝ) ≤ 16
    · have hsmall := small 0 b ht h
      have hs := Real.one_le_sqrt.mpr ht
      constructor
      · exact fun hb => (le_abs_self _).trans (hsmall hb)
      · intro hb
        exact (neg_le_abs _).trans (hsmall (by nlinarith))
    · have hs : √(↑(0:ℕ) + (b:ℝ)) * 3 < (b:ℝ) := by
        have hb := Real.sq_sqrt (show (0:ℝ) ≤ ↑(0:ℕ)+(b:ℝ) by positivity)
        push_cast at *
        nlinarith
      have hs' := Real.one_le_sqrt.mpr ht
      constructor <;> intro hb <;> push_cast at * <;> nlinarith
  | succ r ih =>
    induction b with
    | zero =>
      have hh : |D l (r+1) 0| ≤ E (r+1) 0 := by
        rcases le_or_gt ((↑(r+1:ℕ):ℝ)+↑(0:ℕ)) 16 with h|h
        · exact small _ _ ht h (by rw [Nat.cast_zero, zero_sub]; exact le_trans (neg_nonpos.mpr (by positivity)) (by positivity))
        · exact axis _ (by simpa using h)
      exact ⟨fun _ => (le_abs_self _).trans hh, fun _ => (neg_le_abs _).trans hh⟩
    | succ b jh =>
      have hsm := small (r+1) (b+1) ht
      have htop := top (r+1) (b+1)
      have hbot := bottom (r+1) (b+1)
      have hstop := stop_high (r+1) (b+1)
      push_cast at ht hsm htop hbot hstop ⊢
      rw [show (r:ℝ)+1+(b+1)=r+b+2 by ring] at ht hsm htop hbot hstop ⊢
      rw [show (b:ℝ)+1-(r+1)=b-r by ring] at hsm htop hbot hstop ⊢
      have hs := Real.one_le_sqrt.mpr ht
      rcases le_or_gt ((r:ℝ)+b+2) 16 with h|h
      · constructor
        · exact fun hx => (le_abs_self _).trans (hsm h hx)
        · exact fun hx => (neg_le_abs _).trans (hsm h (by nlinarith))
      obtain ⟨h3,hsq⟩ := next_sqrt h
      have hi := ih (b+1) (by push_cast; linarith)
      have hj := jh (by push_cast; linarith)
      push_cast at hi hj
      rw [show (r:ℝ)+(b+1)=r+b+2-1 by ring] at hi
      rw [show (r:ℝ)+1+b=r+b+2-1 by ring] at hj
      have hp : (0:ℝ) < r+b+2 := by positivity
      have h1 : (0:ℝ) ≤ r+1 := by positivity
      have h2 : (0:ℝ) ≤ b+1 := by positivity
      constructor
      · intro hx
        have hh := htop h hx
        rcases le_or_gt (2*√((r:ℝ)+b+2)) ((b:ℝ)-r) with he|he
        · unfold D; rw [hstop he]; exact hh
        · rw [D_step_max]
          refine max_le hh (le_trans ?_ (step r b he.le))
          exact div_le_div_of_nonneg_right (add_le_add
            (mul_le_mul_of_nonneg_left (hi.1 (by linarith)) h1)
            (mul_le_mul_of_nonneg_left (hj.1 (by linarith)) h2)) hp.le
      · intro hx
        rcases le_or_gt (a*√((r:ℝ)+b+2)) ((b:ℝ)-r) with he|he
        · have hv := V_payoff (r+1) (b+1)
          push_cast at hv
          unfold D
          linarith [hbot h he hx]
        · rw [D_step_max]
          apply le_trans (neg_le_neg (le_max_right _ _))
          refine le_trans ?_ (step r b (by nlinarith))
          rw [← neg_div, neg_add, ← mul_neg, ← mul_neg]
          have haa := mul_le_mul_of_nonneg_left hsq ha.le
          exact div_le_div_of_nonneg_right (add_le_add
            (mul_le_mul_of_nonneg_left (hi.2 (by linarith)) h1)
            (mul_le_mul_of_nonneg_left (hj.2 (by linarith)) h2)) hp.le

end RedCard
