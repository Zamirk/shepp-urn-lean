import RedCard.Base

/-! A pointwise comparison of the squared payoff with the second
martingale, in terms of the same error that controls the first moment. -/
namespace RedCard

/-- At each possible stop the quadratic gap controls both factors of
the difference of squares. Here s is the square root of the remaining
deck size, and w is the fourth root of a bound on the initial size. -/
theorem variance_algebra {a K w s x h : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hk : 1 ≤ K) (hw : 1 ≤ w) (hs : 0 ≤ s) (hs' : s ≤ 2*w^2)
    (hx : 0 ≤ x) (hx' : x ≤ 4*s) (hr : 1 ≤ K + (1-a^2)*h - x)
    (hd : (x-a*s)^2 ≤ K*s*(K + (1-a^2)*h - x)) :
    |x^2 - (a^2*(1-a^2))*(s^2+x*h)| ≤ (100*K*w^3)*(K + (1-a^2)*h - x) := by
  let T := K + (1-a^2)*h - x
  have ht : 1 ≤ T := hr
  have ht0 : 0 < T := by linarith only [ht]
  have hk0 : 0 < K := by linarith only [hk]
  have hw0 : 0 < w := by linarith only [hw]
  have hkt : K ≤ K*T := le_mul_of_one_le_right hk0.le ht
  have htk : T ≤ K*T := le_mul_of_one_le_left ht0.le hk
  have hR : |T-K| ≤ K*T :=
    abs_le.mpr ⟨by linarith only [hkt, ht], by linarith only [htk, hk]⟩
  have hgap : |x-a*s| ≤ 2*K*w*T := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    have h1 : 1 ≤ K*T := hk.trans hkt
    have h2 : K*T ≤ 2*(K*T)^2 := by nlinarith only [h1]
    calc
      (x-a*s)^2 ≤ K*s*T := hd
      _ ≤ K*(2*w^2)*T := by gcongr
      _ = 2*w^2*(K*T) := by ring
      _ ≤ 2*w^2*(2*(K*T)^2) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (2*K*w*T)^2 := by ring
  have hsum : x+a*s ≤ 10*w^2 := by
    linarith only [hx', hs', mul_le_mul_of_nonneg_right ha'.le hs]
  have hxw : x ≤ 8*w^3 := by
    nlinarith only [hx', hs', le_mul_of_one_le_right (sq_nonneg w) hw]
  have haa : a^2 ≤ 1 := by nlinarith only [ha, ha']
  have hl : 0 ≤ 1-a^2 := sub_nonneg.mpr haa
  have hl' : 1-a^2 ≤ 1 := sub_le_self _ (sq_nonneg _)
  have hfirst : |(1-a^2) * (x-a*s) * (x+a*s)| ≤ 1 * (2*K*w*T) * (10*w^2) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hl, abs_of_nonneg (show 0 ≤ x+a*s by positivity)]
    exact mul_le_mul (mul_le_mul hl' hgap (abs_nonneg _) zero_le_one) hsum
      (by positivity) (by positivity)
  have hsecond : |a^2 * x * (T-K)| ≤ 1 * (8*w^3) * (K*T) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg hx]
    exact mul_le_mul (mul_le_mul haa hxw hx zero_le_one) hR
      (abs_nonneg _) (by positivity)
  calc
    _ = |(1-a^2) * (x-a*s) * (x+a*s) - a^2 * x * (T-K)| := by
      unfold T
      congr 1
      ring
    _ ≤ |(1-a^2) * (x-a*s) * (x+a*s)| + |a^2 * x * (T-K)| := abs_sub _ _
    _ ≤ 1 * (2*K*w*T) * (10*w^2) + 1 * (8*w^3) * (K*T) := add_le_add hfirst hsecond
    _ = 28 * (K*w^3*T) := by ring
    _ ≤ 100 * (K*w^3*T) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = (100*K*w^3)*T := by ring

end RedCard
