import RedCard.Mass
noncomputable section
namespace RedCard
open Real

theorem H_red_le (r b : ℕ) : H (r+1) b ≤ H r b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [H.eq_2, H.eq_2 r b]
    have := H_pos (r+1) b
    gcongr
    linarith

theorem H_neg_upper (r b : ℕ) (h : b ≤ r) (ht : 1 ≤ (r+b:ℝ)) :
    H r b ≤ 3 * √(r+b : ℝ) := by
  have hh : H r b ≤ H b b := by
    clear ht
    induction r, h using Nat.le_induction with
    | base => exact le_rfl
    | succ r _ ih =>
      exact (H_red_le _ _).trans ih
  apply hh.trans
  rcases Nat.eq_zero_or_pos b with e|e
  · subst b
    rw [H_zero]
    have : 1 ≤ √((r:ℝ)+↑(0:ℕ)) := Real.one_le_sqrt.mpr ht
    linarith
  · exact (H_diag_le b e).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by simp)) (by norm_num))

theorem H_lower_red (r b : ℕ) (h : b ≤ r) :
    H b b + (b:ℝ) - r ≤ H r b := by
  induction r, h using Nat.le_induction with
  | base => linarith
  | succ r h ih =>
    have h' : (b:ℝ) ≤ r := by exact_mod_cast h
    have hu : 1 ≤ 2*((r:ℝ)+1)/(r+b+1) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have := mul_le_mul_of_nonneg_right hu (H_pos r b).le
    rw [H_add_red]
    push_cast
    linarith

theorem H_lower_black (r b : ℕ) (h : r ≤ b) :
    H r r + (b:ℝ) - r ≤ H r b := by
  induction b, h using Nat.le_induction with
  | base => linarith
  | succ b h ih =>
    have h' : (r:ℝ) ≤ b := by exact_mod_cast h
    have hu : 1 ≤ 2*((b:ℝ)+1)/(r+b+1) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have := mul_le_mul_of_nonneg_right hu (H_pos r b).le
    rw [H.eq_2]
    push_cast
    linarith

theorem H_lower_central (r b : ℕ) (t x : ℝ) (et : t = r+b) (ex : x = (b:ℝ)-r)
    (ht : 1 ≤ t) (hx : -(√t)/4 ≤ x) : √t/4 ≤ H r b := by
  have hs : √t ≤ t := Real.sqrt_le_self_iff.mpr (.inr ht)
  have he := Real.sq_sqrt (by linarith : 0 ≤ t)
  have hs' := Real.sqrt_nonneg t
  have hd (k : ℕ) (hk : t/4 ≤ k) : √t/2 ≤ H k k := by
    have hp := H_pos k k
    have hi := (H_sq_bounds k).1
    nlinarith [mul_le_mul_of_nonneg_right pi_gt_three.le (Nat.cast_nonneg k)]
  rcases le_total b r with h|h
  · linarith [hd b (by linarith), H_lower_red r b h]
  · have hh := H_lower_black r b h
    have hh' : (r:ℝ) ≤ b := by exact_mod_cast h
    by_cases h' : t/4 ≤ r
    · linarith [hd r h']
    · linarith [H_pos r r]

/-- Algebra behind the supersolution. The term in H controls the centre.
The linear term controls states far to the negative side. -/
theorem drift_scalar {s x y A e c q : ℝ} (hs : 0 < s) (hy : 0 ≤ y)
    (hc : 1/2 ≤ c) (hc' : c ≤ 3/4) (hq : q ≤ 2*e)
    (he : A*e ≤ 1/1024) (hA : 0 ≤ A) (hx : x ≤ 2*s)
    (hl : -s/4 ≤ x → s/4 ≤ y) :
    A*s*q ≤ c*y + (c-1)*x/16 := by
  have h1 := mul_le_mul_of_nonneg_left hq (mul_nonneg hA hs.le)
  have h2 := mul_le_mul_of_nonneg_right he hs.le
  have h3 := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr (show c ≤ 1 by linarith))
  have h4 := mul_le_mul_of_nonneg_right hc hy
  by_cases hn : -s/4 ≤ x
  · nlinarith [mul_le_mul_of_nonneg_right hc hs.le, hl hn]
  · have hn' : 0 ≤ -x := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hc' hn']

end RedCard
