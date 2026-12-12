import RedCard.Mass
import RedCard.Trapezoid

/-!
# Uniform approximation on the central spatial grid

Write s for the square root of the total deck size and x for the black
surplus. The induction moves from x to x + 2 at fixed s. It pays for
the local consistency error using the positive inhomogeneous term of
the exact recurrence. This first gives a relative bound, which we then
convert into an absolute error bound.
-/

noncomputable section
namespace RedCard
open Real

private def profile (s x : ℝ) : ℝ := s * mills (x / s)

/-- Wallis controls both parities, by using the next diagonal when x = 1. -/
private theorem centre_wall (n : ℕ) {s x : ℝ} (hs : 1 ≤ s) (hx : 0 ≤ x)
    (hx' : x ≤ 1) (ht : s ^ 2 = 2 * n - x) :
    s ≤ H n n ∧ s * |H n n - s * √(π / 2)| ≤ π := by
  have hs0 : 0 < s := by linarith
  have hH := H_pos n n
  have hm : s ≤ s * √(π / 2) := by
    have hu : 1 ≤ √(π / 2) :=
      (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith [pi_gt_three])
    exact le_mul_of_one_le_right hs0.le hu
  have hsq : (s * √(π / 2)) ^ 2 = (2 * n - x) * (π / 2) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ht]
  obtain ⟨hl, hu⟩ := H_sq_bounds n
  have hl' : s * √(π / 2) ≤ H n n := by
    apply (sq_le_sq₀ (by positivity) hH.le).mp
    rw [hsq]
    nlinarith [mul_nonneg hx pi_pos.le]
  refine ⟨hm.trans hl', ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hl')]
  calc
    _ ≤ (H n n + s * √(π / 2)) * (H n n - s * √(π / 2)) :=
      mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hl')
    _ ≤ π := by
      rw [← sq_sub_sq, hsq]
      nlinarith [mul_le_mul_of_nonneg_right hx' pi_pos.le]

private theorem centre_relative (n : ℕ) {L K s x : ℝ} (hL : 0 < L)
    (hlin : ∀ z : ℝ, 0 ≤ z → z ≤ 1 → |mills z - (√(π / 2) + z)| ≤ L * z ^ 2)
    (hK : π + L ≤ K) (hs : 1 ≤ s) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (ht : s ^ 2 = 2 * n - x) :
    s ^ 2 * |H n n + x - profile s x| ≤ K * (H n n + x) := by
  have hs0 : 0 < s := by linarith
  have hK0 : 0 < K := by linarith [pi_pos]
  obtain ⟨hw, he⟩ := centre_wall n hs hx hx' ht
  have hm := hlin (x / s) (by positivity) ((div_le_iff₀ hs0).mpr (by linarith))
  have hr : s * |s * (mills (x / s) - (√(π / 2) + x / s))| ≤ L := by
    rw [abs_mul, abs_of_pos hs0]
    calc
      _ ≤ s * (s * (L * (x / s) ^ 2)) := by gcongr
      _ = L * x ^ 2 := by field_simp
      _ ≤ L := mul_le_of_le_one_right hL.le (by nlinarith)
  have hgap : s * |H n n + x - profile s x| ≤ K := by
    rw [show H n n + x - profile s x =
      (H n n - s * √(π / 2)) - s * (mills (x / s) - (√(π / 2) + x / s)) by
        unfold profile
        field_simp
        ring]
    apply (mul_le_mul_of_nonneg_left (abs_sub _ _) hs0.le).trans
    rw [mul_add]
    linarith
  rw [sq, mul_assoc]
  calc
    _ ≤ s * K := by gcongr
    _ = K * s := mul_comm _ _
    _ ≤ K * (H n n + x) := mul_le_mul_of_nonneg_left (by linarith) hK0.le

private def Consistent (C : ℝ) : Prop :=
  ∀ z h : ℝ, 0 ≤ z → 0 < h → z + h ≤ 4 →
    |mills (z + h) - mills z - h / 2 * (z * mills (z + h) + (z + h) * mills z)
      - h - h ^ 3 / 4| ≤ C * h ^ 3

private theorem profile_residual {C s x : ℝ} (hc : Consistent C)
    (hs : 0 < s) (hx : 0 ≤ x) (hx' : x + 2 ≤ 4 * s) :
    |(s ^ 2 - x) * profile s (x + 2) - (s ^ 2 + x + 2) * profile s x -
      2 * (s ^ 2 + 1)| ≤ 8 * C := by
  have hz : x / s + 2 / s ≤ 4 := by
    rw [← add_div, div_le_iff₀ hs]
    exact hx'
  have hb := hc (x / s) (2 / s) (by positivity) (by positivity) hz
  have h := mul_le_mul_of_nonneg_left hb (show 0 ≤ s ^ 3 by positivity)
  rw [← add_div, ← abs_of_pos (pow_pos hs 3), ← abs_mul] at h
  convert! h using 1
  · congr 1
    unfold profile
    field_simp
    ring
  · rw [abs_of_pos (pow_pos hs 3)]
    field_simp
    ring

private theorem exact_step (i j : ℕ) {s x : ℝ}
    (ht : s ^ 2 = (i : ℝ) + j + 1) (hx : x = (j : ℝ) - i - 1) :
    (s ^ 2 - x) * H i (j + 1) = (s ^ 2 + x + 2) * H (i + 1) j + 2 * (s ^ 2 + 1) := by
  rw [H_add_red, H.eq_2, ht, hx]
  field_simp
  ring

private theorem relative_step {K C s x u v : ℝ}
    (hC : 4 * C ≤ K) (hK : 0 ≤ K) (hc : Consistent C)
    (hs : 0 < s) (hx : 0 ≤ x) (hx' : x + 2 ≤ 4 * s) (ha : x < s ^ 2)
    (he : (s ^ 2 - x) * v = (s ^ 2 + x + 2) * u + 2 * (s ^ 2 + 1))
    (hu : s ^ 2 * |u - profile s x| ≤ K * u) :
    s ^ 2 * |v - profile s (x + 2)| ≤ K * v := by
  have hp := profile_residual hc hs hx hx'
  have ha' := sub_pos.mpr ha
  have hb : 0 < s ^ 2 + x + 2 := by positivity
  have hlocal : (s ^ 2 - x) * |v - profile s (x + 2)| ≤
      (s ^ 2 + x + 2) * |u - profile s x| + 8 * C := by
    rw [← abs_of_pos ha', ← abs_mul, show (s ^ 2 - x) * (v - profile s (x + 2)) =
      (s ^ 2 + x + 2) * (u - profile s x) -
        ((s ^ 2 - x) * profile s (x + 2) - (s ^ 2 + x + 2) * profile s x -
          2 * (s ^ 2 + 1)) by linear_combination he]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_pos hb]
    exact add_le_add le_rfl hp
  apply le_of_mul_le_mul_left _ ha'
  calc
    _ = s ^ 2 * ((s ^ 2 - x) * |v - profile s (x + 2)|) := by ring
    _ ≤ s ^ 2 * ((s ^ 2 + x + 2) * |u - profile s x| + 8 * C) :=
      mul_le_mul_of_nonneg_left hlocal (sq_nonneg _)
    _ ≤ (s ^ 2 - x) * (K * v) := by
      linear_combination (s ^ 2 + x + 2) * hu + 2 * s ^ 2 * hC + 2 * hK - K * he

private theorem odd_centre (n : ℕ) : H n (n + 1) = H (n + 1) (n + 1) + 1 := by
  rw [H_diag, H.eq_2]
  field_simp
  ring

private theorem relative_bound :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (r b : ℕ) (s : ℝ),
      1 ≤ s → s ^ 2 = (r : ℝ) + b → r ≤ b → (b : ℝ) - r ≤ 4 * s →
      s ^ 2 * |H r b - profile s ((b : ℝ) - r)| ≤ K * H r b := by
  obtain ⟨C, hC, hc⟩ := mills_step
  obtain ⟨L, hL, hl⟩ := mills_linear
  let K := 4 * C + π + L + 1
  have hK : 1 ≤ K := by unfold K; linarith [pi_pos]
  have hKc : 4 * C ≤ K := by unfold K; linarith [pi_pos]
  have hKl : π + L ≤ K := by unfold K; linarith
  refine ⟨K, hK, ?_⟩
  intro r b s hs ht hr hx
  induction b generalizing r with
  | zero =>
    have : r = 0 := by omega
    subst r
    simp only [Nat.cast_zero, add_zero] at ht
    nlinarith
  | succ b ih =>
    rcases hr.eq_or_lt with he | he
    · subst r
      rw [sub_self]
      have h := centre_relative (b + 1) hL hl hKl hs (le_refl 0) zero_le_one
        (by linarith)
      simpa only [add_zero] using h
    rcases (Nat.le_of_lt_succ he).eq_or_lt with he' | he'
    · subst r
      rw [odd_centre, show ((b + 1 : ℕ) : ℝ) - b = 1 by push_cast; ring]
      exact centre_relative (b + 1) hL hl hKl hs zero_le_one (le_refl 1)
        (by push_cast at ht ⊢; linarith)
    let x := (b : ℝ) - r - 1
    have hbr : (r : ℝ) + 1 ≤ b := by exact_mod_cast he'
    have hsub : ((b + 1 : ℕ) : ℝ) - r = x + 2 := by unfold x; push_cast; ring
    rw [hsub] at hx ⊢
    have hprev : (b : ℝ) - (r + 1 : ℕ) = x := by unfold x; push_cast; ring
    have hu := ih (r + 1) (by push_cast at ht ⊢; linarith) he'
      (by rw [hprev]; linarith)
    rw [hprev] at hu
    have ht' : s ^ 2 = (r : ℝ) + b + 1 := by push_cast at ht; linarith
    have hx₀ : 0 ≤ x := by unfold x; linarith
    have ha : x < s ^ 2 := by unfold x; linarith [Nat.cast_nonneg (α := ℝ) r]
    exact relative_step hKc (by linarith) hc (by linarith) hx₀ hx ha
      (exact_step r b ht' rfl) hu

/-- A coarse bound, used only for the finitely many small totals. -/
private theorem H_crude (r b : ℕ) : H r b ≤ 3 ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h : 2 * (b + 1 : ℝ) / (r + b + 1 : ℝ) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) r]
    have h' : (1 : ℝ) ≤ 3 ^ b := one_le_pow₀ (by norm_num)
    rw [H.eq_2, pow_succ]
    linarith [mul_le_mul_of_nonneg_right h (H_pos r b).le]

private theorem H_large {K M s x u : ℝ}
    (hM : ∀ z : ℝ, 0 ≤ z → z ≤ 4 → |mills z| ≤ M)
    (hs : 1 ≤ s) (hu : 0 < u) (hx : 0 ≤ x) (hx' : x ≤ 4 * s)
    (hk : 2 * K ≤ s ^ 2) (he : s ^ 2 * |u - profile s x| ≤ K * u) :
    u ≤ 2 * M * s := by
  have hs0 : 0 < s := by linarith
  have hm := (le_abs_self _).trans (hM (x / s) (by positivity) ((div_le_iff₀ hs0).mpr hx'))
  have hg : profile s x ≤ M * s := by
    unfold profile
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left hm hs0.le
  have hh := (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)).trans he
  apply le_of_mul_le_mul_left _ (pow_pos hs0 2)
  linear_combination 2 * hh + u * hk + 2 * s ^ 2 * hg

/-- Uniform error and size estimates on the nonnegative central strip. -/
theorem grid_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ r b : ℕ, 1 ≤ r + b → r ≤ b →
      (b : ℝ) - r ≤ 4 * Real.sqrt (r + b : ℝ) →
      |H r b - Real.sqrt (r + b : ℝ) * mills (((b : ℝ) - r) / Real.sqrt (r + b : ℝ))| ≤
        C / Real.sqrt (r + b : ℝ) ∧ H r b ≤ C * Real.sqrt (r + b : ℝ) := by
  obtain ⟨K, hK, hrel⟩ := relative_bound
  obtain ⟨M, hM, hm⟩ := mills_bounded
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * K)
  let B : ℝ := max (2 * M) (3 ^ N)
  have hB : 1 ≤ B := le_max_of_le_right (one_le_pow₀ (by norm_num))
  have hKB : B ≤ K * B := le_mul_of_one_le_left (by linarith) hK
  refine ⟨K * B, hB.trans hKB, ?_⟩
  intro r b ht hr hx
  let s := Real.sqrt (r + b : ℝ)
  have ht' : (1 : ℝ) ≤ r + (b : ℝ) := by exact_mod_cast ht
  have hs : 1 ≤ s := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by simpa)
  have hs0 : 0 < s := by linarith
  have hs' : s ^ 2 = (r : ℝ) + b := Real.sq_sqrt (by positivity)
  have he := hrel r b s hs hs' hr hx
  have hu : H r b ≤ B * s := by
    rcases le_or_gt (2 * K) (s ^ 2) with hk | hk
    · have hbr : (r : ℝ) ≤ b := by exact_mod_cast hr
      have h := H_large hm hs (H_pos r b) (sub_nonneg.mpr hbr) hx hk he
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs0.le)
    · have hb : b ≤ N := by
        have h : (b : ℝ) ≤ N := by linarith [Nat.cast_nonneg (α := ℝ) r]
        exact_mod_cast h
      have hpow : (3 : ℝ) ^ b ≤ 3 ^ N := pow_le_pow_right₀ (by norm_num) hb
      exact ((H_crude r b).trans (hpow.trans (le_max_right _ _))).trans
        (le_mul_of_one_le_right (by linarith) hs)
  refine ⟨?_, hu.trans (mul_le_mul_of_nonneg_right hKB hs0.le)⟩
  change |H r b - profile s ((b : ℝ) - r)| ≤ K * B / s
  rw [le_div_iff₀ hs0]
  apply le_of_mul_le_mul_left _ hs0
  have hK0 : 0 ≤ K := by linarith
  linear_combination he + K * hu

end RedCard
