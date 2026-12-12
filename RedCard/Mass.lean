import RedCard.Game
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace RedCard
open Real

def mass (r b : ℕ) : ℝ := ((r+b).choose b : ℝ) / 2^(r+b)

theorem mass_pos (r b : ℕ) : 0 < mass r b := by
  have := Nat.choose_pos (show b ≤ r + b by omega)
  unfold mass
  positivity

theorem mass_symm (r b : ℕ) : mass r b = mass b r := by
  unfold mass
  rw [Nat.add_comm b r, Nat.choose_symm_add (a:=r) (b:=b)]

theorem mass_red (r b : ℕ) : 2 * (r+1 : ℝ) * mass (r+1) b =
    (r+b+1 : ℝ) * mass r b := by
  have k := Nat.choose_mul_succ_eq (r+b) b
  rw [show r+b+1-b=r+1 by omega] at k
  have h : ((r+b).choose b : ℝ) * (r+b+1) =
      ((r+b+1).choose b : ℝ) * (r+1) := by exact_mod_cast k
  unfold mass
  rw [show r+1+b=r+b+1 by omega, pow_succ]
  field_simp
  linarith

theorem mass_black (r b : ℕ) : 2 * (b+1 : ℝ) * mass r (b+1) =
    (r+b+1 : ℝ) * mass r b := by
  rw [mass_symm r (b+1), mass_symm r b, add_comm (r:ℝ) b, mass_red]

theorem mass_near (n : ℕ) : ((n : ℝ)+1) * mass (n+1) n = (n+1/2 : ℝ) * mass n n := by
  linarith [mass_red n n]

theorem mass_diag (n : ℕ) : mass n n * H n n = 1 := by
  induction n with
  | zero => norm_num [mass]
  | succ n ih =>
    have ha := mass_black (n+1) n
    push_cast at ha
    have hg : mass (n+1) (n+1) = mass (n+1) n := by
      apply mul_left_cancel₀ (show (2 * ((n:ℝ)+1)) ≠ 0 by positivity)
      linarith
    rw [hg, H_diag]
    field_simp
    linear_combination 2 * H n n * mass_near n + (2*(n:ℝ)+1) * ih

theorem mass_harmonic (l : ℝ) (r b : ℕ) (h : (b : ℝ) - r < V (r+1) (b+1)) :
    2 * (mass (r+1) (b+1) * D l (r+1) (b+1)) =
    mass r (b+1) * D l r (b+1) + mass (r+1) b * D l (r+1) b := by
  have ha := mass_red r (b+1)
  have hb := mass_black (r+1) b
  push_cast at ha hb
  rw [D_harmonic l r b h]
  field_simp
  linear_combination D l r (b+1) * ha + D l (r+1) b * hb

theorem H_wallis (n : ℕ) : (H n n)^2 = (2 * n + 1) * Wallis.W n := by
  induction n with
  | zero => simp [Wallis.W]
  | succ n ih =>
    rw [H_diag, mul_pow, ih, Wallis.W_succ]
    push_cast
    field_simp
    ring

theorem H_sq_bounds (n : ℕ) :
    π * n ≤ (H n n)^2 ∧ (H n n)^2 ≤ π * n + π / 2 := by
  rw [H_wallis]
  constructor
  · have h := mul_le_mul_of_nonneg_left (Wallis.le_W n) (show (0:ℝ) ≤ 2*n+1 by positivity)
    apply le_trans _ h
    field_simp
    nlinarith
  · have h := mul_le_mul_of_nonneg_left (Wallis.W_le n) (show (0:ℝ) ≤ 2*n+1 by positivity)
    linarith

theorem H_diag_le (n : ℕ) (hn : 0 < n) : H n n ≤ 3 * Real.sqrt n := by
  have hx : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 ≤ Real.sqrt n := by positivity
  have h : (H n n)^2 ≤ (3 * Real.sqrt n)^2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    nlinarith [(H_sq_bounds n).2, pi_lt_four, mul_le_mul_of_nonneg_right pi_lt_four.le (Nat.cast_nonneg n)]
  nlinarith

theorem mass_peak (r b : ℕ) : mass r b ≤ mass ((r+b)/2) ((r+b)/2) := by
  let k := (r+b)/2
  have h : mass r b ≤ mass (r+b-k) k := by
    unfold mass
    rw [Nat.sub_add_cancel (show k ≤ r+b by unfold k; omega)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.choose_le_middle b (r+b)) (by positivity)
  apply le_trans h
  rcases show r+b-k=k ∨ r+b-k=k+1 by unfold k; omega with h1|h1
  · rw [h1]
  · rw [h1]
    change mass (k+1) k ≤ mass k k
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < k+1 by positivity)
    rw [mass_near]
    exact mul_le_mul_of_nonneg_right (by linarith) (mass_pos k k).le

theorem mass_upper (r b : ℕ) {n : ℕ} (hn : 0 < n) (ht : n ≤ r+b) :
    mass r b ≤ 2 / Real.sqrt n := by
  apply (mass_peak r b).trans
  let k := (r+b)/2
  change mass k k ≤ _
  rw [le_div_iff₀ (by positivity)]
  have hs : Real.sqrt n ≤ 2 * H k k := by
    rcases Nat.eq_zero_or_pos k with h|h
    · have h' : n=1 := by unfold k at h; omega
      rw [h,h']; norm_num
    have hn' : (n:ℝ) ≤ 2*k + 1 := by exact_mod_cast (show n ≤ 2*k+1 by unfold k; omega)
    have hk : (1:ℝ) ≤ k := by exact_mod_cast h
    apply Real.sqrt_le_iff.mpr
    refine ⟨by have := H_pos k k; positivity, ?_⟩
    nlinarith [(H_sq_bounds k).1, pi_gt_three]
  nlinarith [mul_le_mul_of_nonneg_left hs (mass_pos k k).le, mass_diag k]

end RedCard
