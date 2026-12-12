import RedCard.Mass

/-!
# A second-order expansion for the comparison function

Start with the Wallis bounds on the diagonal. Each new card contributes a
constant term and a correction of order one over the square root of n.
We track their coefficients through the two exact recurrences for H.
-/

noncomputable section
namespace RedCard
open Real

/-- Error bound for the balanced comparison function. -/
theorem H_approx (n : ℕ) (hn : 0 < n) :
    |H n n - Real.sqrt Real.pi * Real.sqrt n| ≤ 2 / Real.sqrt n := by
  have hp : (1 : ℝ) ≤ √π :=
    (Real.le_sqrt (by norm_num) pi_pos.le).mpr (by linarith [pi_gt_three])
  have hs : 0 < √n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have he : (√π * √n)^2 = π * n := by
    rw [mul_pow, Real.sq_sqrt pi_pos.le, Real.sq_sqrt (by positivity)]
  have hlo : 0 ≤ H n n - √π * √n := by
    nlinarith [(H_sq_bounds n).1, H_pos n n, mul_nonneg (sqrt_nonneg π) hs.le]
  rw [abs_of_nonneg hlo, le_div_iff₀ hs]
  calc
    _ ≤ (H n n - √π * √n) * (H n n + √π * √n) := by
      apply mul_le_mul_of_nonneg_left _ hlo
      exact le_add_of_nonneg_of_le (H_pos n n).le (le_mul_of_one_le_left hs.le hp)
    _ = (H n n)^2 - (√π * √n)^2 := by ring
    _ ≤ _ := by linarith [(H_sq_bounds n).2, pi_lt_four]

private def Expansion (f : ℕ → ℝ) (x c : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    |f n - H n n - x - √π * c / (4 * √n)| ≤ K / n

/-- The diagonal approximation and the expansion together give a bounded
error if we retain only the leading term. -/
private lemma coarse_profile (n : ℕ) (hn : 1 ≤ n) (v x c K : ℝ) (hK : 0 < K)
    (h : |v - H n n - x - √π * c / (4 * √n)| ≤ K / n) :
    |v - √π * √n| ≤ K + |x| + |√π * c| + 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : (1 : ℝ) ≤ √n :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have ha := h.trans (div_le_self hK.le hn')
  have hb := (H_approx n hn).trans (div_le_self (by norm_num) hs)
  have hc : |√π * c / (4 * √n)| ≤ |√π * c| := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 4 * √n)]
    exact div_le_self (abs_nonneg _) (by linarith)
  rw [abs_le] at ha hb hc ⊢
  constructor <;> linarith [le_abs_self x, neg_le_abs x]

/-- Dividing the coarse profile by the deck size gives an error of order
one over n. The fixed shift t is nonnegative. -/
private lemma divide_profile (n : ℕ) (hn : 1 ≤ n) (v t B : ℝ) (ht : 0 ≤ t)
    (h : |v - √π * √n| ≤ B) :
    |v / (2 * n + t) - √π / (2 * √n)| ≤ (B + |t * √π|) / n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : (1 : ℝ) ≤ √n :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have he : v / (2 * n + t) - √π / (2 * √n) =
      (v - √π * √n - t * √π / (2 * √n)) / (2 * n + t) := by
    field_simp
    linear_combination 2 * √π * Real.sq_sqrt (Nat.cast_nonneg n)
  have hh : |t * √π / (2 * √n)| ≤ |t * √π| := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * √n)]
    exact div_le_self (abs_nonneg _) (by linarith)
  rw [he, abs_div, abs_of_pos (by positivity : 0 < 2 * (n : ℝ) + t)]
  have hb : 0 ≤ B := (abs_nonneg _).trans h
  exact (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add h hh))
    (by positivity)).trans (div_le_div_of_nonneg_left (by positivity) (by linarith)
      (by linarith))

/-- One recurrence step, common to red and black cards. -/
private lemma expand_step (f g : ℕ → ℝ) (x c a t δ : ℝ) (ht : 0 ≤ t)
    (h : Expansion f x c)
    (hr : ∀ n : ℕ, g n = (1 + a / (2 * n + t)) * f n + δ) :
    Expansion g (x + δ) (c + 2 * a) := by
  obtain ⟨K,hK,N,hf⟩ := h
  let B := K + |x| + |√π * c| + 2
  refine ⟨K + |a| * (B + |t * √π|), by unfold B; positivity, max 1 N, ?_⟩
  intro n hn
  have hn' := (max_le_iff.mp hn).1
  have he := hf n (max_le_iff.mp hn).2
  have hv := coarse_profile n hn' (f n) x c K hK he
  have hg := divide_profile n hn' (f n) t B ht hv
  have ht' : |a * (f n / (2 * n + t) - √π / (2 * √n))| ≤
      |a| * ((B + |t * √π|) / n) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hg (abs_nonneg _)
  rw [hr, show (1 + a / (2 * n + t)) * f n + δ - H n n - (x + δ) -
      √π * (c + 2 * a) / (4 * √n) =
      (f n - H n n - x - √π * c / (4 * √n)) +
        a * (f n / (2 * n + t) - √π / (2 * √n)) by ring]
  exact (abs_add_le ..).trans ((add_le_add he ht').trans_eq (by ring))

private def Shifted (i j : ℕ) : Prop :=
  Expansion (fun n => H (n+i) (n+j)) ((j : ℝ)-i) (((j : ℝ)-i)^2 + (i : ℝ) + j)

private lemma add_red (i j : ℕ) (h : Shifted i j) : Shifted (i+1) j := by
  have he := expand_step (fun n => H (n+i) (n+j)) (fun n => H (n+(i+1)) (n+j))
    ((j : ℝ)-i) (((j : ℝ)-i)^2 + (i : ℝ) + j)
    ((i : ℝ)-j+1) ((i : ℝ)+j+1) (-1) (by positivity) h (by
      intro n
      rw [← Nat.add_assoc, H_add_red]
      push_cast
      field_simp
      ring)
  unfold Shifted
  convert he using 1 <;> push_cast <;> ring

private lemma add_black (i j : ℕ) (h : Shifted i j) : Shifted i (j+1) := by
  have he := expand_step (fun n => H (n+i) (n+j)) (fun n => H (n+i) (n+(j+1)))
    ((j : ℝ)-i) (((j : ℝ)-i)^2 + (i : ℝ) + j)
    ((j : ℝ)-i+1) ((i : ℝ)+j+1) 1 (by positivity) h (by
      intro n
      rw [← Nat.add_assoc, H.eq_2]
      push_cast
      field_simp
      ring)
  unfold Shifted
  convert he using 1 <;> push_cast <;> ring

/-- Uniform in n for any fixed nonnegative additions to the two colours. -/
theorem fixed_profile (i j : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |H (n+i) (n+j) - H n n - ((j : ℝ)-i) -
        (Real.sqrt Real.pi * (((j : ℝ)-i)^2 + (i : ℝ) + j)) / (4 * Real.sqrt n)| ≤ K / n := by
  change Shifted i j
  induction j with
  | zero =>
    induction i with
    | zero =>
      refine ⟨1,by norm_num,1,?_⟩
      intro n hn
      simp only [Nat.cast_zero, sub_self, zero_pow (by decide : 2 ≠ 0),
        add_zero, mul_zero, zero_div, abs_zero]
      positivity
    | succ i ih => exact add_red i 0 ih
  | succ j ih => exact add_black i j ih

end RedCard
