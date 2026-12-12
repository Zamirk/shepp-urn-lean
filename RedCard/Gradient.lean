import RedCard.Reflection
import RedCard.Mass

/-!
# Comparing the residuals of the two decks

Multiplication by the binomial mass turns the deck recurrence into fair-walk
averaging. After the reflection estimate, a one-step calculation removes
the mass and compares the two initial decks.
-/

noncomputable section
namespace RedCard
open Real

/-- Write a function of red and black counts in coordinates given by remaining
time and black surplus. On the other parity, use zero. -/
private def toStrip (F : ℕ → ℕ → ℝ) (t : ℕ) (y : ℤ) : ℝ :=
  if ((t : ℤ) + y) % 2 = 0 then
    F (((t : ℤ) - y).toNat / 2) (((t : ℤ) + y).toNat / 2)
  else 0

private lemma toStrip_eq (F : ℕ → ℕ → ℝ) (t : ℕ) (y : ℤ) (r b : ℕ)
    (ht : r + b = t) (hy : (b : ℤ) - r = y) : toStrip F t y = F r b := by
  unfold toStrip
  rw [if_pos (by omega)]
  congr 1 <;> omega

/-- Every lattice point needed to compare surpluses zero and minus two lies in
the tube of the assumed estimates. If the parity matches, both colours occur. -/
private lemma in_tube {n s : ℕ} {y : ℤ} (hn : 64 ≤ n) (hs : s ≤ 2 * n / 2)
    (hy : |(y : ℝ) - ((-2 : ℤ) + 1 : ℝ)| ≤ √((2 * n : ℕ) : ℝ) / 4) :
    n ≤ 2 * n - s ∧ |(y : ℝ)| ≤ √n / 2 + 2 ∧ -(n : ℤ) < y ∧ y < n := by
  have hn' : (64 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq : √((2 * n : ℕ) : ℝ) ≤ 2 * √n := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    push_cast
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  have hy' : |(y : ℝ)| ≤ √n / 2 + 2 := by
    rw [abs_le] at hy ⊢
    norm_num at hy hsq
    constructor <;> linarith
  have hsn : √n ≤ (n : ℝ) := Real.sqrt_le_self_iff.mpr (.inr (by linarith))
  have hy'' : |(y : ℝ)| < n := by linarith
  rw [abs_lt] at hy''
  exact ⟨by omega, hy', by exact_mod_cast hy''.1, by exact_mod_cast hy''.2⟩

private lemma counts {n s : ℕ} {y : ℤ} (hs : n ≤ 2 * n - s)
    (hlo : -(n : ℤ) < y) (hhi : y < n) (hp : ((↑(2 * n - s) : ℤ) + y) % 2 = 0) :
    ∃ r b : ℕ, r + 1 + (b + 1) = 2 * n - s ∧
      ((b + 1 : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ) = y := by
  let t : ℤ := ↑(2 * n - s)
  refine ⟨(t - y).toNat / 2 - 1, (t + y).toNat / 2 - 1, ?_, ?_⟩ <;> unfold t <;> omega

/-- Transfer the strip estimate to any function of deck counts satisfying
fair-walk averaging on the tube. -/
theorem counts_gradient (F : ℕ → ℕ → ℝ) (n : ℕ) (B : ℝ)
    (hn : 64 ≤ n) (hB : 0 ≤ B)
    (hb : ∀ r b : ℕ, n ≤ r + b → r + b ≤ 2 * n + 1 →
      |(b : ℝ) - r| ≤ √n / 2 + 2 → |F r b| ≤ B)
    (hh : ∀ r b : ℕ, n ≤ r + 1 + (b + 1) → r + 1 + (b + 1) ≤ 2 * n + 1 →
      |((b + 1 : ℕ) : ℝ) - ((r + 1 : ℕ) : ℝ)| ≤ √n / 2 + 2 →
      2 * F (r + 1) (b + 1) = F r (b + 1) + F (r + 1) b) :
    |F n n - F (n + 1) (n - 1)| ≤ 18 * B / √n := by
  have grad : |toStrip F (2 * n) (-2 + 2) - toStrip F (2 * n) (-2)| ≤
      18 * B / √((2 * n : ℕ) : ℝ) := by
    apply heat_gradient (toStrip F) (2 * n) (-2) B (by omega) hB
    · intro s y hs hy
      obtain ⟨ht, htube, hlo, hhi⟩ := in_tube hn hs hy
      by_cases hp : ((↑(2 * n - s) : ℤ) + y) % 2 = 0
      · obtain ⟨r,b,hrb,hyb⟩ := counts ht hlo hhi hp
        rw [toStrip_eq F _ _ _ _ hrb hyb]
        apply hb _ _ (by omega) (by omega)
        rw [← hyb] at htube
        simpa only [Int.cast_sub, Int.cast_natCast] using htube
      · simpa only [toStrip, if_neg hp, abs_zero] using hB
    · intro s y hs hy
      obtain ⟨ht, htube, hlo, hhi⟩ := in_tube hn hs.le hy.le
      by_cases hp : ((↑(2 * n - s) : ℤ) + y) % 2 = 0
      · obtain ⟨r,b,hrb,hyb⟩ := counts ht hlo hhi hp
        rw [toStrip_eq F _ _ _ _ hrb hyb,
          toStrip_eq F _ _ (r+1) b (by omega) (by omega),
          toStrip_eq F _ _ r (b+1) (by omega) (by omega), add_comm (F (r+1) b)]
        apply hh _ _ (by omega) (by omega)
        rw [← hyb] at htube
        simpa only [Int.cast_sub, Int.cast_natCast] using htube
      · have hm : ((↑(2 * n - s - 1) : ℤ) + (y - 1)) % 2 ≠ 0 := by omega
        have hp' : ((↑(2 * n - s - 1) : ℤ) + (y + 1)) % 2 ≠ 0 := by omega
        simp only [toStrip, if_neg hp, if_neg hm, if_neg hp', mul_zero, add_zero]
  rw [toStrip_eq F _ _ n n (by omega) (by omega),
    toStrip_eq F _ _ (n + 1) (n - 1) (by omega) (by omega)] at grad
  exact grad.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega))))

private lemma gradient_arith (n : ℕ) (M : ℝ) (hn : 64 ≤ n) (hM : 0 ≤ M) :
    M + ((n : ℝ) + 1) * (3 * √n) * (18 * (2 / √n * M) / √n) ≤
      (2 * (n : ℝ) + 1) * (110 * M / √n) := by
  have hn' : (64 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : √n ≤ (n : ℝ) := Real.sqrt_le_self_iff.mpr (.inr (by linarith))
  have hs' : 0 < √n := Real.sqrt_pos.mpr (by linarith)
  calc
    _ = ((√n + ((n : ℝ) + 1) * 108) * M) / √n := by field_simp; ring
    _ ≤ (((2 * (n : ℝ) + 1) * 110) * M) / √n := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hM) hs'.le
    _ = _ := by ring

/-- Exact conversion of a spatial difference to the change caused by adding
one red card. The residual must satisfy the continuation equation at the
larger deck. -/
private lemma D_step (l : ℝ) (n : ℕ) (hn : 0 < n)
    (hc : (n : ℝ) - ((n + 1 : ℕ) : ℝ) < V (n + 1) n) :
    (2 * (n : ℝ) + 1) * (D l (n+1) n - D l n n) =
      D l n n - ((n : ℝ) + 1) * H n n *
        (mass n n * D l n n - mass (n+1) (n-1) * D l (n+1) (n-1)) := by
  have h := mass_harmonic l n (n-1) (by
    rw [Nat.sub_add_cancel hn, Nat.cast_sub hn, Nat.cast_one]
    push_cast at hc
    linarith)
  rw [Nat.sub_add_cancel hn] at h
  linear_combination ((n : ℝ)+1) * H n n * h -
    2 * H n n * D l (n+1) n * mass_near n +
    (2 * ((n : ℝ)+1) * D l n n - (2 * (n : ℝ)+1) * D l (n+1) n) * mass_diag n

/-- If the comparison error is at most M and drawing is strictly optimal
throughout the tube, the change in this error caused by a single extra
red card is at most 110 M divided by the square root of n. -/
theorem D_gradient (l : ℝ) (n : ℕ) (M : ℝ) (hn : 64 ≤ n) (hM : 0 ≤ M)
    (hb : ∀ r b : ℕ, n ≤ r + b → r + b ≤ 2 * n + 1 →
      |(b : ℝ) - r| ≤ √n / 2 + 2 → |D l r b| ≤ M)
    (hc : ∀ r b : ℕ, n ≤ r + b → r + b ≤ 2 * n + 1 →
      |(b : ℝ) - r| ≤ √n / 2 + 2 → (b : ℝ) - r < V r b) :
    |D l (n+1) n - D l n n| ≤ 110 * M / √n := by
  have hn' : 0 < n := by omega
  have g : |mass n n * D l n n - mass (n+1) (n-1) * D l (n+1) (n-1)| ≤
      18 * (2 / √n * M) / √n := by
    apply counts_gradient (fun r b => mass r b * D l r b) n (2 / √n * M) hn (by positivity)
    · intro r b ht ht' hy
      rw [abs_mul, abs_of_pos (mass_pos r b)]
      exact mul_le_mul (mass_upper r b hn' ht) (hb r b ht ht' hy)
        (abs_nonneg _) (by positivity)
    · intro r b ht ht' hy
      apply mass_harmonic
      have h := hc _ _ ht ht' hy
      push_cast at h
      linarith
  have hc' := hc (n+1) n (by omega) (by omega) (by
    push_cast
    rw [show (n : ℝ) - (n + 1) = -1 by ring, abs_neg, abs_one]
    linarith [Real.sqrt_nonneg (n : ℝ)])
  have hdiag := hb n n (by omega) (by omega) (by rw [sub_self, abs_zero]; positivity)
  have he := D_step l n hn' hc'
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * (n : ℝ) + 1)
  conv_lhs =>
    rw [← abs_of_pos (by positivity : 0 < 2 * (n : ℝ) + 1), ← abs_mul, he]
  exact (abs_sub ..).trans ((add_le_add hdiag (by
    rw [abs_mul, abs_of_pos (mul_pos (by positivity : 0 < (n : ℝ) + 1) (H_pos n n))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (H_diag_le n hn') (by positivity))
      g (abs_nonneg _) (by positivity))).trans (gradient_arith n M hn hM))

end RedCard
