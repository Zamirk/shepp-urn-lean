import RedCard.Stopped

/-!
# The distribution at a forced draw horizon

The remaining k cards of a uniformly shuffled deck are a sample without
replacement. We describe their counts by falling factorials and verify
the one-draw recursion. At fixed k the expectation converges to the
corresponding binomial mixture as both initial counts grow together.
-/

noncomputable section
namespace RedCard
open Filter Finset
open scoped Topology

private def fall (n k : ℕ) : ℝ := n.descFactorial k

private theorem fall_pos {n k : ℕ} (h : k ≤ n) : 0 < fall n k := by
  unfold fall
  exact_mod_cast Nat.descFactorial_pos.mpr h

private theorem fall_zero {n k : ℕ} (h : n < k) : fall n k = 0 := by
  unfold fall
  exact_mod_cast Nat.descFactorial_eq_zero_iff_lt.mpr h

private theorem fall_succ (n k : ℕ) :
    ((n : ℝ) + 1 - k) * fall (n + 1) k = ((n : ℝ) + 1) * fall n k := by
  rcases le_or_gt k (n + 1) with hk | hk
  · have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.succ_descFactorial n k)
    rw [Nat.cast_mul, Nat.cast_sub hk, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
    exact h
  · rw [fall_zero hk, fall_zero (show n < k by omega), mul_zero, mul_zero]

private def cutWeight (k i r b : ℕ) : ℝ :=
  (k.choose i : ℝ) * fall r i * fall b (k - i) / fall (r + b) k

/-- Expected value of g on the deck remaining after drawing down to k cards.
Only states with k ≤ r + b are used. -/
def cut (g : ℕ → ℕ → ℝ) (k r b : ℕ) : ℝ :=
  ∑ i ∈ range (k + 1), cutWeight k i r b * g i (k - i)

theorem cut_eq (g : ℕ → ℕ → ℝ) (k r b : ℕ) (h : r + b = k) :
    cut g k r b = g r b := by
  subst k
  unfold cut
  rw [sum_eq_single_of_mem r (by rw [mem_range]; omega)]
  · have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right r b)
    rw [Nat.add_sub_cancel_left] at hc
    have hc' : ((r+b).choose r : ℝ) * (r.factorial : ℝ) * b.factorial =
        ((r + b).factorial : ℝ) := by exact_mod_cast hc
    unfold cutWeight fall
    rw [Nat.add_sub_cancel_left, Nat.descFactorial_self, Nat.descFactorial_self,
      Nat.descFactorial_self, hc', div_self (by positivity), one_mul]
  · intro i _ hi
    unfold cutWeight
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · simp [fall_zero (show b < r + b - i by omega)]
    · simp [fall_zero hgt]

theorem cut_red (g : ℕ → ℕ → ℝ) (k r : ℕ) (h : k ≤ r) :
    cut g k r 0 = g k 0 := by
  unfold cut
  rw [sum_eq_single_of_mem k (by simp)]
  · have h0 : fall 0 0 = 1 := by simp [fall]
    simp [cutWeight, h0, (fall_pos h).ne']
  · intro i hi hne
    rw [mem_range] at hi
    simp [cutWeight, fall_zero (show 0 < k - i by omega)]

theorem cut_black (g : ℕ → ℕ → ℝ) (k b : ℕ) (h : k ≤ b) :
    cut g k 0 b = g 0 k := by
  unfold cut
  rw [sum_eq_single_of_mem 0 (by simp)]
  · have h0 : fall 0 0 = 1 := by simp [fall]
    simp [cutWeight, h0, (fall_pos h).ne']
  · intro i _ hne
    simp [cutWeight, fall_zero (Nat.pos_of_ne_zero hne)]

private theorem change_denominator (t k y d e : ℝ) (hd : 0 < d) (he : 0 < e)
    (h : (t - k) * d = t * e) : t * (y / d) = (t - k) * y / e := by
  rw [← mul_div_assoc, div_eq_div_iff hd.ne' he.ne']
  linear_combination -y * h

private theorem cutWeight_step (k i r b : ℕ) (hi : i ≤ k) (h : k < r + 1 + (b + 1)) :
    ((r : ℝ) + b + 2) * cutWeight k i (r + 1) (b + 1) =
      ((r : ℝ) + 1) * cutWeight k i r (b + 1) +
      ((b : ℝ) + 1) * cutWeight k i (r + 1) b := by
  have ht := fall_succ (r + b + 1) k
  rw [show ((r + b + 1 : ℕ) : ℝ) + 1 = (r : ℝ) + b + 2 by push_cast; ring] at ht
  have hr := fall_succ r i
  have hb := fall_succ b (k - i)
  rw [Nat.cast_sub hi] at hb
  unfold cutWeight
  rw [show r + 1 + (b + 1) = r + b + 1 + 1 by omega,
      show r + 1 + b = r + b + 1 by omega, ← Nat.add_assoc r b 1,
      change_denominator _ _ _ _ _ (fall_pos (by omega)) (fall_pos (by omega)) ht,
      ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  congr 1
  linear_combination (k.choose i : ℝ) * fall (b + 1) (k - i) * hr +
    (k.choose i : ℝ) * fall (r + 1) i * hb

theorem cut_step (g : ℕ → ℕ → ℝ) (k r b : ℕ) (h : k < r + 1 + (b + 1)) :
    cut g k (r + 1) (b + 1) =
      drawAverage r b (cut g k r (b + 1)) (cut g k (r + 1) b) := by
  unfold cut drawAverage
  rw [eq_div_iff (by positivity), mul_comm, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  linear_combination g i (k - i) * cutWeight_step k i r b (by omega) h

private theorem scaled_fall_limit (R i : ℕ) (hR : 0 < R) :
    Tendsto (fun m : ℕ => fall (R * m) i / (m : ℝ) ^ i)
      atTop (𝓝 ((R : ℝ) ^ i)) := by
  induction i with
  | zero => simp [fall]
  | succ i ih =>
    have hi : Tendsto (fun m : ℕ => (R : ℝ) - i / (m : ℝ)) atTop (𝓝 (R : ℝ)) := by
      have h := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop i
      simpa only [sub_zero] using (tendsto_const_nhds (x := (R : ℝ))).sub h
    rw [pow_succ]
    apply (ih.mul hi).congr'
    filter_upwards [eventually_gt_atTop i] with m hm
    have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hle : i ≤ R * m := hm.le.trans (Nat.le_mul_of_pos_left _ hR)
    simp only [fall, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hle, pow_succ]
    field_simp

private theorem cutWeight_limit (k i R B : ℕ) (hi : i ≤ k) (hB : 0 < B) (hR : B < R) :
    Tendsto (fun m : ℕ => cutWeight k i (R * m) (B * m)) atTop
      (𝓝 ((k.choose i : ℝ) * (R : ℝ) ^ i * (B : ℝ) ^ (k - i) / ((R + B : ℝ) ^ k))) := by
  have hr := scaled_fall_limit R i (hB.trans hR)
  have hb := scaled_fall_limit B (k - i) hB
  have ht := scaled_fall_limit (R + B) k (by omega)
  rw [Nat.cast_add] at ht
  have hn := ((tendsto_const_nhds (x := (k.choose i : ℝ))).mul hr).mul hb
  apply (hn.div ht (by positivity)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hpow : (m : ℝ) ^ k = (m : ℝ) ^ i * (m : ℝ) ^ (k - i) := by
    rw [← pow_add, Nat.add_sub_of_le hi]
  unfold cutWeight
  rw [← Nat.add_mul]
  simp only [Pi.div_apply]
  rw [show (k.choose i : ℝ) * (fall (R * m) i / (m : ℝ) ^ i) *
      (fall (B * m) (k - i) / (m : ℝ) ^ (k - i)) =
      (k.choose i : ℝ) * fall (R * m) i * fall (B * m) (k - i) / (m : ℝ) ^ k by
      rw [hpow, mul_div_mul_comm, mul_div_assoc]]
  exact div_div_div_cancel_right₀ (by positivity) _ _

/-- The expected test function on k independent cards with red probability
R/(R+B) and black probability B/(R+B). -/
def independentCut (g : ℕ → ℕ → ℝ) (k R B : ℕ) : ℝ :=
  ∑ i ∈ range (k + 1), (k.choose i : ℝ) * (R : ℝ) ^ i * (B : ℝ) ^ (k - i) /
    ((R + B : ℝ) ^ k) * g i (k - i)

theorem cut_tendsto (g : ℕ → ℕ → ℝ) (k R B : ℕ) (hB : 0 < B) (hR : B < R) :
    Tendsto (fun m : ℕ => cut g k (R * m) (B * m)) atTop (𝓝 (independentCut g k R B)) := by
  unfold cut independentCut
  apply tendsto_finsetSum
  intro i hi
  rw [mem_range] at hi
  exact (cutWeight_limit k i R B (by omega) hB hR).mul tendsto_const_nhds

theorem cut_limit (g : ℕ → ℕ → ℝ) (k R B : ℕ) (hB : 0 < B) (hR : B < R) :
    ∃ v : ℝ, Tendsto (fun m : ℕ => cut g k (R * m) (B * m)) atTop (𝓝 v) :=
  ⟨independentCut g k R B, cut_tendsto g k R B hB hR⟩

end RedCard
