import RedCard.Gradient

/-!
# Perturbations by a fixed number of cards

Apply the estimate for a balanced deck on a translated set of counts.
Center the residual at the comparison deck before multiplying by the
binomial mass. The centered function vanishes there, so the two spatial
gradient estimates bound its values after adding either colour.
-/

noncomputable section
namespace RedCard
open Real

private lemma mass_average (r b : ℕ) :
    2 * mass (r+1) (b+1) = mass r (b+1) + mass (r+1) b := by
  have ha := mass_red r (b+1)
  have hb := mass_black (r+1) b
  push_cast at ha hb
  apply mul_left_cancel₀ (by positivity : (r + b + 2 : ℝ) ≠ 0)
  linear_combination ha + hb

/-- Adding one card retains at least half the previous binomial mass. -/
private lemma mass_offsets (n i j : ℕ) :
    mass n n ≤ 2 ^ (i + j) * mass (n+i) (n+j) := by
  have hred (r b : ℕ) : mass r b ≤ 2 * mass (r+1) b := by
    apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < r + 1)
    have h := mul_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b) (mass_pos r b).le
    linarith [mass_red r b]
  have hblack (r b : ℕ) : mass r b ≤ 2 * mass r (b+1) := by
    rw [mass_symm r b, mass_symm r (b+1)]
    exact hred b r
  induction j with
  | zero =>
    simp only [Nat.add_zero]
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, mul_assoc]
      exact ih.trans (mul_le_mul_of_nonneg_left (hred (n+i) n) (by positivity))
  | succ j ih =>
    rw [Nat.add_succ, pow_succ, mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left (hblack (n+i) (n+j)) (by positivity))

private lemma inverse_bound (n i j : ℕ) (hn : 0 < n) :
    1 ≤ (3 * √n * 2 ^ (i+j)) * mass (n+i) (n+j) := by
  rw [mul_assoc]
  calc
    (1 : ℝ) = H n n * mass n n := by rw [mul_comm, mass_diag]
    _ ≤ _ := mul_le_mul (H_diag_le n hn) (mass_offsets n i j)
      (mass_pos n n).le (by positivity)

/-- When the central value is zero, the spatial difference of the two
children is twice the value after adding a red card. -/
private lemma first_child (F : ℕ → ℕ → ℝ) (m : ℕ) (B : ℝ)
    (hm : 64 ≤ m) (hB : 0 ≤ B) (hz : F m m = 0)
    (hb : ∀ r b : ℕ, m ≤ r + b → |(b : ℝ) - r| ≤ √m / 2 + 2 → |F r b| ≤ B)
    (hh : ∀ r b : ℕ, m ≤ r + 1 + (b + 1) →
      |((b + 1 : ℕ) : ℝ) - ((r + 1 : ℕ) : ℝ)| ≤ √m / 2 + 2 →
      2 * F (r + 1) (b + 1) = F r (b + 1) + F (r + 1) b) :
    |F (m+1) m| ≤ 18 * B / √m := by
  have hg := counts_gradient F m B hm hB (fun r b h _ => hb r b h)
    (fun r b h _ => hh r b h)
  have he := hh m (m-1) (by omega) (by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
    push_cast
    rw [show (m : ℝ) - (m + 1) = -1 by ring, abs_neg, abs_one]
    linarith [Real.sqrt_nonneg (m : ℝ)])
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m), hz, zero_add] at he
  rw [hz, zero_sub, abs_neg, ← he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hg
  linarith [abs_nonneg (F (m+1) m)]

private lemma both_children (F : ℕ → ℕ → ℝ) (m : ℕ) (B : ℝ)
    (hm : 64 ≤ m) (hB : 0 ≤ B) (hz : F m m = 0)
    (hb : ∀ r b : ℕ, m ≤ r + b → |(b : ℝ) - r| ≤ √m / 2 + 2 → |F r b| ≤ B)
    (hh : ∀ r b : ℕ, m ≤ r + 1 + (b + 1) →
      |((b + 1 : ℕ) : ℝ) - ((r + 1 : ℕ) : ℝ)| ≤ √m / 2 + 2 →
      2 * F (r + 1) (b + 1) = F r (b + 1) + F (r + 1) b) :
    |F (m+1) m| ≤ 18 * B / √m ∧ |F m (m+1)| ≤ 18 * B / √m := by
  refine ⟨first_child F m B hm hB hz hb hh, ?_⟩
  apply first_child (fun r b => F b r) m B hm hB hz
  · intro r b h he
    rw [abs_sub_comm] at he
    exact hb b r (by omega) he
  · intro r b h he
    rw [abs_sub_comm] at he
    exact (hh b r (by omega) he).trans (add_comm _ _)

/-- The hypotheses are only needed on a central set of decks. -/
private structure Tube (l : ℝ) (n : ℕ) (M : ℝ) : Prop where
  bound : ∀ r b : ℕ, n ≤ r+b → |(b : ℝ) - r| ≤ √n / 2 + 2 → |D l r b| ≤ M
  cont : ∀ r b : ℕ, n ≤ r+b → |(b : ℝ) - r| ≤ √n / 2 + 2 → (b : ℝ) - r < V r b

private lemma translated_tube (n m i j : ℕ) (hm : m = n / 2)
    (hij : (8 * (i+j))^2 ≤ n) (r b : ℕ) (_ht : m ≤ r + b)
    (hy : |(b : ℝ) - r| ≤ √m / 2 + 2) :
    n ≤ (n-m+i+r) + (n-m+j+b) ∧
    |((n-m+j+b : ℕ) : ℝ) - ((n-m+i+r : ℕ) : ℝ)| ≤ √n / 2 + 2 := by
  refine ⟨by omega, ?_⟩
  have hi : 8 * ((i : ℝ)+j) ≤ √n := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    exact_mod_cast hij
  have hm' : 2 * (m : ℝ) ≤ n := by exact_mod_cast (show 2 * m ≤ n by omega)
  have hsm : √m ≤ 3 / 4 * √n := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith [Nat.cast_nonneg n (α := ℝ)]
  push_cast
  rw [abs_le] at hy ⊢
  constructor <;> linarith [Nat.cast_nonneg i (α := ℝ), Nat.cast_nonneg j (α := ℝ)]

private lemma unweight (n m i j : ℕ) (M d : ℝ)
    (hn : 128 ≤ n) (hm : m = n / 2) (hM : 0 ≤ M)
    (h : |mass (n+i) (n+j) * d| ≤ 18 * (2 / √n * (2 * M)) / √m) :
    |d| ≤ 432 * 2^(i+j) * M / √n := by
  have hn' : 0 < n := by omega
  have hm' : 0 < m := by omega
  have hsm : √n ≤ 2 * √m := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    norm_num
    exact_mod_cast (show n ≤ 4 * m by omega)
  rw [abs_mul, abs_of_pos (mass_pos _ _)] at h
  calc
    |d| ≤ (3 * √n * 2 ^ (i+j) * mass (n+i) (n+j)) * |d| :=
      le_mul_of_one_le_left (abs_nonneg _) (inverse_bound n i j hn')
    _ ≤ 3 * √n * 2 ^ (i+j) * (18 * (2 / √n * (2 * M)) / √m) := by
      rw [mul_assoc (3 * √n * 2 ^ (i+j))]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    _ = 216 * 2 ^ (i+j) * M / √m := by field_simp; ring
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      linarith only [mul_le_mul_of_nonneg_left hsm
        (by positivity : 0 ≤ 2 ^ (i+j) * M)]

private lemma next_estimate (l : ℝ) (n i j : ℕ) (M : ℝ) (hn : 128 ≤ n)
    (hij : (8 * (i+j))^2 ≤ n) (hM : 0 ≤ M) (h : Tube l n M) :
    |D l (n+(i+1)) (n+j) - D l (n+i) (n+j)| ≤ 432 * 2^(i+j+1) * M / √n ∧
    |D l (n+i) (n+(j+1)) - D l (n+i) (n+j)| ≤ 432 * 2^(i+j+1) * M / √n := by
  let m := n / 2
  let a := n-m+i
  let c := n-m+j
  have hm : 64 ≤ m := by unfold m; omega
  have ha : a + m = n+i := by unfold a m; omega
  have hc : c + m = n+j := by unfold c m; omega
  have tr (r b : ℕ) (ht : m ≤ r+b) (hy : |(b : ℝ)-r| ≤ √m / 2 + 2) :
      n ≤ (a+r)+(c+b) ∧ |((c+b : ℕ) : ℝ) - ((a+r : ℕ) : ℝ)| ≤ √n / 2 + 2 :=
    translated_tube n m i j rfl hij r b ht hy
  let d := D l (n+i) (n+j)
  have hd : |d| ≤ M := by
    have hex := tr m m (by omega) (by rw [sub_self, abs_zero]; positivity)
    rw [ha, hc] at hex
    exact h.bound _ _ hex.1 hex.2
  let F (r b : ℕ) := mass (a+r) (c+b) * (D l (a+r) (c+b) - d)
  let B : ℝ := 2 / √n * (2 * M)
  have g : |F (m+1) m| ≤ 18 * B / √m ∧ |F m (m+1)| ≤ 18 * B / √m := by
    refine both_children F m B hm (by unfold B; positivity) ?_ ?_ ?_
    · simp [F, ha, hc, d]
    · intro r b ht hy
      obtain ⟨ht', hy'⟩ := tr r b ht hy
      unfold F
      rw [abs_mul, abs_of_pos (mass_pos _ _)]
      have hb := h.bound _ _ ht' hy'
      have hdev := (abs_sub _ _).trans ((add_le_add hb hd).trans_eq (two_mul M).symm)
      exact mul_le_mul (mass_upper _ _ (by omega : 0 < n) ht') hdev
        (abs_nonneg _) (by positivity)
    · intro r b ht hy
      obtain ⟨ht', hy'⟩ := tr (r+1) (b+1) ht hy
      have hh := h.cont _ _ ht' hy'
      rw [← Nat.add_assoc, ← Nat.add_assoc] at hh
      have hcond : ((c+b : ℕ) : ℝ) - ((a+r : ℕ) : ℝ) < V (a+r+1) (c+b+1) := by
        push_cast at hh ⊢
        linarith
      unfold F
      simp only [← Nat.add_assoc]
      linear_combination mass_harmonic l (a+r) (c+b) hcond - d * mass_average (a+r) (c+b)
  simp only [F, Nat.add_succ, ha, hc] at g
  constructor
  · rw [show i+j+1 = (i+1)+j by omega]
    exact unweight n m (i+1) j M _ hn rfl hM g.1
  · exact unweight n m i (j+1) M _ hn rfl hM g.2

private def Controlled (l : ℝ) (i j : ℕ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ M : ℝ, 0 ≤ M → Tube l n M →
    |D l (n+i) (n+j) - D l n n| ≤ K * M / √n

private lemma advance (l : ℝ) (i j : ℕ) (h : Controlled l i j) :
    Controlled l (i+1) j ∧ Controlled l i (j+1) := by
  obtain ⟨K, hK, N, prev⟩ := h
  have step (u v : ℕ) (huv : (u = i+1 ∧ v = j) ∨ (u = i ∧ v = j+1)) :
      Controlled l u v := by
    refine ⟨K + 432 * 2^(i+j+1), by positivity, max N (max 128 ((8*(i+j))^2)), ?_⟩
    intro n hn M hM hT
    obtain ⟨hN,hmin,hij⟩ := (show N ≤ n ∧ 128 ≤ n ∧ (8*(i+j))^2 ≤ n by
      simpa only [max_le_iff] using hn)
    have he := next_estimate l n i j M hmin hij hM hT
    have hnext : |D l (n+u) (n+v) - D l (n+i) (n+j)| ≤ 432 * 2^(i+j+1) * M / √n := by
      rcases huv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact he.1
      · exact he.2
    exact (abs_sub_le _ (D l (n+i) (n+j)) _).trans
      ((add_le_add hnext (prev n hN M hM hT)).trans_eq (by ring))
  exact ⟨step _ _ (.inl ⟨rfl,rfl⟩), step _ _ (.inr ⟨rfl,rfl⟩)⟩

/-- Adding any fixed numbers of red and black cards reduces the scale of the
residual difference by a factor of the square root of the original count.
The hypotheses are a uniform error bound and strict continuation in a tube. -/
theorem fixed_gradient (l : ℝ) (i j : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ M : ℝ, 0 ≤ M →
      (∀ r b : ℕ, n ≤ r+b → |(b : ℝ)-r| ≤ Real.sqrt n / 2 + 2 → |D l r b| ≤ M) →
      (∀ r b : ℕ, n ≤ r+b → |(b : ℝ)-r| ≤ Real.sqrt n / 2 + 2 → (b : ℝ)-r < V r b) →
      |D l (n+i) (n+j) - D l n n| ≤ K * M / Real.sqrt n := by
  have h : Controlled l i j := by
    induction j with
    | zero =>
      induction i with
      | zero =>
        refine ⟨1, by norm_num, 1, ?_⟩
        intro n hn M hM _
        rw [Nat.add_zero, sub_self, abs_zero]
        positivity
      | succ i ih => exact (advance l i 0 ih).1
    | succ j ih => exact (advance l i j ih).2
  obtain ⟨K,hK,N,he⟩ := h
  exact ⟨K,hK,N,fun n hn M hM hb hc => he n hn M hM ⟨hb,hc⟩⟩

end RedCard
