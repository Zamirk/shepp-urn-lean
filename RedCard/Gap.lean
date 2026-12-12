import RedCard.Normal
import Mathlib.Analysis.Real.Pi.Bounds
import RedCard.Grid

/-! Strict separation of the normal curve from the payoff in the central
region implies that it is optimal to continue for large decks there. -/
namespace RedCard
open Real Set

/-- The contact point lies strictly beyond the central region. -/
theorem IsContact.large {a : ℝ} (ha : IsContact a) : 3/5 < a := by
  have ha0 := ha.1
  have ha1 := ha.2.1
  have hi : 0 ≤ ∫ y in (0 : ℝ)..a, Real.exp (-(y ^ 2) / 2) :=
    intervalIntegral.integral_nonneg ha0.le (fun _ _ => (Real.exp_pos _).le)
  have hs : 1 ≤ √(π / 2) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith [Real.pi_gt_three])
  have hm : 1 ≤ mills a := by
    unfold mills
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr (by positivity))
      (hs.trans (le_add_of_nonneg_right hi))
  have hl : 0 < 1-a^2 := by nlinarith
  have hh := le_mul_of_one_le_right hl.le hm
  rw [ha.2.2] at hh
  by_contra! h
  nlinarith

/-- Any interior zero of the gap must also have zero derivative, which forces
the normalized surplus to equal the contact point. -/
theorem IsContact.strictGap {a : ℝ} (ha : IsContact a) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℝ, 0 ≤ z → z ≤ 3/5 → c ≤ (1-a^2)*mills z - z := by
  let f (z : ℝ) := (1-a^2)*mills z - z
  have hc : Continuous f := (continuous_const.mul continuous_mills).sub continuous_id
  obtain ⟨z, hz, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (show (0:ℝ) ≤ 3/5 by norm_num)) hc.continuousOn
  refine ⟨f z, ?_, fun y hy hy' => hmin ⟨hy, hy'⟩⟩
  have ha0 := ha.1
  have ha1 := ha.2.1
  have hl : 0 < 1-a^2 := by nlinarith
  obtain ⟨hz0,hz1⟩ := hz
  rcases hz0.eq_or_lt with h | h
  · subst z
    simp only [f, mills_zero, sub_zero]
    positivity
  have hn : 0 ≤ f z := sub_nonneg.mpr (ha.majorizes hz0)
  by_contra! hle
  have he := le_antisymm hle hn
  have hm : IsMinOn f (Ici 0) z := by
    intro w hw
    rw [he]
    exact sub_nonneg.mpr (ha.majorizes hw)
  have hd : HasDerivAt f ((1-a^2) * (1 + z * mills z) - 1) z :=
    ((hasDerivAt_mills z).const_mul (1 - a ^ 2)).sub (hasDerivAt_id' z)
  have hd0 := (hm.isLocalMin (Ici_mem_nhds h)).hasDerivAt_eq_zero hd
  have heq : z^2 = a^2 := by
    unfold f at he
    linear_combination hd0 - z * he
  have hza := (sq_le_sq₀ ha0.le hz0).mp heq.ge
  linarith [ha.large]

/-- A fixed bound on the error cannot close a gap that grows with the
square root of deck size. The central region therefore lies strictly
inside the continuation region once the deck is large enough. -/
theorem strict_tube {a : ℝ} (ha : IsContact a) (B : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ r b : ℕ, n ≤ r+b →
      |(b:ℝ)-r| ≤ Real.sqrt n/2+2 → |D (1-a^2) r b| ≤ B → (b:ℝ)-r < V r b := by
  obtain ⟨C, hC, grid⟩ := grid_bound
  obtain ⟨c, hc, hgap⟩ := ha.strictGap
  let L := max 20 ((B+C+1)/c)
  have hl : 20 ≤ L := le_max_left _ _
  obtain ⟨N, hN⟩ := exists_nat_gt (L^2)
  refine ⟨N, ?_⟩
  intro n hn r b hrb hx hD
  rcases le_or_gt r b with h | h
  case inr =>
    exact lt_of_lt_of_le (sub_neg.mpr (Nat.cast_lt.mpr h)) (V_nonneg _ _)
  let s := √(r+b : ℝ)
  let x := (b:ℝ) - r
  have hn0 : 1 ≤ n := (Nat.cast_pos (α := ℝ)).mp
    ((sq_nonneg L).trans_lt (hN.trans_le (Nat.cast_le.mpr hn)))
  have hns : √(n:ℝ) ≤ s := Real.sqrt_le_sqrt (by exact_mod_cast hrb)
  have hls : L ≤ s := le_trans
    ((Real.le_sqrt (by linarith) (by positivity)).mpr (hN.le.trans (Nat.cast_le.mpr hn))) hns
  have hs : 0 < s := by linarith
  have hsB : B + C + 1 ≤ s * c :=
    (div_le_iff₀ hc).mp ((le_max_right _ _).trans hls)
  have hx0 : 0 ≤ x := sub_nonneg.mpr (Nat.cast_le.mpr h)
  have hxs : x ≤ √(n:ℝ)/2 + 2 := (le_abs_self _).trans hx
  have hgs := mul_le_mul_of_nonneg_left
    (hgap (x/s) (by positivity) ((div_le_iff₀ hs).mpr (by linarith))) hs.le
  rw [mul_sub, mul_div_cancel₀ _ hs.ne'] at hgs
  have hg : |H r b - s * mills (x/s)| ≤ C / s :=
    (grid r b (hn0.trans hrb) h (show x ≤ 4 * s by linarith)).1
  have hg' := (abs_le.mp (hg.trans (div_le_self (by linarith) (by linarith)))).1
  have ha0 := ha.1
  have ha1 := ha.2.1
  have hl0 : 0 ≤ 1 - a^2 := by nlinarith
  have hC0 : 0 ≤ C := by linarith
  have hD' : -B ≤ V r b - (1-a^2) * H r b := (abs_le.mp hD).1
  change x < V r b
  nlinarith only [hD', hgs, hsB, mul_le_mul_of_nonneg_left hg' hl0,
    mul_nonneg hC0 (sq_nonneg a)]

end RedCard
