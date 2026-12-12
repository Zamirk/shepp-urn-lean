import RedCard.Grid
import RedCard.Stop
import RedCard.Control

/-!
# Boundary estimates for the comparison argument

An overshoot of at most two cards turns the quadratic contact bound into
an error of order one over the square root of the remaining deck size.
-/

namespace RedCard
open Real

private theorem contact_window {a s x : ℝ} (ha : IsContact a)
    (hs : 0 < s) (hx : 0 ≤ x) (hx' : x ≤ 3 * s)
    (hl : a * s ≤ x) (hu : x ≤ a * s + 2) :
    (1 - a ^ 2) * (s * mills (x / s)) - x ≤ 16 * Real.exp (9 / 2) / s := by
  have he := ha.quadratic (z := x / s) (by positivity) ((div_le_iff₀ hs).mpr hx')
  have hw : (x / s - a) ^ 2 ≤ (2 / s) ^ 2 := by
    have hh : 0 ≤ x / s - a := sub_nonneg.mpr ((le_div_iff₀ hs).mpr hl)
    have hh' : x / s - a ≤ 2 / s := by
      field_simp
      linarith
    exact pow_le_pow_left₀ hh hh' _
  calc
    _ = s * ((1 - a ^ 2) * mills (x / s) - x / s) := by field_simp
    _ ≤ s * (4 * Real.exp (9 / 2) * (2 / s) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hs.le
      exact he.trans (mul_le_mul_of_nonneg_left hw (by positivity))
    _ = _ := by field_simp; ring

/-- A common constant controls the comparison function, the payoff gap, and
the opposite gap within two cards of the contact point. -/
theorem boundary_data {a : ℝ} (ha : IsContact a) :
    ∃ C : ℝ, 3 ≤ C ∧ ∀ r b : ℕ, 1 ≤ (r + b : ℝ) →
      (b : ℝ) - r ≤ 3 * Real.sqrt (r + b : ℝ) →
      H r b ≤ C * Real.sqrt (r + b : ℝ) ∧
      ((b : ℝ) - r - (1 - a ^ 2) * H r b ≤ C / Real.sqrt (r + b : ℝ)) ∧
      (a * Real.sqrt (r + b : ℝ) ≤ (b : ℝ) - r →
        (b : ℝ) - r ≤ a * Real.sqrt (r + b : ℝ) + 2 →
        (1 - a ^ 2) * H r b - ((b : ℝ) - r) ≤ C / Real.sqrt (r + b : ℝ)) := by
  obtain ⟨B, hB, hg⟩ := grid_bound
  let C := B + 16 * Real.exp (9 / 2) + 3
  have hC : 3 ≤ C := by unfold C; linarith [Real.exp_pos (9 / 2)]
  have hCB : B ≤ C := by unfold C; linarith [Real.exp_pos (9 / 2)]
  have ha0 := ha.1
  have ha1 := ha.2.1
  have hl : 0 < 1 - a ^ 2 := by nlinarith
  refine ⟨C, hC, ?_⟩
  intro r b ht hx
  let s := Real.sqrt (r + b : ℝ)
  let x := (b : ℝ) - r
  have hs : 0 < s := lt_of_lt_of_le zero_lt_one (Real.one_le_sqrt.mpr ht)
  change x ≤ 3 * s at hx
  change H r b ≤ C * s ∧ x - (1 - a ^ 2) * H r b ≤ C / s ∧
    (a * s ≤ x → x ≤ a * s + 2 → (1 - a ^ 2) * H r b - x ≤ C / s)
  rcases le_total b r with h | h
  · have hn : x ≤ 0 := sub_nonpos.mpr (by exact_mod_cast h)
    refine ⟨(H_neg_upper r b h ht).trans (mul_le_mul_of_nonneg_right hC hs.le), ?_, ?_⟩
    · have hpos := mul_pos hl (H_pos r b)
      have hC0 : 0 < C := by linarith
      exact le_trans (by linarith : x - (1 - a ^ 2) * H r b ≤ 0) (by positivity)
    · intro hax
      exact False.elim ((not_lt_of_ge hn) ((mul_pos ha0 hs).trans_le hax))
  have hx0 : 0 ≤ x := sub_nonneg.mpr (by exact_mod_cast h)
  have hx4 : x ≤ 4 * s := by linarith
  obtain ⟨he, hu⟩ := hg r b (by exact_mod_cast ht) h hx4
  have hgap : |(1 - a ^ 2) * H r b - (1 - a ^ 2) * (s * mills (x / s))| ≤ B / s := by
    rw [← mul_sub, abs_mul, abs_of_pos hl]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by nlinarith [sq_nonneg a])).trans he
  obtain ⟨hlo, hhi⟩ := abs_le.mp hgap
  refine ⟨hu.trans (mul_le_mul_of_nonneg_right hCB hs.le), ?_, ?_⟩
  · have hm := mul_le_mul_of_nonneg_right (ha.majorizes (z := x / s) (by positivity)) hs.le
    rw [div_mul_cancel₀ _ hs.ne'] at hm
    apply le_trans _ (div_le_div_of_nonneg_right hCB hs.le)
    linarith
  · intro hm hn
    have hw := contact_window ha hs hx0 hx hm hn
    have hsum : B / s + 16 * Real.exp (9 / 2) / s ≤ C / s := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by unfold C; linarith) hs.le
    linarith

/-- Uniform allowance for the finitely many starting states of the induction. -/
theorem small_constant {l : ℝ} :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ r b : ℕ, 1 ≤ (r + b : ℝ) → (r + b : ℝ) ≤ 16 →
      |D l r b| ≤ K / Real.sqrt (r + b : ℝ) := by
  let f (p : ℕ × ℕ) := |D l p.1 p.2| * Real.sqrt (p.1 + p.2 : ℝ)
  have hs := Set.finite_Iic (16 : ℕ)
  obtain ⟨K, hK⟩ := ((hs.prod hs).image f).bddAbove
  refine ⟨max 1 K, le_max_left _ _, ?_⟩
  intro r b ht ht'
  have hn : r + b ≤ 16 := by exact_mod_cast ht'
  have hsqrt : 0 < Real.sqrt (r + b : ℝ) := Real.sqrt_pos.mpr (by linarith)
  rw [le_div_iff₀ hsqrt]
  apply le_max_of_le_right
  have hm : (r, b) ∈ Set.Iic (16 : ℕ) ×ˢ Set.Iic (16 : ℕ) := by
    simp only [Set.mem_prod, Set.mem_Iic]
    omega
  exact hK (Set.mem_image_of_mem f hm)

end RedCard
