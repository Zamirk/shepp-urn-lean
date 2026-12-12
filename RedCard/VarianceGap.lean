import RedCard.Grid
import RedCard.Normal

/-!
# Quadratic separation at a stopping state

Subtract a small quadratic from the Gaussian-weighted gap. Its derivative
still has the sign of the distance from the contact point. The grid estimate
then transfers the lower bound to the comparison function on a finite deck.
-/

noncomputable section
namespace RedCard
open Real

private def curvature (a : ℝ) : ℝ := a * exp (-8) / 2

private def adjusted (a z : ℝ) : ℝ :=
  ((1 - a ^ 2) * mills z - z) * exp (-(z ^ 2) / 2) - curvature a * (z - a) ^ 2

private lemma adjusted_derivative (a z : ℝ) :
    HasDerivAt (adjusted a)
      ((z - a) * ((z + a) * exp (-(z ^ 2) / 2) - a * exp (-8))) z := by
  have he : HasDerivAt (fun x : ℝ => exp (-(x ^ 2) / 2))
      (exp (-(z ^ 2) / 2) * -z) z := by
    convert! ((((hasDerivAt_id' z).pow 2).neg).div_const 2).exp using 1
    simp only [Pi.pow_apply, Pi.neg_apply]
    ring
  have hg := ((hasDerivAt_mills z).const_mul (1 - a ^ 2)).sub (hasDerivAt_id' z)
  have hc := (((hasDerivAt_id' z).sub_const a).pow 2).const_mul (curvature a)
  convert! (hg.mul he).sub hc using 1
  simp only [Pi.sub_apply, curvature]
  ring

private lemma adjusted_nonneg {a z : ℝ} (ha : IsContact a) (hz : 0 ≤ z) (hz' : z ≤ 4) :
    0 ≤ adjusted a z := by
  let d (u : ℝ) := (u - a) * ((u + a) * exp (-(u ^ 2) / 2) - a * exp (-8))
  have hc : Continuous (adjusted a) :=
    continuous_iff_continuousAt.mpr fun u => (adjusted_derivative a u).continuousAt
  have he : adjusted a a = 0 := by simp [adjusted, ha.2.2]
  have ha0 := ha.1
  have ha1 := ha.2.1
  have hs (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 4) :
      0 ≤ (u + a) * exp (-(u ^ 2) / 2) - a * exp (-8) := by
    have hu2 : (-8 : ℝ) ≤ -(u ^ 2) / 2 := by nlinarith
    exact sub_nonneg.mpr (mul_le_mul (le_add_of_nonneg_left hu)
      (Real.exp_le_exp.mpr hu2) (exp_pos _).le (by positivity))
  rcases lt_trichotomy a z with h | h | h
  · obtain ⟨u, hu, hm⟩ := exists_hasDerivAt_eq_slope (adjusted a) d h hc.continuousOn
      (fun u _ => adjusted_derivative a u)
    rw [he, sub_zero, eq_div_iff (sub_ne_zero.mpr h.ne')] at hm
    have hd : 0 ≤ d u :=
      mul_nonneg (sub_nonneg.mpr hu.1.le) (hs u (ha0.trans hu.1).le (hu.2.le.trans hz'))
    rw [← hm]
    exact mul_nonneg hd (sub_nonneg.mpr h.le)
  · subst z
    exact he.ge
  · obtain ⟨u, hu, hm⟩ := exists_hasDerivAt_eq_slope (adjusted a) d h hc.continuousOn
      (fun u _ => adjusted_derivative a u)
    rw [he, eq_div_iff (sub_ne_zero.mpr h.ne')] at hm
    have hd : d u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu.2.le)
      (hs u (hz.trans hu.1.le) (by linarith [hu.2]))
    linarith [mul_nonpos_of_nonpos_of_nonneg hd (sub_nonneg.mpr h.le)]

/-- The gap dominates an explicit positive quadratic throughout the interval
containing the scaled payoff at every nonempty optimal stop. -/
theorem IsContact.quadratic_lower {a z : ℝ} (ha : IsContact a) (hz : 0 ≤ z) (hz' : z ≤ 4) :
    (a * exp (-8) / 2) * (z - a) ^ 2 ≤ (1 - a ^ 2) * mills z - z := by
  have he : exp (-(z ^ 2) / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [sq_nonneg z])
  exact (sub_nonneg.mp (adjusted_nonneg ha hz hz')).trans
    (mul_le_of_le_one_right (sub_nonneg.mpr (ha.majorizes hz)) he)

private lemma transfer_gap {a x s v C K : ℝ} (ha : IsContact a)
    (hs : 1 ≤ s) (hx : 0 ≤ x) (hx' : x ≤ 4 * s)
    (hC : 1 ≤ C) (hK : C + 1 ≤ K) (hK' : 1 ≤ K * curvature a)
    (hgrid : |v - s * mills (x / s)| ≤ C / s) :
    1 ≤ K + (1-a^2) * v - x ∧
      (x - a*s)^2 ≤ K * s * (K + (1-a^2) * v - x) := by
  have hs0 : 0 < s := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hl : 0 ≤ 1 - a^2 := by nlinarith [ha.1, ha.2.1]
  have hc : 0 ≤ C := by linarith
  have hbound := hgrid.trans (div_le_self hc hs)
  have herror : -C ≤ (1 - a^2) * (v - s * mills (x/s)) := by
    have hlc : (1 - a^2) * C ≤ C :=
      mul_le_of_le_one_left hc (by linarith [sq_nonneg a])
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp hbound).1 hl]
  let g := (1 - a^2) * mills (x/s) - x/s
  have hg : 0 ≤ g := sub_nonneg.mpr (ha.majorizes (div_nonneg hx hs0.le))
  have hdom : 1 + s * g ≤ K + (1 - a^2) * v - x := by
    unfold g
    rw [mul_sub s, mul_div_cancel₀ _ hs0.ne']
    linarith
  have hlow : curvature a * (x/s - a)^2 ≤ g :=
    ha.quadratic_lower (div_nonneg hx hs0.le) ((div_le_iff₀ hs0).mpr hx')
  refine ⟨by linarith [mul_nonneg hs0.le hg], ?_⟩
  calc
    (x - a*s)^2 ≤ K * curvature a * (x - a*s)^2 :=
      le_mul_of_one_le_left (sq_nonneg _) hK'
    _ = K * s * (s * (curvature a * (x/s - a)^2)) := by field_simp
    _ ≤ K * s * (s * g) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hlow hs0.le) (mul_nonneg hK0 hs0.le)
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hK0 hs0.le)

/-- On the stopping strip the shifted residual is at least one and controls
the squared distance from the stopping curve. This includes the empty deck. -/
theorem variance_gap {a : ℝ} (ha : IsContact a) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ r b : ℕ, r ≤ b → (b : ℝ) - r ≤ 4 * √(r + b : ℝ) →
      1 ≤ K + (1 - a^2) * H r b - ((b : ℝ) - r) ∧
      (((b : ℝ) - r) - a * √(r + b : ℝ))^2 ≤
        K * √(r + b : ℝ) * (K + (1 - a^2) * H r b - ((b : ℝ) - r)) := by
  obtain ⟨C,hC,hgrid⟩ := grid_bound
  let K := max (C + 1) (1 / curvature a)
  have hc : 0 < curvature a := by
    have ha0 := ha.1
    unfold curvature
    positivity
  have hK : C + 1 ≤ K := le_max_left _ _
  have hK' : 1 ≤ K * curvature a := (div_le_iff₀ hc).mp (le_max_right _ _)
  have hK1 : 1 ≤ K := by linarith
  refine ⟨K,hK1,?_⟩
  intro r b hr hx
  by_cases ht : 1 ≤ r + b
  · have hs : 1 ≤ √(r + b : ℝ) := by
      have h : (1 : ℝ) ≤ (r + b : ℝ) := by exact_mod_cast ht
      exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by simpa)
    exact transfer_gap ha hs (sub_nonneg.mpr (Nat.cast_le.mpr hr)) hx
      hC hK hK' (hgrid r b ht hr hx).1
  · have hr0 : r = 0 := by omega
    have hb0 : b = 0 := by omega
    subst r b
    norm_num
    nlinarith [ha.1, ha.2.1]

end RedCard
