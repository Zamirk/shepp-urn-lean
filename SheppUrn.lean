import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Winnings in Shepp's urn

The main theorems are RedCard.voepel_formula, RedCard.card_game and
RedCard.extra_red_card. Generated from the project modules by bundle.py.
Lean 4.33.1 with Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474.

Samir Kahvedzic. AI-assisted research and formalization with OpenAI Codex.
The recurrence in RedCard.Recurrence is credited in that section.
-/

-- Game
/-! The exact Bellman game. The two naturals are the red and black counts.
We use the shifted payoff b - r. The shift is undone in game.
The comparison function is defined by a one-colour recurrence, avoiding
division by binomial coefficients at impossible states. -/
noncomputable section
namespace RedCard
open Real

/-- Best expected final black surplus. -/
def V : ℕ → ℕ → ℝ
  | 0, b => b
  | _ + 1, 0 => 0
  | r+1, b+1 => max ((b : ℝ) - r)
      (((r + 1 : ℝ) * V r (b+1) + (b + 1 : ℝ) * V (r+1) b) / (r+b+2 : ℝ))

def game (r b : ℕ) : ℝ := (r : ℝ) - b + V r b

@[simp] theorem onlyRed (r : ℕ) : game r 0 = r := by
  cases r <;> simp [game, V]
@[simp] theorem onlyBlack (b : ℕ) : game 0 b = 0 := by simp [game, V]

/-- With both colours present the player may stop, or draw and receive +1 or -1. -/
theorem bellman (r b : ℕ) :
    game (r+1) (b+1) =
    max 0 (((r+1 : ℝ) * (1 + game r (b+1)) + (b+1 : ℝ) * (game (r+1) b - 1)) /
      (r+b+2 : ℝ)) := by
  unfold game
  rw [V, add_max]
  push_cast
  congr 1
  · ring
  · field_simp
    ring

theorem V_payoff (r b : ℕ) : (b : ℝ) - r ≤ V r b := by
  cases r with
  | zero => simp [V]
  | succ r =>
    cases b with
    | zero => simp [V]; linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]
    | succ b =>
      rw [V]
      push_cast
      exact le_max_of_le_left (by linarith)

theorem V_nonneg (r b : ℕ) : 0 ≤ V r b := by
  induction r generalizing b with
  | zero => simp [V]
  | succ r ih =>
    induction b with
    | zero => simp [V]
    | succ b hb =>
      rw [V]
      exact le_max_of_le_right (div_nonneg
        (add_nonneg (mul_nonneg (by positivity) (ih _))
          (mul_nonneg (by positivity) hb)) (by positivity))

theorem V_continues {r b : ℕ} (h : (b : ℝ) - r < V (r+1) (b+1)) :
    V (r+1) (b+1) =
    ((r+1 : ℝ) * V r (b+1) + (b+1 : ℝ) * V (r+1) b) / (r+b+2 : ℝ) := by
  rw [V] at h ⊢
  exact max_eq_right ((lt_max_iff.mp h).resolve_left (lt_irrefl _)).le

/-- The comparison function with scale one, built by adding black cards. -/
def H (r : ℕ) : ℕ → ℝ
  | 0 => 1
  | b+1 => 2 * (b+1 : ℝ) / (r+b+1 : ℝ) * H r b + 1

@[simp] theorem H_zero (r : ℕ) : H r 0 = 1 := by rw [H]
theorem H_pos (r b : ℕ) : 0 < H r b := by
  induction b with
  | zero => simp
  | succ b ih => rw [H]; positivity

theorem H_add_red (r b : ℕ) :
    H (r+1) b = 2 * (r+1 : ℝ) / (r+b+1 : ℝ) * H r b - 1 := by
  induction b with
  | zero =>
    simp only [H_zero, Nat.cast_zero]
    field_simp
    ring
  | succ b ih =>
    rw [H, ih, H.eq_2 r b]
    push_cast
    field_simp
    ring

theorem H_harmonic (r b : ℕ) :
    H (r+1) (b+1) =
    ((r+1 : ℝ) * H r (b+1) + (b+1 : ℝ) * H (r+1) b) / (r+b+2 : ℝ) := by
  have h := H_add_red r (b+1)
  have k : H (r+1) (b+1) = _ := H.eq_2 _ _
  push_cast at h k
  rw [show (r:ℝ)+(b+1)+1 = r+b+2 by ring] at h
  rw [show (r:ℝ)+1+b+1 = r+b+2 by ring] at k
  field_simp at h k ⊢
  linarith

theorem H_diag (n : ℕ) :
    H (n+1) (n+1) = (2 * n + 2 : ℝ) / (2 * n + 1) * H n n := by
  rw [H, H_add_red n n]
  push_cast
  field_simp
  ring

theorem H_extra (n : ℕ) :
    H (n+1) n = H n n + H n n / (2 * n + 1) - 1 := by
  rw [H_add_red]
  field_simp
  ring

/-- This difference is the actual error, including on the axes. -/
def D (l : ℝ) (r b : ℕ) : ℝ := V r b - l * H r b

theorem D_harmonic (l : ℝ) (r b : ℕ) (h : (b : ℝ) - r < V (r+1) (b+1)) :
    D l (r+1) (b+1) =
    ((r+1 : ℝ) * D l r (b+1) + (b+1 : ℝ) * D l (r+1) b) / (r+b+2 : ℝ) := by
  unfold D
  rw [V_continues h, H_harmonic]
  ring

theorem gain_exact (l : ℝ) (n : ℕ) :
    game (n+1) n - game n n = 1 - l + l * (H n n / (2*n+1)) +
      (D l (n+1) n - D l n n) := by
  unfold game D
  rw [H_extra]
  push_cast
  ring

end RedCard

end

-- Normal
/-!
# The normal curve and its contact with the stopping payoff

Multiplying the gap by the Gaussian density cancels its term involving
`mills` upon differentiation. The mean value theorem then gives both the
global lower bound and a quadratic upper bound on the same gap.
-/

namespace RedCard

/-- Ratio of the standard normal distribution function to its density. -/
noncomputable def mills (z : ℝ) : ℝ :=
  Real.exp (z ^ 2 / 2) *
    (Real.sqrt (Real.pi / 2) + ∫ y in (0 : ℝ)..z, Real.exp (-(y ^ 2) / 2))

@[simp] theorem mills_zero : mills 0 = Real.sqrt (Real.pi / 2) := by
  simp [mills]

theorem hasDerivAt_mills (z : ℝ) : HasDerivAt mills (1 + z * mills z) z := by
  have hc : Continuous (fun y : ℝ => Real.exp (-(y ^ 2) / 2)) := by fun_prop
  have hi := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 z)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he : HasDerivAt (fun x : ℝ => Real.exp (x ^ 2 / 2)) (Real.exp (z ^ 2 / 2) * z) z := by
    convert! (((hasDerivAt_id' z).pow 2).div_const 2).exp using 1
    simp only [Pi.pow_apply]
    ring
  have hone : Real.exp (z ^ 2 / 2) * Real.exp (-(z ^ 2) / 2) = 1 := by
    rw [← Real.exp_add, show z ^ 2 / 2 + -(z ^ 2) / 2 = 0 by ring, Real.exp_zero]
  convert! he.mul (hi.const_add (Real.sqrt (Real.pi / 2))) using 1
  unfold mills
  rw [hone]
  ring

theorem continuous_mills : Continuous mills :=
  continuous_iff_continuousAt.mpr fun z => (hasDerivAt_mills z).continuousAt

/-- The parameter at which the rescaled normal curve touches the payoff. -/
def IsContact (a : ℝ) : Prop :=
  0 < a ∧ a < 1 ∧ (1 - a ^ 2) * mills a = a

theorem IsContact.tangent {a : ℝ} (ha : IsContact a) :
    HasDerivAt (fun z => (1 - a ^ 2) * mills z) 1 a := by
  convert! (hasDerivAt_mills a).const_mul (1 - a ^ 2) using 1
  linear_combination -a * ha.2.2

private noncomputable def weightedGap (a z : ℝ) : ℝ :=
  ((1 - a ^ 2) * mills z - z) * Real.exp (-(z ^ 2) / 2)

private theorem hasDerivAt_weightedGap (a z : ℝ) :
    HasDerivAt (weightedGap a) ((z ^ 2 - a ^ 2) * Real.exp (-(z ^ 2) / 2)) z := by
  have he : HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2) / 2))
      (Real.exp (-(z ^ 2) / 2) * -z) z := by
    convert! ((((hasDerivAt_id' z).pow 2).neg).div_const 2).exp using 1
    simp only [Pi.pow_apply, Pi.neg_apply]
    ring
  have hg := ((hasDerivAt_mills z).const_mul (1 - a ^ 2)).sub (hasDerivAt_id' z)
  convert! hg.mul he using 1
  simp only [Pi.sub_apply]
  ring

private theorem IsContact.gap_formula {a : ℝ} (ha : IsContact a) (z : ℝ) :
    ∃ t : ℝ, ((a ≤ t ∧ t ≤ z) ∨ (z ≤ t ∧ t ≤ a)) ∧
      (1 - a ^ 2) * mills z - z =
        (t - a) * (z - a) * (t + a) * Real.exp ((z ^ 2 - t ^ 2) / 2) := by
  let d (t : ℝ) := (t ^ 2 - a ^ 2) * Real.exp (-(t ^ 2) / 2)
  have hc : Continuous (weightedGap a) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_weightedGap a t).continuousAt
  have ha0 : weightedGap a a = 0 := by simp [weightedGap, ha.2.2]
  have hm : ∃ t : ℝ, ((a ≤ t ∧ t ≤ z) ∨ (z ≤ t ∧ t ≤ a)) ∧
      weightedGap a z = d t * (z - a) := by
    rcases lt_trichotomy a z with h | h | h
    · obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (weightedGap a) d h hc.continuousOn
        (fun t _ => hasDerivAt_weightedGap a t)
      rw [ha0, sub_zero, eq_div_iff (sub_ne_zero.mpr h.ne')] at he
      exact ⟨t, .inl ⟨ht.1.le, ht.2.le⟩, he.symm⟩
    · subst z
      exact ⟨a, .inl ⟨le_rfl, le_rfl⟩, by simp [ha0]⟩
    · obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (weightedGap a) d h hc.continuousOn
        (fun t _ => hasDerivAt_weightedGap a t)
      rw [ha0, eq_div_iff (sub_ne_zero.mpr h.ne')] at he
      exact ⟨t, .inr ⟨ht.1.le, ht.2.le⟩, by linear_combination he⟩
  obtain ⟨t, ht, he⟩ := hm
  refine ⟨t, ht, ?_⟩
  apply mul_right_cancel₀ (Real.exp_pos (-(z ^ 2) / 2)).ne'
  change weightedGap a z = _
  rw [he, mul_assoc _ (Real.exp _) (Real.exp _),
    ← Real.exp_add, show (z ^ 2 - t ^ 2) / 2 + -(z ^ 2) / 2 = -(t ^ 2) / 2 by ring]
  unfold d
  ring

private theorem IsContact.gap_bounds {a : ℝ} (ha : IsContact a) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ (1 - a ^ 2) * mills z - z ∧
    (1 - a ^ 2) * mills z - z ≤
      (z - a) ^ 2 * (max a z + a) * Real.exp (z ^ 2 / 2) := by
  obtain ⟨t, ht, he⟩ := ha.gap_formula z
  have ha0 := ha.1
  have ht0 : 0 ≤ t := ht.elim (fun h => ha0.le.trans h.1) (fun h => hz.trans h.1)
  have ht1 : t ≤ max a z := ht.elim (fun h => le_max_of_le_right h.2)
    (fun h => le_max_of_le_left h.2)
  have hprod : 0 ≤ (t - a) * (z - a) ∧ (t - a) * (z - a) ≤ (z - a) ^ 2 := by
    rcases ht with ⟨h, h'⟩ | ⟨h, h'⟩
    · have hza := sub_nonneg.mpr (h.trans h')
      rw [sq]
      exact ⟨mul_nonneg (sub_nonneg.mpr h) hza,
        mul_le_mul_of_nonneg_right (sub_le_sub_right h' a) hza⟩
    · have hza := sub_nonpos.mpr (h.trans h')
      rw [sq]
      exact ⟨mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h') hza,
        mul_le_mul_of_nonpos_right (sub_le_sub_right h a) hza⟩
  rw [he]
  have h0 := hprod.1
  refine ⟨by positivity, ?_⟩
  have h2 := hprod.2
  have h3 : (z ^ 2 - t ^ 2) / 2 ≤ z ^ 2 / 2 := by linarith [sq_nonneg t]
  gcongr

/-- The rescaled curve majorizes the immediate reward on the positive half-line. -/
theorem IsContact.majorizes {a : ℝ} (ha : IsContact a) {z : ℝ} (hz : 0 ≤ z) :
    z ≤ (1 - a ^ 2) * mills z :=
  sub_nonneg.mp (ha.gap_bounds hz).1

/-- The gap is at most quadratic throughout the interval containing the boundary. -/
theorem IsContact.quadratic {a : ℝ} (ha : IsContact a) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 3) :
    (1 - a ^ 2) * mills z - z ≤ (4 * Real.exp (9 / 2)) * (z - a) ^ 2 := by
  have ha0 := ha.1
  have ha1 := ha.2.1
  have h1 : max a z + a ≤ 4 := by
    have : max a z ≤ 3 := max_le (by linarith) hz'
    linarith
  have h2 : z ^ 2 ≤ 9 := by nlinarith
  refine (ha.gap_bounds hz).2.trans ?_
  rw [mul_comm (4 * _), ← mul_assoc]
  gcongr

private theorem IsContact.le {a b : ℝ} (ha : IsContact a) (hb : IsContact b) : a ≤ b := by
  have hb0 := hb.1
  have hb1 := hb.2.1
  have hc : 0 < 1 - b ^ 2 := by nlinarith
  have hm : 0 < mills b := by
    apply pos_of_mul_pos_right _ hc.le
    rwa [hb.2.2]
  have h := ha.majorizes hb0.le
  have h' : (1 - b ^ 2) * mills b ≤ (1 - a ^ 2) * mills b := hb.2.2.le.trans h
  have h'' := (mul_le_mul_iff_left₀ hm).mp h'
  exact (sq_le_sq₀ ha.1.le hb0.le).mp (by linarith)

/-- There is exactly one contact parameter between zero and one. -/
theorem existsUnique_contact : ∃! a : ℝ, IsContact a := by
  let f (z : ℝ) := (1 - z ^ 2) * mills z - z
  have hc : Continuous f :=
    ((continuous_const.sub (continuous_id.pow 2)).mul continuous_mills).sub continuous_id
  have h0 : 0 < f 0 := by
    simp only [f, mills_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, one_mul]
    exact Real.sqrt_pos.mpr (half_pos Real.pi_pos)
  have h1 : f 1 < 0 := by norm_num [f]
  obtain ⟨a, ha, he⟩ := intermediate_value_Ioo' (zero_le_one : (0 : ℝ) ≤ 1) hc.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (f 1) (f 0) from ⟨h1, h0⟩)
  have h : IsContact a := ⟨ha.1, ha.2, sub_eq_zero.mp he⟩
  exact ⟨a, h, fun _ h' => le_antisymm (h'.le h) (h.le h')⟩

end RedCard

-- Decay
/-! Estimates for a power weight at successive deck sizes. -/
noncomputable section
namespace RedCard
open Real

/-- Power weight for the error bound. -/
def wt (e t : ℝ) : ℝ := t ^ (-e) / Real.sqrt t

theorem wt_pos {e t : ℝ} (ht : 0 < t) : 0 < wt e t := by
  unfold wt
  positivity

theorem wt_lower {e t : ℝ} (he : 0 < e) (he' : e ≤ 1/100) (ht : 1 ≤ t) :
    1 / t ≤ wt e t := by
  have ht0 : 0 < t := by linarith
  rw [wt, Real.sqrt_eq_rpow, ← Real.rpow_sub ht0, one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le ht (by linarith [he, he'])

/-- The extra contribution of the power factor is bounded by the tangent
inequalities for the logarithm and exponential. -/
private lemma power_drop {e t : ℝ} (he : 0 < e) (ht : 2 ≤ t) :
    0 ≤ t * (1 - (t / (t-1)) ^ (-e)) ∧ t * (1 - (t / (t-1)) ^ (-e)) ≤ 2*e := by
  have ht0 : 0 < t := by linarith
  have hu : 0 < t - 1 := by linarith
  let q := t / (t-1)
  have hq : 1 ≤ q := (le_div_iff₀ hu).mpr (by linarith)
  have hq' : q ≤ 2 := (div_le_iff₀ hu).mpr (by linarith)
  have hq0 : 0 < q := by linarith
  have hqstep : t * (q-1) = q := by
    unfold q
    field_simp
    ring
  have hd : 1 - q ^ (-e) ≤ (q - 1) * e := by
    rw [Real.rpow_def_of_pos hq0]
    nlinarith only [Real.add_one_le_exp (Real.log q * (-e)),
      mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos hq0) he.le]
  constructor
  · exact mul_nonneg ht0.le (sub_nonneg.mpr
      (Real.rpow_le_one_of_one_le_of_nonpos hq (neg_nonpos.mpr he.le)))
  · calc
      t * (1 - q ^ (-e)) ≤ t * ((q - 1) * e) := mul_le_mul_of_nonneg_left hd ht0.le
      _ = q * e := by rw [← mul_assoc, hqstep]
      _ ≤ 2 * e := mul_le_mul_of_nonneg_right hq' he.le

/-- Two-sided bounds for the relative change, together with the error
compared with the square-root factor alone. -/
theorem wt_ratio {e t : ℝ} (he : 0 < e) (he' : e ≤ 1/100) (ht : 2 ≤ t) :
    1/2 ≤ t * (1 - wt e t / wt e (t-1)) ∧
      t * (1 - wt e t / wt e (t-1)) ≤ 3/4 ∧
      t * (Real.sqrt (t-1) / Real.sqrt t - wt e t / wt e (t-1)) ≤ 2*e := by
  have ht0 : 0 < t := by linarith
  have hu : 0 < t - 1 := by linarith
  let z := √(t-1) / √t
  have hz0 : 0 < z := by unfold z; positivity
  have hz1 : z ≤ 1 := (div_le_one (Real.sqrt_pos_of_pos ht0)).mpr
    (Real.sqrt_le_sqrt (by linarith))
  have hzsq : z ^ 2 = (t-1) / t := by
    unfold z
    rw [div_pow, Real.sq_sqrt hu.le, Real.sq_sqrt ht0.le]
  have hz2 : 1/2 ≤ z := by
    have hh : 1/2 ≤ z ^ 2 := by rw [hzsq, le_div_iff₀ ht0]; linarith
    nlinarith only [hh, mul_le_mul_of_nonneg_left hz1 hz0.le]
  have hprod : t * (1-z) * (1+z) = 1 := by
    calc
      _ = t * (1-z^2) := by ring
      _ = 1 := by rw [hzsq]; field_simp; ring
  have hp : 0 < 1+z := by positivity
  have hlo : 1/2 ≤ t * (1-z) := by
    rw [← mul_le_mul_iff_left₀ hp, hprod]
    linarith
  have hhi : t * (1-z) ≤ 2/3 := by
    rw [← mul_le_mul_iff_left₀ hp, hprod]
    linarith
  have hw : wt e t / wt e (t-1) = z * (t / (t-1)) ^ (-e) := by
    unfold wt z
    rw [Real.div_rpow ht0.le hu.le]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  obtain ⟨hl, hh⟩ := power_drop he ht
  have hd : t * (z - wt e t / wt e (t-1)) = z * (t * (1 - (t / (t-1)) ^ (-e))) := by
    rw [hw]
    ring
  have hd0 : 0 ≤ t * (z - wt e t / wt e (t-1)) := by
    rw [hd]
    exact mul_nonneg hz0.le hl
  have hd1 : t * (z - wt e t / wt e (t-1)) ≤ 2 * e := by
    rw [hd]
    exact (mul_le_of_le_one_left hl hz1).trans hh
  exact ⟨by linarith only [hlo, hd0], by linarith only [hhi, hd1, he'], hd1⟩

end RedCard

end

-- Reflection
/-!
# Comparing reflected solutions of the heat equation

The difference of two reflected solutions vanishes at their common midpoint.
On a finite strip an explicit quadratic barrier controls this difference, avoiding
the need to construct a stopped random walk.
-/

namespace RedCard

/-- At distance one from a zero boundary, the value of a bounded solution is
small if both the opposite boundary and the terminal time are far away. -/
theorem reflection_bound (u : ℕ → ℕ → ℝ) (m R : ℕ) (M : ℝ)
    (hm : 0 < m) (hR : 0 < R) (hM : 0 ≤ M)
    (hb : ∀ s j, s ≤ m → j ≤ R → |u s j| ≤ M)
    (hz : ∀ s, s ≤ m → u s 0 = 0)
    (hh : ∀ s j, s < m → j + 1 < R →
      2 * u s (j + 1) = u (s + 1) j + u (s + 1) (j + 2)) :
    |u 0 1| ≤ M * (1 / (R : ℝ) + R / (m : ℝ)) := by
  let W (s j : ℕ) : ℝ :=
    M * ((j : ℝ) / R + ((s : ℝ) + j * ((R : ℝ) - j)) / m)
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hR' : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  -- The time term cancels the second difference of the quadratic.
  have hw (s j : ℕ) :
      2 * W s (j + 1) = W (s + 1) j + W (s + 1) (j + 2) := by
    unfold W
    push_cast
    ring
  have boundary (s j : ℕ) (hj : j ≤ R) (he : s = m ∨ j = R) : M ≤ W s j := by
    unfold W
    apply le_mul_of_one_le_right hM
    rcases he with he | he
    · subst s
      apply le_add_of_nonneg_of_le (by positivity)
      rw [le_div_iff₀ hm', one_mul]
      exact le_add_of_nonneg_right
        (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr hj)))
    · subst j
      rw [div_self hR'.ne', sub_self, mul_zero, add_zero]
      exact le_add_of_nonneg_right (by positivity)
  -- Induct backwards from the terminal time.
  have compare (k : ℕ) : ∀ s j, s + k = m → j ≤ R → |u s j| ≤ W s j := by
    induction k with
    | zero =>
      intro s j h hj
      exact (hb s j (by omega) hj).trans (boundary s j hj (.inl (by omega)))
    | succ k ih =>
      intro s j h hj
      by_cases he : j = R
      · exact (hb s j (by omega) hj).trans (boundary s j hj (.inr he))
      cases j with
      | zero =>
        rw [hz s (by omega), abs_zero]
        simp only [W, Nat.cast_zero, zero_div, zero_mul, add_zero, zero_add]
        positivity
      | succ j =>
        have hsum : |2 * u s (j + 1)| ≤ 2 * W s (j + 1) := by
          rw [hh s j (by omega) (by omega), hw]
          exact (abs_add_le ..).trans (add_le_add
            (ih (s + 1) j (by omega) (by omega))
            (ih (s + 1) (j + 2) (by omega) (by omega)))
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsum
        exact le_of_mul_le_mul_left hsum (by norm_num)
  refine (compare m 0 1 (by omega) hR).trans ?_
  unfold W
  push_cast
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (div_le_div_of_nonneg_right (by linarith) hm'.le)) hM

/-- A radius comparable to the square root of the time scale keeps both error
terms in the strip estimate of order one over the square root. -/
private lemma radius_estimate {N R m : ℕ} (hN : 64 ≤ N) (hm : m = N / 2)
    (hR : R = ⌊Real.sqrt N / 4⌋₊) :
    0 < R ∧ 1 / (R : ℝ) + R / (m : ℝ) ≤ 9 / Real.sqrt N := by
  have hN' : (64 : ℝ) ≤ N := by exact_mod_cast hN
  have hs : (8 : ℝ) ≤ Real.sqrt N :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have hs' : 0 < Real.sqrt N := by linarith
  have rlo : Real.sqrt N / 8 ≤ (R : ℝ) := by
    rw [hR]
    linarith [Nat.lt_floor_add_one (Real.sqrt N / 4)]
  have rhi : (R : ℝ) ≤ Real.sqrt N / 4 := hR ▸ Nat.floor_le (by positivity)
  have hR' : (0 : ℝ) < R := by linarith
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hnm : (N : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast (show N ≤ 4 * m by omega)
  refine ⟨Nat.cast_pos.mp hR', ?_⟩
  have ha : 1 / (R : ℝ) ≤ 8 / Real.sqrt N :=
    (div_le_div_iff₀ hR' hs').mpr (by linarith)
  have hb : (R : ℝ) / m ≤ 1 / Real.sqrt N := by
    apply (div_le_div_iff₀ hm' hs').mpr
    have hs2 := Real.sq_sqrt (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    linarith [mul_le_mul_of_nonneg_right rhi hs'.le]
  exact (add_le_add ha hb).trans_eq (by ring)

/-- Compare two points separated by two lattice steps. The hypotheses only
refer to the strip around their midpoint. One may extend a solution by zero
on the other parity, since both neighbors of a point have that same parity
relative to the next time slice. -/
theorem heat_gradient (L : ℕ → ℤ → ℝ) (N : ℕ) (x : ℤ) (M : ℝ)
    (hN : 64 ≤ N) (hM : 0 ≤ M)
    (hb : ∀ s : ℕ, ∀ y : ℤ, s ≤ N / 2 →
      |(y : ℝ) - (x + 1 : ℝ)| ≤ Real.sqrt N / 4 → |L (N - s) y| ≤ M)
    (hh : ∀ s : ℕ, ∀ y : ℤ, s < N / 2 →
      |(y : ℝ) - (x + 1 : ℝ)| < Real.sqrt N / 4 →
      2 * L (N - s) y = L (N - s - 1) (y - 1) + L (N - s - 1) (y + 1)) :
    |L N (x + 2) - L N x| ≤ 18 * M / Real.sqrt N := by
  let R := ⌊Real.sqrt N / 4⌋₊
  let m := N / 2
  obtain ⟨hR, hratio⟩ := radius_estimate (R := R) (m := m) hN rfl rfl
  have hm : 0 < m := by unfold m; omega
  have rhi : (R : ℝ) ≤ Real.sqrt N / 4 := Nat.floor_le (by positivity)
  let u (s j : ℕ) := L (N - s) (x + 1 + j) - L (N - s) (x + 1 - j)
  have plus (j : ℕ) : |((x + 1 + (j : ℤ) : ℤ) : ℝ) - (x + 1 : ℝ)| = (j : ℝ) := by
    push_cast
    rw [add_sub_cancel_left, Nat.abs_cast]
  have minus (j : ℕ) : |((x + 1 - (j : ℤ) : ℤ) : ℝ) - (x + 1 : ℝ)| = (j : ℝ) := by
    push_cast
    rw [sub_sub_cancel_left, abs_neg, Nat.abs_cast]
  have ub (s j : ℕ) (hs : s ≤ m) (hj : j ≤ R) : |u s j| ≤ 2 * M := by
    have hj' := (Nat.cast_le.mpr hj).trans rhi
    have hp := hb s _ hs ((plus j).trans_le hj')
    have hn := hb s _ hs ((minus j).trans_le hj')
    exact (abs_sub ..).trans ((add_le_add hp hn).trans_eq (two_mul M).symm)
  have uz (s : ℕ) (_hs : s ≤ m) : u s 0 = 0 := by simp [u]
  have uh (s j : ℕ) (hs : s < m) (hj : j + 1 < R) :
      2 * u s (j + 1) = u (s + 1) j + u (s + 1) (j + 2) := by
    have hj' := (Nat.cast_lt.mpr hj).trans_le rhi
    have hp := hh s _ hs ((plus (j + 1)).trans_lt hj')
    have hn := hh s _ hs ((minus (j + 1)).trans_lt hj')
    unfold u
    rw [mul_sub, hp, hn, Nat.sub_sub]
    push_cast
    ring_nf
  have h := reflection_bound u m R (2 * M) hm hR (by positivity) ub uz uh
  have hi : u 0 1 = L N (x + 2) - L N x := by
    unfold u
    rw [Nat.sub_zero, Nat.cast_one, add_sub_cancel_right]
    congr 2
    ring
  rw [hi] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ 2 * M)).trans_eq
    (by ring))

end RedCard

-- Mass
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

end

-- Stop
/-! A quadratic bound for the value at any state. Above the stated
threshold a draw cannot pay for the possible gain at the next state. -/
noncomputable section
namespace RedCard
open Real

/-- Here s is the square root of the number of cards remaining. -/
private def Q (s x : ℝ) := s + x ^ 2 / (4 * s)

private lemma Q_gap {s : ℝ} (hs : 0 < s) (x : ℝ) :
    Q s x - x = (2 * s - x) ^ 2 / (4 * s) := by
  unfold Q
  field_simp
  ring

private lemma Q_ge {s : ℝ} (hs : 0 < s) (x : ℝ) : x ≤ Q s x := by
  rw [← sub_nonneg, Q_gap hs]
  positivity

/-- At each step we bound the value by the full quadratic and prove it equals
the immediate payoff above the threshold. -/
private lemma step_bound (r b t x a s u v : ℝ)
    (hr : 0 ≤ r) (hb : 0 ≤ b) (ht : 2 ≤ t) (ht' : r + b = t) (hx : b - r = x)
    (ha : a ^ 2 = t) (hs : s ^ 2 = t - 1) (ha0 : 0 ≤ a) (hs0 : 0 ≤ s)
    (hu : u ≤ Q s (x + 1) ∧ (2 * s ≤ x + 1 → u = x + 1))
    (hv : v ≤ Q s (x - 1) ∧ (2 * s ≤ x - 1 → v = x - 1)) :
    max x ((r * u + b * v) / t) ≤ Q a x ∧
      (2 * a ≤ x → max x ((r * u + b * v) / t) = x) := by
  have ht0 : 0 < t := by linarith
  have hs1 : 1 ≤ s := by nlinarith
  have hsa : s ≤ a := by nlinarith
  have has : a ≤ 2 * s := by nlinarith
  have hsp : 0 < s := by linarith
  have hap : 0 < a := by linarith
  constructor
  · -- The second moment of the new surplus is (1 - 2/t)x² + 1.
    refine max_le (Q_ge hap x) ?_
    have hconst : s + 1 / (4 * s) ≤ a := by
      rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
      nlinarith only [ha, hs, mul_le_mul_of_nonneg_left
        (show a + s ≤ 4 * s by linarith) (sub_nonneg.mpr hsa)]
    have hcoef : (t - 2) * a ≤ t * s := by
      calc
        (t - 2) * a ≤ (t - 1) * a := by linarith
        _ = s ^ 2 * a := by rw [hs]
        _ ≤ a ^ 2 * s := by nlinarith only [mul_le_mul_of_nonneg_left hsa
                                            (show 0 ≤ s * a by positivity)]
        _ = t * s := by rw [ha]
    have hquad : (t - 2) * x ^ 2 / (4 * s * t) ≤ x ^ 2 / (4 * a) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right hcoef (sq_nonneg x)]
    calc
      (r * u + b * v) / t ≤ (r * Q s (x + 1) + b * Q s (x - 1)) / t :=
        div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hu.1 hr)
          (mul_le_mul_of_nonneg_left hv.1 hb)) ht0.le
      _ = s + 1 / (4 * s) + (t - 2) * x ^ 2 / (4 * s * t) := by
        subst t x
        unfold Q
        field_simp
        ring
      _ ≤ Q a x := add_le_add hconst hquad
  · -- A red draw stays above the threshold. A black draw may miss it by at most one.
    intro h
    apply max_eq_left
    have hu' := hu.2 (by linarith)
    have hv' : v ≤ x - 1 + 1 / (4 * s) := by
      rcases le_total (2 * s) (x - 1) with hi | lo
      · rw [hv.2 hi]
        exact le_add_of_nonneg_right (by positivity)
      · refine hv.1.trans ?_
        rw [← sub_le_iff_le_add', Q_gap hsp]
        apply div_le_div_of_nonneg_right _ (by positivity)
        have h1 : 2 * s - (x - 1) ≤ 1 := by linarith
        nlinarith [sub_nonneg.mpr lo]
    have hc : b * (1 / (4 * s)) ≤ x := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      have tb : b ≤ a ^ 2 := by linarith
      nlinarith only [tb, mul_le_mul_of_nonneg_left has ha0,
        mul_le_mul_of_nonneg_right h hs0, mul_nonneg ha0 hs0]
    rw [hu', div_le_iff₀ ht0]
    have hid : x * (r + b) = x * t := by rw [ht']
    nlinarith only [hid, hx, hc, mul_le_mul_of_nonneg_left hv' hb]

private theorem V_bound (r b : ℕ) :
    V r b ≤ Q (√(r+b : ℝ)) ((b:ℝ) - r) ∧
      (2 * √(r+b : ℝ) ≤ (b:ℝ) - r → V r b = (b:ℝ) - r) := by
  induction r generalizing b with
  | zero =>
    cases b with
    | zero => simp [V, Q]
    | succ b =>
      simp only [V, Nat.cast_zero, sub_zero, zero_add]
      exact ⟨Q_ge (by positivity) _, fun _ => trivial⟩
  | succ r ih =>
    induction b with
    | zero =>
      simp only [V, Nat.cast_zero, zero_sub, add_zero]
      constructor
      · unfold Q
        positivity
      · intro h
        have hpos : 0 < ((r+1 : ℕ) : ℝ) := by positivity
        linarith [Real.sqrt_nonneg ((r+1 : ℕ) : ℝ)]
    | succ b jh =>
      have h := ih (b+1)
      rw [V]
      push_cast at h jh ⊢
      rw [show (r:ℝ) + (b+1) = r+b+1 by ring,
          show (b:ℝ) + 1 - r = (b:ℝ) - r + 1 by ring] at h
      rw [show (r:ℝ) + 1 + b = r+b+1 by ring,
          show (b:ℝ) - (r+1) = (b:ℝ) - r - 1 by ring] at jh
      rw [show (r:ℝ) + 1 + (b+1) = r+b+2 by ring,
          show (b:ℝ) + 1 - (r+1) = (b:ℝ) - r by ring]
      exact step_bound (r+1) (b+1) (r+b+2) ((b:ℝ)-r)
        (√(r+b+2 : ℝ)) (√(r+b+1 : ℝ)) _ _
        (by positivity) (by positivity) (le_add_of_nonneg_left (by positivity))
        (by ring) (by ring)
        (Real.sq_sqrt (by positivity)) (by rw [Real.sq_sqrt (by positivity)]; ring)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) h jh

/-- It is optimal to stop when the black surplus reaches twice the square root
of the number of cards left in the deck. -/
theorem stop_high (r b : ℕ) (h : 2 * Real.sqrt (r+b : ℝ) ≤ (b:ℝ) - r) :
    V r b = (b:ℝ) - r := (V_bound r b).2 h

end RedCard

end

-- Recurrence
/-!
# Connecting the public recurrence to the shifted game

The original question is [Tad's card game](https://math.stackexchange.com/questions/1463216).
The two definitions below transcribe the recurrence from
[Trlstanc's proposed formalization, PR 112119](https://github.com/lefttosolve2/open-math-agents/pull/112119)
at commit `e0b572dabedf10de5b8c97883cd236195ff56bca`.
We prove equivalence at every pair of remaining counts, including the empty deck.
-/

noncomputable section
namespace RedCard

/-- Value of play when the initial excess of reds was Δ. The first argument
after Δ counts the remaining red cards and the second counts black cards. -/
def fDelta (Δ : ℤ) : ℕ → ℕ → ℝ
  | 0, 0 => (Δ : ℝ)
  | 0, b+1 => max ((b + 1 : ℝ) + Δ) (fDelta Δ 0 b)
  | r+1, 0 => max (-(r + 1 : ℝ) + Δ) (fDelta Δ r 0)
  | r+1, b+1 =>
    max ((b + 1 : ℝ) - (r + 1 : ℝ) + Δ)
      (((r + 1 : ℝ) / ((r + 1 : ℝ) + (b + 1 : ℝ))) * fDelta Δ r (b+1) +
       ((b + 1 : ℝ) / ((r + 1 : ℝ) + (b + 1 : ℝ))) * fDelta Δ (r+1) b)

/-- Start the public recurrence at the actual initial imbalance. -/
def gameValue (r b : ℕ) : ℝ := fDelta ((r : ℤ) - b) r b

/-- For every possible initial imbalance, the public value is the shifted
Bellman value plus that imbalance. -/
theorem fDelta_eq (Δ : ℤ) (r b : ℕ) : fDelta Δ r b = (Δ : ℝ) + V r b := by
  induction r generalizing b with
  | zero =>
    induction b with
    | zero => simp [fDelta, V]
    | succ b ih =>
      rw [fDelta, ih, V, V]
      push_cast
      rw [max_eq_left (by linarith)]
      ring
  | succ r ih =>
    induction b with
    | zero =>
      have hr : V r 0 = 0 := by cases r <;> simp [V]
      rw [fDelta, ih, hr, V, max_eq_right (by linarith [Nat.cast_nonneg r (α := ℝ)])]
    | succ b hb =>
      rw [fDelta, ih, hb, V, add_max]
      congr 1
      · ring
      · rw [show (r + 1 : ℝ) + (b + 1 : ℝ) = r + b + 2 by ring]
        field_simp
        ring

/-- The two formulations agree for all initial decks. -/
theorem game_eq_gameValue (r b : ℕ) : game r b = gameValue r b := by
  rw [gameValue, fDelta_eq, game, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]

end RedCard

end

-- Trapezoid
/-!
# Local consistency of the normal approximation

The residual in the two-card spatial recurrence vanishes through order two
at step size zero. Its third derivative is bounded uniformly on a compact
rectangle. Three applications of the mean value theorem give a cubic bound.
-/

noncomputable section
namespace RedCard

private theorem bound_from_deriv {f f' : ℝ → ℝ} {C h : ℝ} (n : ℕ)
    (hd : ∀ x, HasDerivAt f (f' x) x) (h₀ : f 0 = 0)
    (hC : 0 < C) (hh : 0 < h)
    (hb : ∀ t, 0 < t → t < h → |f' t| ≤ C * t ^ n) :
    |f h| ≤ C * h ^ (n + 1) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f f' hh hc.continuousOn (fun x _ => hd x)
  rw [h₀, sub_zero, sub_zero, eq_div_iff hh.ne'] at he
  rw [← he, abs_mul, abs_of_pos hh, pow_succ, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((hb t ht.1 ht.2).trans ?_) hh.le
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2.le n) hC.le

theorem mills_bounded :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, 0 ≤ z → z ≤ 4 → |mills z| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 4)).exists_bound_of_continuousOn
    continuous_mills.continuousOn
  refine ⟨max C 1, lt_max_of_lt_right zero_lt_one, fun z hz hz' => le_max_of_le_left ?_⟩
  simpa only [Real.norm_eq_abs] using hC z ⟨hz, hz'⟩

/-- Linearization at the centre, used for odd deck sizes. -/
theorem mills_linear :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      |mills z - (Real.sqrt (Real.pi / 2) + z)| ≤ C * z ^ 2 := by
  obtain ⟨C, hC, hM⟩ := mills_bounded
  refine ⟨C, hC, fun z hz hz' => ?_⟩
  rcases hz.eq_or_lt with he | hp
  · subst z
    simp
  let f (x : ℝ) := mills x - (Real.sqrt (Real.pi / 2) + x)
  have hd (x : ℝ) : HasDerivAt f (x * mills x) x := by
    convert! (hasDerivAt_mills x).fun_sub ((hasDerivAt_id' x).const_add
      (Real.sqrt (Real.pi / 2))) using 1
    ring
  apply bound_from_deriv 1 hd (by simp [f]) hC hp
  intro t ht ht'
  rw [abs_mul, abs_of_pos ht, pow_one, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM t ht.le (by linarith)) ht.le

private def m₁ (x : ℝ) := 1 + x * mills x
private def m₂ (x : ℝ) := mills x + x * m₁ x
private def m₃ (x : ℝ) := 2 * m₁ x + x * m₂ x

private theorem deriv_m₁ (x : ℝ) : HasDerivAt m₁ (m₂ x) x := by
  convert! ((hasDerivAt_id' x).fun_mul (hasDerivAt_mills x)).const_add 1 using 1
  unfold m₂ m₁
  ring

private theorem deriv_m₂ (x : ℝ) : HasDerivAt m₂ (m₃ x) x := by
  convert! (hasDerivAt_mills x).fun_add ((hasDerivAt_id' x).fun_mul (deriv_m₁ x)) using 1
  unfold m₃ m₁
  ring

private theorem deriv_shift {f : ℝ → ℝ} {z h d : ℝ} (hf : HasDerivAt f d (z + h)) :
    HasDerivAt (fun x => f (z + x)) d h := by
  simpa only [mul_one, Function.comp_def] using hf.comp h ((hasDerivAt_id' h).const_add z)

private def residual (z h : ℝ) :=
  mills (z + h) - mills z - h / 2 * (z * mills (z + h) + (z + h) * mills z) - h - h ^ 3 / 4

private def first (z h : ℝ) :=
  (1 - z * h / 2) * m₁ (z + h) - z / 2 * mills (z + h) -
    (z / 2 + h) * mills z - 1 - 3 * h ^ 2 / 4

private def second (z h : ℝ) :=
  (1 - z * h / 2) * m₂ (z + h) - z * m₁ (z + h) - mills z - 3 * h / 2

private def third (z h : ℝ) :=
  (1 - z * h / 2) * m₃ (z + h) - (3 * z / 2) * m₂ (z + h) - 3 / 2

private theorem deriv_residual (z h : ℝ) :
    HasDerivAt (residual z) (first z h) h := by
  have hx := hasDerivAt_id' h
  have hm := deriv_shift (hasDerivAt_mills (z + h))
  have hs := (hm.const_mul z).fun_add ((hx.const_add z).mul_const (mills z))
  have ht := ((hm.sub_const (mills z)).fun_sub ((hx.div_const 2).fun_mul hs)).fun_sub hx
  convert! ht.fun_sub ((hx.fun_pow 3).div_const 4) using 1
  unfold first m₁
  ring

private theorem deriv_first (z h : ℝ) :
    HasDerivAt (first z) (second z h) h := by
  have hx := hasDerivAt_id' h
  have hl := (((hx.const_mul z).div_const 2).const_sub 1).fun_mul (deriv_shift (deriv_m₁ (z + h)))
  have hm := hl.fun_sub ((deriv_shift (hasDerivAt_mills (z + h))).const_mul (z / 2))
  have ht := (hm.fun_sub ((hx.const_add (z / 2)).mul_const (mills z))).sub_const 1
  convert! ht.fun_sub (((hx.fun_pow 2).const_mul 3).div_const 4) using 1
  unfold second m₁
  ring

private theorem deriv_second (z h : ℝ) :
    HasDerivAt (second z) (third z h) h := by
  have hx := hasDerivAt_id' h
  have hl := (((hx.const_mul z).div_const 2).const_sub 1).fun_mul (deriv_shift (deriv_m₂ (z + h)))
  have ht := (hl.fun_sub ((deriv_shift (deriv_m₁ (z + h))).const_mul z)).sub_const (mills z)
  convert! ht.fun_sub ((hx.const_mul 3).div_const 2) using 1
  unfold third
  ring

private theorem third_bounded :
    ∃ C : ℝ, 0 < C ∧ ∀ z h : ℝ, 0 ≤ z → z ≤ 4 → 0 ≤ h → h ≤ 4 → |third z h| ≤ C := by
  have hc : Continuous (fun x : ℝ × ℝ => third x.1 x.2) := by
    have hm := continuous_mills
    unfold third m₃ m₂ m₁
    fun_prop
  have hs := isCompact_Icc (a := (0 : ℝ)) (b := 4)
  obtain ⟨C, hC⟩ := (hs.prod hs).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 1, lt_max_of_lt_right zero_lt_one, fun z h hz hz' hh hh' =>
    le_max_of_le_left ?_⟩
  simpa only [Real.norm_eq_abs] using hC (z, h) ⟨⟨hz, hz'⟩, ⟨hh, hh'⟩⟩

/-- Uniform cubic error for the normal curve in the spatial recurrence. -/
theorem mills_step :
    ∃ C : ℝ, 0 < C ∧ ∀ z h : ℝ, 0 ≤ z → 0 < h → z + h ≤ 4 →
      |mills (z + h) - mills z - h / 2 * (z * mills (z + h) + (z + h) * mills z)
        - h - h ^ 3 / 4| ≤ C * h ^ 3 := by
  obtain ⟨C, hC, hT⟩ := third_bounded
  refine ⟨C, hC, fun z h hz hh hh' => ?_⟩
  have h₀ : residual z 0 = 0 := by simp [residual]
  have h₁ : first z 0 = 0 := by simp [first, m₁]; ring
  have h₂ : second z 0 = 0 := by simp [second, m₂]
  apply bound_from_deriv 2 (deriv_residual z) h₀ hC hh
  intro u hu hu'
  apply bound_from_deriv 1 (deriv_first z) h₁ hC hu
  intro v hv hv'
  apply bound_from_deriv 0 (deriv_second z) h₂ hC hv
  intro w hw hw'
  rw [pow_zero, mul_one]
  exact hT z w hz (by linarith) hw.le (by linarith)

end RedCard

end

-- Control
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

end

-- Digits
/-!
# Certifying the value to the nearest hundredth of a cent

Use two rational polynomials of degree eleven. The lower polynomial is a
truncated series with a rounded-down constant. For the upper polynomial
we round up and increase the top coefficient by 1/20000. The sign of
the differential residual certifies both approximations on [0,1].
-/

noncomputable section
namespace RedCard
open Real

private def p (u b x : ℝ) : ℝ :=
  u * (1 + x ^ 2 / 2 + x ^ 4 / 8 + x ^ 6 / 48 + x ^ 8 / 384 + x ^ 10 / 3840) +
  (x + x ^ 3 / 3 + x ^ 5 / 15 + x ^ 7 / 105 + x ^ 9 / 945 + x ^ 11 / 10395) +
  b * x ^ 11

private def remSign (u b x : ℝ) : ℝ :=
  b * (11 - x ^ 2) - u * x / 3840 - x ^ 2 / 10395

/-- After subtracting 1 + x p(x), only three powers remain. -/
private theorem p_deriv (u b x : ℝ) :
    HasDerivAt (p u b) (1 + x * p u b x + x ^ 10 * remSign u b x) x := by
  have hx := hasDerivAt_id' x
  have d₂ := ((hx.fun_pow 2).div_const 2).const_add 1
  have d₄ := d₂.fun_add ((hx.fun_pow 4).div_const 8)
  have d₆ := d₄.fun_add ((hx.fun_pow 6).div_const 48)
  have d₈ := d₆.fun_add ((hx.fun_pow 8).div_const 384)
  have even := (d₈.fun_add ((hx.fun_pow 10).div_const 3840)).const_mul u
  have d₃ := hx.fun_add ((hx.fun_pow 3).div_const 3)
  have d₅ := d₃.fun_add ((hx.fun_pow 5).div_const 15)
  have d₇ := d₅.fun_add ((hx.fun_pow 7).div_const 105)
  have d₉ := d₇.fun_add ((hx.fun_pow 9).div_const 945)
  have odd := d₉.fun_add ((hx.fun_pow 11).div_const 10395)
  convert! (even.fun_add odd).fun_add ((hx.fun_pow 11).const_mul b) using 1
  unfold p remSign
  ring

private def err (u b x : ℝ) : ℝ :=
  (p u b x - mills x) * Real.exp (-(x ^ 2) / 2)

private theorem err_deriv (u b x : ℝ) :
    HasDerivAt (err u b) (x ^ 10 * remSign u b x * Real.exp (-(x ^ 2) / 2)) x := by
  have he := ((((hasDerivAt_id' x).fun_pow 2).fun_neg).div_const 2).exp
  convert! ((p_deriv u b x).fun_sub (hasDerivAt_mills x)).fun_mul he using 1
  ring

private theorem error_formula (u b : ℝ) {z : ℝ} (hz : 0 < z) :
    ∃ t : ℝ, 0 < t ∧ t < z ∧
      (p u b z - mills z) * Real.exp (-(z ^ 2) / 2) =
        (u - √(π / 2)) + (t ^ 10 * Real.exp (-(t ^ 2) / 2) * z) * remSign u b t := by
  have hc : Continuous (err u b) :=
    continuous_iff_continuousAt.mpr fun x => (err_deriv u b x).continuousAt
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (err u b)
    (fun x => x ^ 10 * remSign u b x * Real.exp (-(x ^ 2) / 2)) hz hc.continuousOn
    (fun x _ => err_deriv u b x)
  have h0 : err u b 0 = u - √(π / 2) := by simp [err, p]
  rw [h0, sub_zero, eq_div_iff hz.ne'] at he
  refine ⟨t, ht.1, ht.2, ?_⟩
  unfold err at he
  linear_combination -he

private theorem p_lower {z : ℝ} (hz : 0 < z) : p 1.253314 0 z ≤ mills z := by
  have h0 : 1.253314 ≤ √(π / 2) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith [pi_gt_d6])
  obtain ⟨t, ht, _, he⟩ := error_formula 1.253314 0 hz
  have h : remSign 1.253314 0 t ≤ 0 := by unfold remSign; nlinarith
  apply sub_nonpos.mp
  apply nonpos_of_mul_nonpos_left _ (Real.exp_pos (-(z ^ 2) / 2))
  rw [he]
  exact add_nonpos (sub_nonpos.mpr h0) (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)

private theorem p_upper {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1) :
    mills z ≤ p 1.253315 (1 / 20000) z := by
  have h0 : √(π / 2) ≤ 1.253315 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [pi_lt_d6]⟩
  obtain ⟨t, ht, ht', he⟩ := error_formula 1.253315 (1 / 20000) hz
  have h : 0 ≤ remSign 1.253315 (1 / 20000) t := by
    have hu := ht'.le.trans hz'
    unfold remSign
    nlinarith [show t ^ 2 ≤ 1 by nlinarith]
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (Real.exp_pos (-(z ^ 2) / 2))
  rw [he]
  exact add_nonneg (sub_nonneg.mpr h0) (mul_nonneg (by positivity) h)

private theorem lower_sign : 0 < (1 - 0.839923 ^ 2) * mills 0.839923 - 0.839923 := by
  apply sub_pos.mpr
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left
    (p_lower (z := 0.839923) (by norm_num)) (by norm_num))
  norm_num [p]

private theorem upper_sign : (1 - 0.839924 ^ 2) * mills 0.839924 - 0.839924 < 0 := by
  apply sub_neg.mpr
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (p_upper (z := 0.839924) (by norm_num) (by norm_num)) (by norm_num)) _
  norm_num [p]

/-- A certified interval for the contact point. -/
theorem contact_interval {a : ℝ} (ha : IsContact a) : 0.839923 < a ∧ a < 0.839924 := by
  let f (z : ℝ) := (1 - z ^ 2) * mills z - z
  have hc : Continuous f :=
    ((continuous_const.sub (continuous_id.pow 2)).mul continuous_mills).sub continuous_id
  obtain ⟨x, hx, he⟩ := intermediate_value_Ioo' (by norm_num : (0.839923 : ℝ) ≤ 0.839924)
    hc.continuousOn (show 0 ∈ Set.Ioo (f 0.839924) (f 0.839923) from ⟨upper_sign, lower_sign⟩)
  have hc' : IsContact x := ⟨lt_trans (by norm_num) hx.1, lt_trans hx.2 (by norm_num),
    sub_eq_zero.mp he⟩
  rw [existsUnique_contact.unique ha hc']
  exact hx

/-- These bounds imply that a squared, expressed in cents, rounds to 70.55. -/
theorem cents {a : ℝ} (ha : IsContact a) : 0.70547 < a ^ 2 ∧ a ^ 2 < 0.70548 := by
  obtain ⟨hl, hu⟩ := contact_interval ha
  exact ⟨lt_trans (by norm_num) ((sq_lt_sq₀ (by norm_num) ha.1.le).mpr hl),
    lt_trans ((sq_lt_sq₀ ha.1.le (by norm_num)).mpr hu) (by norm_num)⟩

end RedCard

end

-- Grid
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

end

-- Gradient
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

end

-- FixedProfile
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

private def ProfileExpansion (f : ℕ → ℝ) (x c : ℝ) : Prop :=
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
    (h : ProfileExpansion f x c)
    (hr : ∀ n : ℕ, g n = (1 + a / (2 * n + t)) * f n + δ) :
    ProfileExpansion g (x + δ) (c + 2 * a) := by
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
  ProfileExpansion (fun n => H (n+i) (n+j)) ((j : ℝ)-i) (((j : ℝ)-i)^2 + (i : ℝ) + j)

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

end

-- FixedGradient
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

end

-- Shift
/-! Passing from two nonnegative offsets to a signed initial imbalance.
For a negative shift, we compare both games with the same smaller deck. -/
namespace RedCard
open Real

/-- Uniform-in-size estimates for each fixed pair of natural offsets. -/
def Expansion (a e : ℝ) : Prop :=
  ∀ i j : ℕ, ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    |game (n+i) (n+j) - (1-a^2)*Real.sqrt Real.pi*Real.sqrt n - a^2*((i:ℝ)-j)| ≤
      K*(n:ℝ)^(-e) ∧
    |game (n+i) (n+j) - game n n - a^2*((i:ℝ)-j) -
      (1-a^2)*Real.sqrt Real.pi*(((i:ℝ)-j)^2 + (i:ℝ)+j)/(4*Real.sqrt n)| ≤
      K*(n:ℝ)^(-e)/Real.sqrt n

/-- Moving from m to n = m + j changes the two weights by bounded factors. -/
private theorem compare_scales {e m n j : ℝ} (he : 0 < e) (he' : e ≤ 1/100)
    (hm : 1 ≤ m) (hj : 0 ≤ j) (hj' : j ≤ m) (hn : m + j = n) :
    1 ≤ √m ∧ √m ≤ √n ∧ √n ≤ 2 * √m ∧
      √n - √m ≤ j * m ^ (-e) ∧ m ^ (-e) ≤ 2 * n ^ (-e) := by
  have hm0 : 0 < m := by linarith
  have hn0 : 0 < n := by linarith
  have hs : 1 ≤ √m := (Real.le_sqrt (by norm_num) hm0.le).mpr (by linarith)
  have ht : √m ≤ √n := Real.sqrt_le_sqrt (by linarith)
  have hs' := Real.sq_sqrt hm0.le
  have ht' := Real.sq_sqrt hn0.le
  refine ⟨hs, ht, ?_, ?_, ?_⟩
  · nlinarith [Real.sqrt_nonneg n]
  · have hsmall : 1 / √m ≤ m ^ (-e) := by
      rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg hm0.le]
      exact Real.rpow_le_rpow_of_exponent_le hm (by linarith)
    calc
      _ ≤ j / √m := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [mul_nonneg (Real.sqrt_nonneg n) (sub_nonneg.mpr ht)]
      _ = j * (1 / √m) := by ring
      _ ≤ j * m ^ (-e) := mul_le_mul_of_nonneg_left hsmall hj
  · have hq : n / m ≤ 2 := (div_le_iff₀ hm0).mpr (by linarith)
    have hpow : (n / m) ^ e ≤ 2 :=
      (Real.rpow_le_rpow (by positivity) hq he.le).trans
        ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
          (by linarith : e ≤ 1)).trans_eq (Real.rpow_one 2))
    calc
      _ = (n / m) ^ e * n ^ (-e) := by
        rw [Real.div_rpow hn0.le hm0.le, Real.rpow_neg hm0.le, Real.rpow_neg hn0.le]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow (by positivity)

/-- The diagonal at the new origin contributes 2j to the numerator, so
the correction for the negative offset has numerator j² - j. -/
private theorem compare_errors {u v p q j c d R S F G J : ℝ}
    (hu : 1 ≤ u) (hv : u ≤ v) (hv' : v ≤ 2 * u)
    (hd : v - u ≤ j * p) (hp : p ≤ 2 * q)
    (hj : 0 ≤ j) (hc : 0 < c) (hR : 0 < R) (hS : 0 < S)
    (hF : |F - c * u - d| ≤ R * p)
    (hG : |F - G - d - c * ((-j)^2 + j) / (4*u)| ≤ R*p/u)
    (hJ : |J - G - c * (j + j) / (4*u)| ≤ S*p/u) :
    |F - c * v - d| ≤ 2 * (R + c*j) * q ∧
    |F - J - d - c * ((-j)^2 + -j) / (4*v)| ≤
      2 * (2 * (R+S) + |c * (j^2-j) / 4| * j) * q / v := by
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have hd0 := sub_nonneg.mpr hv
  constructor
  · calc
      _ = |(F - c*u - d) - c*(v-u)| := by congr 1; ring
      _ ≤ |F - c*u - d| + |c*(v-u)| := abs_sub _ _
      _ ≤ R*p + c*(j*p) := by
        rw [abs_of_nonneg (mul_nonneg hc.le hd0)]
        exact add_le_add hF (mul_le_mul_of_nonneg_left hd hc.le)
      _ = (R + c*j) * p := by ring
      _ ≤ (R + c*j) * (2*q) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by ring
  · let A := F - G - d - c * ((-j)^2 + j) / (4*u)
    let B := J - G - c * (j+j) / (4*u)
    let w := c * (j^2-j) / 4
    have hab : |A-B| * v ≤ 2 * (R+S) * p := by
      calc
        _ ≤ (|A|+|B|) * (2*u) :=
          mul_le_mul (abs_sub _ _) hv' hv0.le (by positivity)
        _ ≤ _ := by
          change |A| ≤ R*p/u at hG
          change |B| ≤ S*p/u at hJ
          nlinarith only [(le_div_iff₀ hu0).mp hG, (le_div_iff₀ hu0).mp hJ]
    have hw : |w * ((v-u)/u)| ≤ |w| * (j*p) := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hd0 hu0.le)]
      exact mul_le_mul_of_nonneg_left ((div_le_self hd0 hu).trans hd) (abs_nonneg _)
    rw [le_div_iff₀ hv0]
    conv_lhs => rhs; rw [← abs_of_pos hv0]
    rw [← abs_mul]
    calc
      _ = |(A-B)*v + w*((v-u)/u)| := by
        congr 1
        unfold A B w
        field_simp
        ring
      _ ≤ |(A-B)*v| + |w*((v-u)/u)| := abs_add_le _ _
      _ ≤ 2 * (R+S) * p + |w| * (j*p) := by
        rw [abs_mul, abs_of_pos hv0]
        exact add_le_add hab hw
      _ = (2 * (R+S) + |w| * j) * p := by ring
      _ ≤ (2 * (R+S) + |w| * j) * (2*q) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by unfold w; ring

/-- The expansion for every fixed signed surplus of red cards. -/
theorem shift {a e : ℝ} (ha : IsContact a) (he : 0 < e) (he' : e ≤ 1/100)
    (h : Expansion a e) (d : ℤ) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 ≤ (n:ℤ)+d ∧
      |game ((n:ℤ)+d).toNat n - (1-a^2)*Real.sqrt Real.pi*Real.sqrt n - a^2*d| ≤ K*(n:ℝ)^(-e) ∧
      |game ((n:ℤ)+d).toNat n - game n n - a^2*d -
        (1-a^2)*Real.sqrt Real.pi*((d:ℝ)^2 + d)/(4*Real.sqrt n)| ≤ K*(n:ℝ)^(-e)/Real.sqrt n := by
  obtain ⟨j, rfl|rfl⟩ := Int.eq_nat_or_neg d
  · obtain ⟨K,hK,N,hN⟩ := h j 0
    refine ⟨K, hK, N, fun n hn => ⟨by omega, ?_⟩⟩
    rw [← Int.natCast_add, Int.toNat_natCast, Int.cast_natCast]
    simpa only [Nat.add_zero, Nat.cast_zero, sub_zero, add_zero] using hN n hn
  · obtain ⟨R,hR,N,hN⟩ := h 0 j
    obtain ⟨S,hS,M,hM⟩ := h j j
    let c := (1-a^2) * √π
    have ha0 := ha.1
    have ha1 := ha.2.1
    have hc : 0 < c := mul_pos (by nlinarith) (by positivity)
    let A := 2 * (R + c*j)
    let B := 2 * (2 * (R+S) + |c * ((j:ℝ)^2-j) / 4| * j)
    have hA : 0 < A := by unfold A; positivity
    refine ⟨max A B, lt_of_lt_of_le hA (le_max_left _ _), N+M+j+j+1, ?_⟩
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show j ≤ n by omega)
    rw [Int.natCast_add, add_neg_cancel_right, Int.toNat_natCast, Int.cast_neg, Int.cast_natCast]
    refine ⟨by positivity, ?_⟩
    have h₀ := hN m (by omega)
    have h₁ := (hM m (by omega)).2
    simp only [Nat.cast_zero, zero_sub, add_zero] at h₀
    simp only [sub_self, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at h₁
    obtain ⟨hu, hv, hv', hd, hp⟩ := compare_scales (m := (m:ℝ)) (n := ((m+j:ℕ):ℝ))
      (j := (j:ℝ)) he he' (by exact_mod_cast (show 1 ≤ m by omega)) (by positivity)
      (by exact_mod_cast (show j ≤ m by omega)) (Nat.cast_add m j).symm
    obtain ⟨hl,hr⟩ := compare_errors hu hv hv' hd hp (by positivity) hc hR hS h₀.1 h₀.2 h₁
    exact ⟨hl.trans (mul_le_mul_of_nonneg_right (le_max_left A B) (by positivity)),
      hr.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right A B) (by positivity)) (by positivity))⟩

end RedCard

-- Barrier
/-! A decaying supersolution for the error in the optimal stopping problem.
This replaces the survival estimate and central limit theorem in the informal proof.
The comparison is only needed below a fixed square-root boundary. -/
noncomputable section
namespace RedCard
open Real

def barrier (A e : ℝ) (r b : ℕ) : ℝ :=
  wt e (r+b : ℝ) * (A * √(r+b : ℝ) - H r b - ((b:ℝ)-r)/16)

private theorem drift (A e t x y : ℝ)
    (ht : 2 ≤ t) (hA : 0 ≤ A) (he : 0 < e) (he' : e ≤ 1/100)
    (heA : A*e ≤ 1/1024) (hx : x ≤ 2*√t)
    (hy : 0 ≤ y) (hl : -√t/4 ≤ x → √t/4 ≤ y) :
    wt e (t-1) * (A * √(t-1) - y - (x - x/t)/16) ≤
    wt e t * (A * √t - y - x/16) := by
  obtain ⟨hlc,huc,hq⟩ := wt_ratio he he' ht
  have ht0 : 0 < t := by linarith
  have hs : 0 < √t := by positivity
  have hw : 0 < wt e (t-1) := wt_pos (by linarith)
  have h := drift_scalar hs hy hlc huc hq heA hA hx hl
  have hk := mul_le_mul_of_nonneg_left h hw.le
  rw [← sub_nonneg]
  apply nonneg_of_mul_nonneg_right _ ht0
  convert sub_nonneg.mpr hk using 1
  field_simp
  ring

private theorem expected_barrier (A e : ℝ) (r b : ℕ) (u v t x : ℝ)
    (hu : u = r+1) (hv : v = b+1) (ht : t = u+v) (hx : x = v-u) :
    (u * barrier A e r (b+1) + v * barrier A e (r+1) b) / t =
    wt e (t-1) * (A * √(t-1) - H (r+1) (b+1) - (x-x/t)/16) := by
  unfold barrier
  push_cast
  rw [show (r:ℝ)+(b+1) = t-1 by linarith, show (r:ℝ)+1+b = t-1 by linarith,
      H_harmonic, show (r:ℝ)+b+2 = t by linarith]
  have ht0 : 0 < t := by have := Nat.cast_nonneg (α:=ℝ) r; have := Nat.cast_nonneg (α:=ℝ) b; linarith
  field_simp
  rw [hx, ht, hu, hv]
  ring

theorem barrier_super (A e : ℝ) (r b : ℕ) (hA : 0 ≤ A)
    (he : 0 < e) (he' : e ≤ 1/100) (heA : A*e ≤ 1/1024)
    (hx : (b:ℝ)-r ≤ 2*√((r:ℝ)+b+2)) :
    ((r+1 : ℝ) * barrier A e r (b+1) + (b+1 : ℝ) * barrier A e (r+1) b) /
      (r+b+2 : ℝ) ≤ barrier A e (r+1) (b+1) := by
  rw [expected_barrier _ _ _ _ _ _ _ ((b:ℝ)-r) rfl rfl (by ring) (by ring)]
  conv_rhs => unfold barrier
  push_cast
  rw [show (r:ℝ)+1+(b+1)=r+b+2 by ring, show (b:ℝ)+1-(r+1)=b-r by ring]
  have ht : (2:ℝ) ≤ (r:ℝ)+b+2 := by norm_num; positivity
  refine drift _ _ _ _ _ ht hA he he' heA hx (H_pos _ _).le ?_
  exact H_lower_central _ _ _ _ (by push_cast; ring) (by push_cast; ring) (by linarith)

theorem barrier_lower (A e : ℝ) (r b : ℕ) (he : 0 < e) (he' : e ≤ 1/100)
    (ht : 1 ≤ (r+b:ℝ))
    (hH : H r b ≤ (A-2)*√(r+b : ℝ)) (hx : (b:ℝ)-r ≤ 3*√(r+b : ℝ)) :
    1 / √(r+b:ℝ) ≤ barrier A e r b := by
  have hp : (0:ℝ) < r+b := by linarith
  have h := wt_lower he he' ht
  have hw : 0 < wt e (r+b : ℝ) := wt_pos hp
  have hs := Real.sqrt_pos.mpr hp
  change _ ≤ wt e (r+b : ℝ) * _
  calc
    _ = 1 / (r+b : ℝ) * √(r+b:ℝ) := by field_simp; nlinarith [Real.sq_sqrt hp.le]
    _ ≤ wt e (r+b : ℝ) * √(r+b:ℝ) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hw.le

theorem barrier_upper (A e : ℝ) (r b : ℕ)
    (ht : 0 < (r+b : ℝ)) (hx : -(3*√(r+b:ℝ)) ≤ (b:ℝ)-r) :
    barrier A e r b ≤ (A+1) * (r+b:ℝ)^(-e) := by
  have hw : 0 < wt e (r+b : ℝ) := wt_pos ht
  have hs := Real.sqrt_pos.mpr ht
  apply (mul_le_mul_of_nonneg_left (show A * √(r+b:ℝ) - H r b - ((b:ℝ)-r)/16 ≤
      (A+1) * √(r+b:ℝ) by linarith [H_pos r b]) hw.le).trans_eq
  unfold wt
  field_simp

end RedCard

end

-- Gap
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

-- Boundary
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

-- Comparison
/-! A deterministic comparison principle for the error in the actual game. -/
noncomputable section
namespace RedCard
open Real

theorem D_step_max (l : ℝ) (r b : ℕ) :
    D l (r+1) (b+1) = max ((b:ℝ)-r-l*H (r+1) (b+1))
      (((r+1 : ℝ)* D l r (b+1) + (b+1 : ℝ)* D l (r+1) b)/(r+b+2 : ℝ)) := by
  unfold D
  rw [V, sub_eq_add_neg, max_add, H_harmonic]
  congr 1; ring

private theorem next_sqrt {t : ℝ} (ht : 16 < t) :
    3 < √(t-1) ∧ √t ≤ √(t-1)+1 := by
  have a := Real.sq_sqrt (by linarith : 0 ≤ t-1)
  have b := Real.sqrt_nonneg (t-1)
  have c := Real.sq_sqrt (by linarith : 0 ≤ t)
  constructor <;> nlinarith

/-- All estimates are statewise. No optional stopping hypotheses are needed. -/
theorem compare_game (a l : ℝ) (ha : 0 < a) (ha' : a < 1)
    (E : ℕ → ℕ → ℝ)
    (small : ∀ r b : ℕ, 1 ≤ (r+b:ℝ) → (r+b:ℝ) ≤ 16 →
      (b:ℝ)-r ≤ 3*√(r+b:ℝ) → |D l r b| ≤ E r b)
    (axis : ∀ r : ℕ, 16 < (r:ℝ) → |D l r 0| ≤ E r 0)
    (top : ∀ r b : ℕ, 16 < (r+b:ℝ) → (b:ℝ)-r ≤ 3*√(r+b:ℝ) →
      (b:ℝ)-r-l*H r b ≤ E r b)
    (bottom : ∀ r b : ℕ, 16 < (r+b:ℝ) → a*√(r+b:ℝ) ≤ (b:ℝ)-r →
      (b:ℝ)-r ≤ a*√(r+b:ℝ)+2 → l*H r b-((b:ℝ)-r) ≤ E r b)
    (step : ∀ r b : ℕ, (b:ℝ)-r ≤ 2*√(r+b+2:ℝ) →
      ((r+1 : ℝ)*E r (b+1) + (b+1 : ℝ)*E (r+1) b)/(r+b+2 : ℝ) ≤ E (r+1) (b+1))
    (r b : ℕ) (ht : 1 ≤ (r+b:ℝ)) :
    ((b:ℝ)-r ≤ 3*√(r+b:ℝ) → D l r b ≤ E r b) ∧
    ((b:ℝ)-r ≤ a*√(r+b:ℝ)+2 → -D l r b ≤ E r b) := by
  induction r generalizing b with
  | zero =>
    by_cases h : (0:ℕ) + (b:ℝ) ≤ 16
    · have hsmall := small 0 b ht h
      have hs := Real.one_le_sqrt.mpr ht
      constructor
      · exact fun hb => (le_abs_self _).trans (hsmall hb)
      · intro hb
        exact (neg_le_abs _).trans (hsmall (by nlinarith))
    · have hs : √(↑(0:ℕ) + (b:ℝ)) * 3 < (b:ℝ) := by
        have hb := Real.sq_sqrt (show (0:ℝ) ≤ ↑(0:ℕ)+(b:ℝ) by positivity)
        push_cast at *
        nlinarith
      have hs' := Real.one_le_sqrt.mpr ht
      constructor <;> intro hb <;> push_cast at * <;> nlinarith
  | succ r ih =>
    induction b with
    | zero =>
      have hh : |D l (r+1) 0| ≤ E (r+1) 0 := by
        rcases le_or_gt ((↑(r+1:ℕ):ℝ)+↑(0:ℕ)) 16 with h|h
        · exact small _ _ ht h (by rw [Nat.cast_zero, zero_sub]; exact le_trans (neg_nonpos.mpr (by positivity)) (by positivity))
        · exact axis _ (by simpa using h)
      exact ⟨fun _ => (le_abs_self _).trans hh, fun _ => (neg_le_abs _).trans hh⟩
    | succ b jh =>
      have hsm := small (r+1) (b+1) ht
      have htop := top (r+1) (b+1)
      have hbot := bottom (r+1) (b+1)
      have hstop := stop_high (r+1) (b+1)
      push_cast at ht hsm htop hbot hstop ⊢
      rw [show (r:ℝ)+1+(b+1)=r+b+2 by ring] at ht hsm htop hbot hstop ⊢
      rw [show (b:ℝ)+1-(r+1)=b-r by ring] at hsm htop hbot hstop ⊢
      have hs := Real.one_le_sqrt.mpr ht
      rcases le_or_gt ((r:ℝ)+b+2) 16 with h|h
      · constructor
        · exact fun hx => (le_abs_self _).trans (hsm h hx)
        · exact fun hx => (neg_le_abs _).trans (hsm h (by nlinarith))
      obtain ⟨h3,hsq⟩ := next_sqrt h
      have hi := ih (b+1) (by push_cast; linarith)
      have hj := jh (by push_cast; linarith)
      push_cast at hi hj
      rw [show (r:ℝ)+(b+1)=r+b+2-1 by ring] at hi
      rw [show (r:ℝ)+1+b=r+b+2-1 by ring] at hj
      have hp : (0:ℝ) < r+b+2 := by positivity
      have h1 : (0:ℝ) ≤ r+1 := by positivity
      have h2 : (0:ℝ) ≤ b+1 := by positivity
      constructor
      · intro hx
        have hh := htop h hx
        rcases le_or_gt (2*√((r:ℝ)+b+2)) ((b:ℝ)-r) with he|he
        · unfold D; rw [hstop he]; exact hh
        · rw [D_step_max]
          refine max_le hh (le_trans ?_ (step r b he.le))
          exact div_le_div_of_nonneg_right (add_le_add
            (mul_le_mul_of_nonneg_left (hi.1 (by linarith)) h1)
            (mul_le_mul_of_nonneg_left (hj.1 (by linarith)) h2)) hp.le
      · intro hx
        rcases le_or_gt (a*√((r:ℝ)+b+2)) ((b:ℝ)-r) with he|he
        · have hv := V_payoff (r+1) (b+1)
          push_cast at hv
          unfold D
          linarith [hbot h he hx]
        · rw [D_step_max]
          apply le_trans (neg_le_neg (le_max_right _ _))
          refine le_trans ?_ (step r b (by nlinarith))
          rw [← neg_div, neg_add, ← mul_neg, ← mul_neg]
          have haa := mul_le_mul_of_nonneg_left hsq ha.le
          exact div_le_div_of_nonneg_right (add_le_add
            (mul_le_mul_of_nonneg_left (hi.2 (by linarith)) h1)
            (mul_le_mul_of_nonneg_left (hj.2 (by linarith)) h2)) hp.le

end RedCard

end

-- Uniform
/-! Uniform comparison on an expanding band of states. -/
noncomputable section
namespace RedCard
open Real

private theorem red_axis (A e K a : ℝ) (r : ℕ) (hr : 16 < (r:ℝ)) (ha : IsContact a)
    (hA : 5 ≤ A) (he : 0 < e) (he' : e ≤ 1/100) (hK : 16 ≤ K) :
    |D (1-a^2) r 0| ≤ K * barrier A e r 0 := by
  have ht : 1 ≤ (r:ℝ) := by linarith
  have hl := wt_lower he he' ht
  have hw : 0 < wt e r := wt_pos (by linarith)
  have hs : 1 ≤ √(r:ℝ) := Real.one_le_sqrt.mpr ht
  have hbar : 1/16 ≤ barrier A e r 0 := by
    unfold barrier
    rw [H_zero, Nat.cast_zero, add_zero]
    calc
      _ = 1/(r:ℝ) * ((r:ℝ)/16) := by
        have hp : (0:ℝ)<r := by linarith
        field_simp
      _ ≤ wt e r * ((r:ℝ)/16) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) hw.le
  have hV : V r 0 = 0 := by cases r <;> simp [V]
  rw [D, hV, H_zero, mul_one, zero_sub, abs_neg, abs_le]
  have h0 := ha.1
  have h1 := ha.2.1
  have hk : 1 ≤ K * barrier A e r 0 := by nlinarith
  constructor <;> nlinarith

/-- Uniform power saving for every contact parameter. -/
theorem tube_estimate {a : ℝ} (ha : IsContact a) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1/100 ∧ ∃ B : ℝ, 0 < B ∧
    ∀ n : ℕ, 1 ≤ n → ∀ r b : ℕ, n ≤ r+b → |(b:ℝ)-r| ≤ √n/2+2 →
      |D (1-a^2) r b| ≤ B*(n:ℝ)^(-e) := by
  obtain ⟨C,hC,bd⟩ := boundary_data ha
  obtain ⟨F,hF,sm⟩ := small_constant (l:=1-a^2)
  let A := C+2
  let e := 1/(1024*A)
  let K := F+C+16
  have hA : 5 ≤ A := by unfold A; linarith
  have hA0 : 0 < A := by linarith
  have he : 0 < e := by unfold e; positivity
  have he' : e ≤ 1/100 := by unfold e; rw [div_le_iff₀ (by positivity)]; linarith
  have heA : A*e ≤ 1/1024 := by unfold e; field_simp; norm_num
  have hK : 16 ≤ K := by unfold K; linarith
  have hK0 : 0 < K := by linarith
  let E (r b : ℕ) := K * barrier A e r b
  have lower (r b : ℕ) (ht : 1 ≤ (r+b:ℝ)) (hx : (b:ℝ)-r ≤ 3*√(r+b:ℝ)) :
      K / √(r+b:ℝ) ≤ E r b := by
    have hu := (bd r b ht hx).1
    rw [show K / √(r+b:ℝ) = K * (1 / √(r+b:ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left (barrier_lower A e r b he he' ht
      (by unfold A; linarith) hx) hK0.le
  have upper (r b : ℕ) (ht : 1 ≤ (r+b:ℝ)) (hx : (b:ℝ)-r ≤ 3*√(r+b:ℝ)) :
      C / √(r+b:ℝ) ≤ E r b :=
    le_trans (div_le_div_of_nonneg_right (by unfold K; linarith)
      (Real.sqrt_nonneg _)) (lower r b ht hx)
  have hsmall : ∀ r b : ℕ, 1 ≤ (r+b:ℝ) → (r+b:ℝ) ≤ 16 →
      (b:ℝ)-r ≤ 3*√(r+b:ℝ) → |D (1-a^2) r b| ≤ E r b := by
    intro r b ht hu hx
    apply (sm r b ht hu).trans
    exact le_trans (div_le_div_of_nonneg_right (by unfold K; linarith)
      (Real.sqrt_nonneg _)) (lower r b ht hx)
  have htop : ∀ r b : ℕ, 16 < (r+b:ℝ) → (b:ℝ)-r ≤ 3*√(r+b:ℝ) →
      (b:ℝ)-r-(1-a^2)*H r b ≤ E r b := by
    intro r b ht hx
    have hp : 1 ≤ (r+b:ℝ) := by linarith
    exact (bd r b hp hx).2.1.trans (upper r b hp hx)
  have hbot : ∀ r b : ℕ, 16 < (r+b:ℝ) → a*√(r+b:ℝ) ≤ (b:ℝ)-r →
      (b:ℝ)-r ≤ a*√(r+b:ℝ)+2 → (1-a^2)*H r b-((b:ℝ)-r) ≤ E r b := by
    intro r b ht hx hy
    have hp : 1 ≤ (r+b:ℝ) := by linarith
    have hz : (b:ℝ)-r ≤ 3*√(r+b:ℝ) := by nlinarith [Real.one_le_sqrt.mpr hp, ha.2.1]
    exact ((bd r b hp hz).2.2 hx hy).trans (upper r b hp hz)
  have hstep : ∀ r b : ℕ, (b:ℝ)-r ≤ 2*√(r+b+2:ℝ) →
      ((r+1 : ℝ)*E r (b+1) + (b+1 : ℝ)*E (r+1) b)/(r+b+2 : ℝ) ≤ E (r+1) (b+1) := by
    intro r b hx
    have hs := barrier_super A e r b hA0.le he he' heA hx
    apply le_trans _ (mul_le_mul_of_nonneg_left hs hK0.le)
    unfold E
    exact le_of_eq (by ring)
  refine ⟨e,he,he',K*(A+1),by positivity,?_⟩
  intro n hn r b ht hx
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (n:ℝ) ≤ r+b := by exact_mod_cast ht
  have ht1 := hn1.trans hn2
  have hs := Real.sqrt_le_sqrt hn2
  have ha0 := ha.large
  have hx1 := abs_le.mp hx
  have hs1 := Real.one_le_sqrt.mpr ht1
  have hx' : |(b:ℝ)-r| ≤ 3*√(r+b:ℝ) := by linarith
  have hxa : (b:ℝ)-r ≤ a*√(r+b:ℝ)+2 := by nlinarith [hx1.2]
  obtain ⟨hi,hj⟩ := compare_game a (1-a^2) ha.1 ha.2.1 E hsmall
    (fun r hr => red_axis A e K a r hr ha hA he he' hK) htop hbot hstep r b ht1
  have hle : |D (1-a^2) r b| ≤ E r b :=
    abs_le.mpr ⟨by linarith [hj hxa], hi (abs_le.mp hx').2⟩
  apply hle.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hK0.le
  refine (barrier_upper A e r b (by linarith) (abs_le.mp hx').1).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
    (by linarith) hn2 (by linarith)) (by positivity)

end RedCard

end

-- Offset
/-! Assemble the game estimates, first with a pair of fixed nonnegative
offsets and then with a single signed offset. -/
noncomputable section
namespace RedCard
open Real

theorem expansion_exists {a : ℝ} (ha : IsContact a) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1/100 ∧ Expansion a e := by
  obtain ⟨e,he,he',B,hB,tube⟩ := tube_estimate ha
  obtain ⟨L,strict⟩ := strict_tube ha B
  refine ⟨e,he,he',?_⟩
  intro i j
  let l := 1-a^2
  have hl : 0 < l := by unfold l; nlinarith [ha.1, ha.2.1]
  obtain ⟨G,hG,N,grad⟩ := fixed_gradient l i j
  obtain ⟨P,hP,T,prof⟩ := fixed_profile i j
  let q := l * √π * (((i:ℝ)-j)^2 + (i:ℝ)+j) / 4
  let R := G*B+l*P
  have hq : 0 ≤ q := by unfold q; positivity
  have hR : 0 < R := by unfold R; positivity
  refine ⟨R+B+l*2+q, by positivity, max 1 (max T (max L N)), ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := by omega
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn1
  have hn0 : 0 < (n:ℝ) := by linarith
  have hs : 1 ≤ √n := Real.one_le_sqrt.mpr hn'
  have hs0 : 0 < √n := by positivity
  let w := (n:ℝ)^(-e)
  have hw : 0 < w := by unfold w; positivity
  have hw1 : w ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn' (by linarith)
  have hwt : 1 / (n:ℝ) ≤ w / √n := wt_lower he he' hn'
  have hws : 1 / √n ≤ w := by
    exact (div_le_iff₀ hs0).mpr (by
      have hh := (div_le_div_iff₀ hn0 hs0).mp hwt
      have h := mul_le_mul_of_nonneg_right hh hs0.le
      apply le_of_mul_le_mul_right _ hn0
      rw [mul_assoc, ← sq, Real.sq_sqrt hn0.le, one_mul] at h
      linarith)
  have htube := tube n hn1
  have dg : |D l (n+i) (n+j) - D l n n| ≤ G * (B*w) / √n := by
    refine grad n (by omega) (B*w) (by positivity) htube ?_
    intro r b h1 h2
    exact strict n (by omega) r b h1 h2
      ((htube r b h1 h2).trans (mul_le_of_le_one_right hB.le hw1))
  have pr := prof n (by omega)
  have diag : |D l n n| ≤ B*w := htube n n (by omega) (by
    rw [sub_self, abs_zero]; positivity)
  have hab : |game n n - l*√π*√n| ≤ (B+l*2)*w := by
    rw [show game n n - l*√π*√n = D l n n + l*(H n n - √π*√n) by
      unfold D game; ring]
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_of_pos hl]
    refine (add_le_add diag (mul_le_mul_of_nonneg_left (H_approx n hn1) hl.le)).trans ?_
    linear_combination 2 * (mul_le_mul_of_nonneg_left hws hl.le)
  let d := game (n+i) (n+j) - game n n - a^2*((i:ℝ)-j)
  have hinc : |d - q/√n| ≤ R*w/√n := by
    have hid : d - q/√n = (D l (n+i) (n+j) - D l n n) +
        l*(H (n+i) (n+j) - H n n - ((j:ℝ)-i) -
          √π * (((j:ℝ)-i)^2 + (i:ℝ) + j) / (4 * √n)) := by
      unfold d q D game l
      push_cast
      ring
    rw [hid]
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_of_pos hl]
    refine (add_le_add dg (mul_le_mul_of_nonneg_left pr hl.le)).trans ?_
    have hpp := mul_le_mul_of_nonneg_left hwt (mul_pos hl hP).le
    unfold R
    linear_combination hpp
  have hinc' : |d - q/√n| ≤ R*w :=
    hinc.trans (div_le_self (by positivity) hs)
  constructor
  · have hid : game (n+i) (n+j) - (1-a^2)*√π*√n - a^2*((i:ℝ)-j) =
        (d-q/√n) + (game n n - l*√π*√n) + q/√n := by unfold d l; ring
    rw [hid]
    apply (abs_add_le ..).trans
    rw [abs_of_nonneg (div_nonneg hq hs0.le)]
    refine (add_le_add_left ((abs_add_le ..).trans (add_le_add hinc' hab)) _).trans ?_
    linear_combination (mul_le_mul_of_nonneg_left hws hq)
  · change |d - _| ≤ _
    rw [show (1-a^2)*√π*(((i:ℝ)-j)^2+(i:ℝ)+j)/(4*√n) = q/√n by unfold q l; ring]
    refine hinc.trans ?_
    apply div_le_div_of_nonneg_right _ hs0.le
    exact mul_le_mul_of_nonneg_right (by linarith) hw.le

/-- The two estimates of the draft, with the O constants and cutoff
explicitly quantified. The same positive exponent works for every d. -/
theorem signed_expansion {a : ℝ} (ha : IsContact a) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1/100 ∧ ∀ d : ℤ,
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 ≤ (n:ℤ)+d ∧
      |game ((n:ℤ)+d).toNat n - (1-a^2)*Real.sqrt Real.pi*Real.sqrt n - a^2*d| ≤ K*(n:ℝ)^(-e) ∧
      |game ((n:ℤ)+d).toNat n - game n n - a^2*d -
        (1-a^2)*Real.sqrt Real.pi*((d:ℝ)^2 + d)/(4*Real.sqrt n)| ≤ K*(n:ℝ)^(-e)/Real.sqrt n := by
  obtain ⟨e,he,he',hex⟩ := expansion_exists ha
  exact ⟨e,he,he',shift ha he he' hex⟩

end RedCard

end

-- Main
/-! The limiting gain and its first correction, as actual limits. -/
noncomputable section
namespace RedCard
open Filter Real Topology

/-- The expected incremental gain, in dollars, for an extra red card. -/
def gain (n : ℕ) := game (n+1) n - game n n

theorem gain_correction {a : ℝ} (ha : IsContact a) :
    Tendsto (fun n : ℕ => √n * (gain n - a^2))
      atTop (𝓝 ((1-a^2)*√π/2)) := by
  obtain ⟨e,he,_,h⟩ := expansion_exists ha
  obtain ⟨K,hK,N,hN⟩ := h 1 0
  have hw : Tendsto (fun n : ℕ => K*(n:ℝ)^(-e)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop he |>.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul K
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hw
  · exact Eventually.of_forall fun _ => norm_nonneg _
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hs : 0 < √n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hk := (hN n (by omega)).2
  rw [Nat.add_zero] at hk
  push_cast at hk
  rw [le_div_iff₀ hs, ← abs_of_pos hs, ← abs_mul] at hk
  rw [abs_of_pos hs, Nat.add_zero] at hk
  rw [Real.norm_eq_abs]
  apply le_trans _ hk
  apply le_of_eq
  congr 1
  unfold gain
  field_simp
  ring_nf

theorem gain_limit {a : ℝ} (ha : IsContact a) :
    Tendsto gain atTop (𝓝 (a^2)) := by
  have ht := (gain_correction ha).div_atTop
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have h := ht.add_const (a^2)
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < √n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  change √n * (gain n - a^2) / √n + a^2 = gain n
  field_simp
  ring

/-- No hypothesis on the parameter is needed here. -/
theorem extra_red_card :
    ∃ a : ℝ, IsContact a ∧ (∀ b : ℝ, IsContact b → b = a) ∧
      (0.70547 < a^2 ∧ a^2 < 0.70548) ∧
      Tendsto gain atTop (𝓝 (a^2)) ∧
      Tendsto (fun n : ℕ => √n * (gain n - a^2)) atTop (𝓝 ((1-a^2)*√π/2)) := by
  obtain ⟨a,ha,hu⟩ := existsUnique_contact
  exact ⟨a,ha,hu,cents ha,gain_limit ha,gain_correction ha⟩

end RedCard

end

-- Stopped
/-!
# Expectations at the optimal stop

The game uses the stop-on-ties convention. We recurse directly over the
two remaining counts, keeping all expectations finite. This gives a
finite-deck version of optional stopping without any limiting argument.
-/

noncomputable section
namespace RedCard
open Real

/-- The expected value of a draw with r+1 reds and b+1 blacks remaining. -/
def drawAverage (r b : ℕ) (u v : ℝ) : ℝ :=
  ((r + 1 : ℝ) * u + (b + 1 : ℝ) * v) / (r + b + 2 : ℝ)

/-- Expected value of g evaluated at the remaining red and black counts when
the optimal player stops. All remaining reds are drawn in a red-only deck. -/
def stopped (g : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, b => g 0 b
  | _ + 1, 0 => g 0 0
  | r + 1, b + 1 =>
      if (b : ℝ) - r < V (r + 1) (b + 1) then
        drawAverage r b (stopped g r (b + 1)) (stopped g (r + 1) b)
      else g (r + 1) (b + 1)

private theorem payoff_of_stop {r b : ℕ}
    (h : ¬ (b : ℝ) - r < V (r + 1) (b + 1)) :
    V (r + 1) (b + 1) = ((b + 1 : ℕ) : ℝ) - (r + 1 : ℕ) := by
  refine le_antisymm ?_ (V_payoff _ _)
  push_cast
  linarith

private theorem stopped_identification (g f : ℕ → ℕ → ℝ)
    (hstop : ∀ r b, V r b = (b : ℝ) - r → g r b = f r b)
    (hred : ∀ r, g 0 0 = f (r + 1) 0)
    (hstep : ∀ r b : ℕ, (b : ℝ) - r < V (r + 1) (b + 1) →
      f (r + 1) (b + 1) = drawAverage r b (f r (b + 1)) (f (r + 1) b))
    (r b : ℕ) : stopped g r b = f r b := by
  induction r generalizing b with
  | zero =>
    rw [stopped]
    exact hstop 0 b (by simp [V])
  | succ r ih =>
    induction b with
    | zero => rw [stopped, hred]
    | succ b jh =>
      rw [stopped]
      split
      next h => rw [ih, jh, hstep r b h]
      next h => exact hstop _ _ (payoff_of_stop h)

/-- The stopped surplus has expected value V. For a balanced initial deck
this is also the expected payoff. -/
theorem stopped_mean (r b : ℕ) :
    stopped (fun i j => (j : ℝ) - i) r b = V r b :=
  stopped_identification _ V (fun _ _ h => h.symm) (by intro i; simp [V])
    (fun _ _ h => V_continues h) r b

/-- H is unchanged in expectation at the optimal stop. -/
theorem stopped_H (r b : ℕ) : stopped H r b = H r b :=
  stopped_identification H H (fun _ _ _ => rfl) (by intro i; simp)
    (fun i j _ => H_harmonic i j) r b

/-- The second conserved quantity, t + x H. -/
def timeSurplus (r b : ℕ) : ℝ := ((r : ℝ) + b) + ((b : ℝ) - r) * H r b

private theorem timeSurplus_step (r b : ℕ) :
    timeSurplus (r + 1) (b + 1) =
      drawAverage r b (timeSurplus r (b + 1)) (timeSurplus (r + 1) b) := by
  have hr := H_add_red r (b + 1)
  have hb : H (r + 1) (b + 1) = _ := H.eq_2 _ _
  unfold timeSurplus drawAverage
  push_cast at hr hb ⊢
  rw [show (r : ℝ) + (b + 1) + 1 = r + b + 2 by ring] at hr
  rw [show (r : ℝ) + 1 + b + 1 = r + b + 2 by ring] at hb
  field_simp at hr hb ⊢
  linear_combination ((b : ℝ) - r + 1) / 2 * hr + ((b : ℝ) - r - 1) / 2 * hb

theorem stopped_time (r b : ℕ) :
    stopped (fun i j => ((i : ℝ) + j) + ((j : ℝ) - i) * H i j) r b =
      ((r : ℝ) + b) + ((b : ℝ) - r) * H r b :=
  stopped_identification timeSurplus timeSurplus (fun _ _ _ => rfl)
    (by intro i; simp [timeSurplus]) (fun i j _ => timeSurplus_step i j) r b

/-- A comparison at both children passes to their weighted average.
No sign hypothesis on p, q, C or l is required. -/
private theorem mix_bound (r b : ℕ) {q p C l u v w y u' v' w' y' : ℝ}
    (hr : |u - q * v| ≤ p * (C + l * w - y))
    (hb : |u' - q * v'| ≤ p * (C + l * w' - y')) :
    |drawAverage r b u u' - q * drawAverage r b v v'| ≤
      p * (C + l * drawAverage r b w w' - drawAverage r b y y') := by
  let R : ℝ := (r : ℝ) + 1
  let B : ℝ := (b : ℝ) + 1
  let t : ℝ := (r : ℝ) + b + 2
  have hr0 : 0 < R := by unfold R; positivity
  have hb0 : 0 < B := by unfold B; positivity
  have ht0 : 0 < t := by unfold t; positivity
  calc
    _ = |(R * (u - q * v) + B * (u' - q * v')) / t| := by
      unfold drawAverage R B t
      congr 1
      ring
    _ ≤ (R * (p * (C + l * w - y)) + B * (p * (C + l * w' - y'))) / t := by
      rw [abs_div, abs_of_pos ht0]
      apply div_le_div_of_nonneg_right _ ht0.le
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul B, abs_of_pos hr0, abs_of_pos hb0]
      exact add_le_add (mul_le_mul_of_nonneg_left hr hr0.le) (mul_le_mul_of_nonneg_left hb hb0.le)
    _ = _ := by
      unfold drawAverage R B t
      field_simp
      ring

/-- After a continuation the two children remain inside the wider strip,
even if the next draw crosses the optimal boundary. -/
private theorem children_strip (r b : ℕ) (h : (b : ℝ) - r < V (r + 1) (b + 1)) :
    ((b + 1 : ℕ) : ℝ) - r ≤ 4 * √((r : ℝ) + (b + 1 : ℕ)) ∧
      (b : ℝ) - (r + 1 : ℕ) ≤ 4 * √(((r + 1 : ℕ) : ℝ) + b) := by
  have hprev : (b : ℝ) - r < 2 * √((r : ℝ) + b + 2) := by
    by_contra! hhigh
    have hc := stop_high (r + 1) (b + 1) (by
      push_cast
      rw [show (r : ℝ) + 1 + (b + 1) = r + b + 2 by ring]
      linarith)
    push_cast at hc
    linarith
  have h1 : 1 ≤ √((r : ℝ) + b + 1) := Real.one_le_sqrt.mpr (by
    linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) b])
  have h2 : √((r : ℝ) + b + 2) ≤ 3 / 2 * √((r : ℝ) + b + 1) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) b]
  push_cast
  rw [show (r : ℝ) + (b + 1) = r + b + 1 by ring,
      show (r : ℝ) + 1 + b = r + b + 1 by ring]
  constructor <;> linarith

private theorem stopped_compare (m : ℕ) (q p C l : ℝ) (g j k u : ℕ → ℕ → ℝ)
    (h : ∀ r b : ℕ, r + b ≤ m + m → r ≤ b → (b : ℝ) - r ≤ 4 * √(r + b : ℝ) →
      |g r b - q * j r b| ≤ p * (C + l * k r b - u r b))
    (r b : ℕ) (ht : r + b ≤ m + m) (hx : (b : ℝ) - r ≤ 4 * √(r + b : ℝ)) :
    |stopped g r b - q * stopped j r b| ≤
      p * (C + l * stopped k r b - stopped u r b) := by
  induction r generalizing b with
  | zero =>
    simp only [stopped]
    exact h 0 b ht (Nat.zero_le _) hx
  | succ r ih =>
    induction b with
    | zero =>
      simp only [stopped]
      exact h 0 0 (by omega) le_rfl (by simp)
    | succ b jh =>
      simp only [stopped]
      by_cases hc : (b : ℝ) - r < V (r + 1) (b + 1)
      · simp only [if_pos hc]
        obtain ⟨h₁, h₂⟩ := children_strip r b hc
        exact mix_bound r b (ih (b + 1) (by omega) h₁) (jh (by omega) h₂)
      · simp only [if_neg hc]
        have hv := V_nonneg (r + 1) (b + 1)
        rw [payoff_of_stop hc] at hv
        have hbr : r + 1 ≤ b + 1 := by exact_mod_cast sub_nonneg.mp hv
        exact h _ _ ht hbr hx

/-- A pointwise estimate at reachable terminal states bounds the second
moment for a balanced deck. The conserved quantities can be evaluated
at the initial state, leaving only the second moment as an expectation. -/
theorem stopped_bound (m : ℕ) (q p C l : ℝ)
    (h : ∀ r b : ℕ, r + b ≤ m + m → r ≤ b → (b : ℝ) - r ≤ 4 * Real.sqrt (r + b : ℝ) →
      |((b : ℝ) - r) ^ 2 - q * ((r + b : ℝ) + ((b : ℝ) - r) * H r b)| ≤
        p * (C + l * H r b - ((b : ℝ) - r))) :
    |stopped (fun r b => ((b : ℝ) - r) ^ 2) m m - q * ((m : ℝ) + m)| ≤
      p * (C + l * H m m - V m m) := by
  have h₀ := stopped_compare m q p C l (fun i j => ((j : ℝ) - i) ^ 2)
    (fun i j => ((i : ℝ) + j) + ((j : ℝ) - i) * H i j) H (fun i j => (j : ℝ) - i)
    h m m le_rfl (by rw [sub_self]; positivity)
  rw [stopped_time, stopped_H, stopped_mean, sub_self, zero_mul, add_zero] at h₀
  exact h₀

/-- The expected squared displacement about u. At u = V this gives the
variance as the second raw moment less the squared mean. -/
theorem stopped_centered (r b : ℕ) (u : ℝ) :
    stopped (fun i j => (((j : ℝ) - i) - u) ^ 2) r b =
      stopped (fun i j => ((j : ℝ) - i) ^ 2) r b - 2 * u * V r b + u ^ 2 := by
  induction r generalizing b with
  | zero =>
    simp only [stopped, V, Nat.cast_zero]
    ring
  | succ r ih =>
    induction b with
    | zero =>
      simp only [stopped, V, Nat.cast_zero]
      ring
    | succ b jh =>
      simp only [stopped]
      by_cases hc : (b : ℝ) - r < V (r + 1) (b + 1)
      · simp only [if_pos hc]
        rw [ih, jh, V_continues hc]
        unfold drawAverage
        field_simp
        ring
      · simp only [if_neg hc]
        rw [payoff_of_stop hc]
        ring

end RedCard

end

-- VarianceGap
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

end

-- VarianceAlgebra
/-! A pointwise comparison of the squared payoff with the second
martingale, in terms of the same error that controls the first moment. -/
namespace RedCard

/-- At each possible stop the quadratic gap controls both factors of
the difference of squares. Here s is the square root of the remaining
deck size, and w is the fourth root of a bound on the initial size. -/
theorem variance_algebra {a K w s x h : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hk : 1 ≤ K) (hw : 1 ≤ w) (hs : 0 ≤ s) (hs' : s ≤ 2*w^2)
    (hx : 0 ≤ x) (hx' : x ≤ 4*s) (hr : 1 ≤ K + (1-a^2)*h - x)
    (hd : (x-a*s)^2 ≤ K*s*(K + (1-a^2)*h - x)) :
    |x^2 - (a^2*(1-a^2))*(s^2+x*h)| ≤ (100*K*w^3)*(K + (1-a^2)*h - x) := by
  let T := K + (1-a^2)*h - x
  have ht : 1 ≤ T := hr
  have ht0 : 0 < T := by linarith only [ht]
  have hk0 : 0 < K := by linarith only [hk]
  have hw0 : 0 < w := by linarith only [hw]
  have hkt : K ≤ K*T := le_mul_of_one_le_right hk0.le ht
  have htk : T ≤ K*T := le_mul_of_one_le_left ht0.le hk
  have hR : |T-K| ≤ K*T :=
    abs_le.mpr ⟨by linarith only [hkt, ht], by linarith only [htk, hk]⟩
  have hgap : |x-a*s| ≤ 2*K*w*T := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    have h1 : 1 ≤ K*T := hk.trans hkt
    have h2 : K*T ≤ 2*(K*T)^2 := by nlinarith only [h1]
    calc
      (x-a*s)^2 ≤ K*s*T := hd
      _ ≤ K*(2*w^2)*T := by gcongr
      _ = 2*w^2*(K*T) := by ring
      _ ≤ 2*w^2*(2*(K*T)^2) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (2*K*w*T)^2 := by ring
  have hsum : x+a*s ≤ 10*w^2 := by
    linarith only [hx', hs', mul_le_mul_of_nonneg_right ha'.le hs]
  have hxw : x ≤ 8*w^3 := by
    nlinarith only [hx', hs', le_mul_of_one_le_right (sq_nonneg w) hw]
  have haa : a^2 ≤ 1 := by nlinarith only [ha, ha']
  have hl : 0 ≤ 1-a^2 := sub_nonneg.mpr haa
  have hl' : 1-a^2 ≤ 1 := sub_le_self _ (sq_nonneg _)
  have hfirst : |(1-a^2) * (x-a*s) * (x+a*s)| ≤ 1 * (2*K*w*T) * (10*w^2) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hl, abs_of_nonneg (show 0 ≤ x+a*s by positivity)]
    exact mul_le_mul (mul_le_mul hl' hgap (abs_nonneg _) zero_le_one) hsum
      (by positivity) (by positivity)
  have hsecond : |a^2 * x * (T-K)| ≤ 1 * (8*w^3) * (K*T) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg hx]
    exact mul_le_mul (mul_le_mul haa hxw hx zero_le_one) hR
      (abs_nonneg _) (by positivity)
  calc
    _ = |(1-a^2) * (x-a*s) * (x+a*s) - a^2 * x * (T-K)| := by
      unfold T
      congr 1
      ring
    _ ≤ |(1-a^2) * (x-a*s) * (x+a*s)| + |a^2 * x * (T-K)| := abs_sub _ _
    _ ≤ 1 * (2*K*w*T) * (10*w^2) + 1 * (8*w^3) * (K*T) := add_le_add hfirst hsecond
    _ = 28 * (K*w^3*T) := by ring
    _ ≤ 100 * (K*w^3*T) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = (100*K*w^3)*T := by ring

end RedCard

-- VarianceEstimate
/-! The leading constant, a bound for the squared mean, and a
general conversion of a three-quarter power error to a limit. -/
noncomputable section
namespace RedCard
open Filter Real Topology

/-- Coefficient of the number of red-black pairs, in squared dollars. -/
def varianceRate (a : ℝ) : ℝ :=
  2*a^2*(1-a^2) - π*(1-a^2)^2

/-- A rational enclosure.  With l = 1 - a², the expression
2l - (2 + π)l² is decreasing throughout the interval used below. -/
theorem variance_digits {a : ℝ} (ha : IsContact a) :
    0.143038 < varianceRate a ∧ varianceRate a < 0.143040 := by
  obtain ⟨hl,hu⟩ := contact_interval ha
  let l := 1-a^2
  have hlo : 0.294527674224 ≤ l := by unfold l; nlinarith [ha.1]
  have hhi : l ≤ 0.294529354071 := by unfold l; nlinarith
  rw [show varianceRate a = 2*l - (2+π)*l^2 by unfold l varianceRate; ring]
  constructor
  · have h1 := mul_le_mul_of_nonneg_right Real.pi_lt_d6.le (sq_nonneg l)
    have h2 := mul_nonneg (sub_nonneg.mpr hhi)
      (show 0 ≤ (2+3.141593)*(l+0.294529354071)-2 by linarith)
    linarith only [h1,h2]
  · have h1 := mul_le_mul_of_nonneg_right Real.pi_gt_d6.le (sq_nonneg l)
    have h2 := mul_nonneg (sub_nonneg.mpr hlo)
      (show 0 ≤ (2+3.141592)*(l+0.294527674224)-2 by linarith)
    linarith only [h1,h2]

/-- At the balanced start a uniform bound B for the comparison error
already determines the square of the mean to order √m. -/
theorem square_mean_bound {l B : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1) (hB : 0 < B)
    (m : ℕ) (hm : 1 ≤ m) (hD : |D l m m| ≤ B) :
    |(V m m)^2 - π*l^2*m| ≤ (B*(B+6)+2)*√m := by
  have hs : 1 ≤ √m := Real.one_le_sqrt.mpr (by exact_mod_cast hm)
  have hh := H_pos m m
  have he : |V m m + l*H m m| ≤ (B+6)*√m := by
    rw [abs_of_nonneg (add_nonneg (V_nonneg _ _) (by positivity))]
    have hV := (abs_le.mp hD).2
    unfold D at hV
    have hu := (mul_le_of_le_one_left hh.le hl').trans (H_diag_le m hm)
    linarith only [hV,hu,le_mul_of_one_le_right hB.le hs]
  have h₁ := mul_le_mul hD he (abs_nonneg _) hB.le
  rw [← abs_mul] at h₁
  obtain ⟨hd,hu⟩ := H_sq_bounds m
  have h₂ : |l^2*((H m m)^2 - π*m)| ≤ 2*√m := by
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hd))]
    have hsq : l^2 ≤ 1 := by nlinarith
    have ht := mul_le_of_le_one_left (sub_nonneg.mpr hd) hsq
    linarith only [ht,hu,Real.pi_lt_four,hs]
  rw [show (V m m)^2 - π*l^2*m =
      D l m m * (V m m + l*H m m) + l^2*((H m m)^2 - π*m) by unfold D; ring]
  refine (abs_add_le ..).trans ((add_le_add h₁ h₂).trans ?_)
  exact le_of_eq (by ring)

theorem quarter_power (m : ℕ) : (√(√m))^3 = (m:ℝ)^(3/4:ℝ) := by
  have hm := Nat.cast_nonneg (α := ℝ) m
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hm,
    ← Real.rpow_mul_natCast hm]
  norm_num

theorem limit_of_variance_bound {f : ℕ → ℝ} {d C : ℝ}
    (h : ∀ m : ℕ, 1 ≤ m → |f m - d*m| ≤ C*(m:ℝ)^(3/4:ℝ)) :
    Tendsto (fun m : ℕ => f m / m) atTop (𝓝 d) := by
  have hw : Tendsto (fun n : ℕ => C*(n:ℝ)^(-(1/4:ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/4 by norm_num) |>.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hw
  · exact Eventually.of_forall fun _ => norm_nonneg _
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr hm
  rw [Real.norm_eq_abs, show f m / m - d = (f m - d*m)/m by field_simp,
    abs_div, abs_of_pos hp, show -(1/4:ℝ) = 3/4-1 by norm_num,
    Real.rpow_sub_one hp.ne', ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h m hm) hp.le

end RedCard

end

-- Variance
/-!
# Variance of the optimally stopped balanced urn

Voepel, *Experimental Results and Generalizations for the Stopping Problem
of Shepp's Urn*, Eq. (2.3) and Problem 3.2. The parameter m counts pairs.
Red pays +1 and black pays -1. On a tie the player stops.
-/
noncomputable section
namespace RedCard
open Filter Real Topology

/-- Starting with m of each colour, at a stop with i reds and j blacks the
payoff is (m-i) - (m-j) = j-i. Take its squared deviation from its own mean. -/
def urnVariance (m : ℕ) : ℝ :=
  let μ := stopped (fun i j => (j:ℝ)-i) m m
  stopped (fun i j => (((j:ℝ)-i)-μ)^2) m m

theorem urnVariance_eq (m : ℕ) :
    urnVariance m = stopped (fun i j => ((j:ℝ)-i)^2) m m - (V m m)^2 := by
  unfold urnVariance
  rw [stopped_mean]
  dsimp only
  rw [stopped_centered]
  ring

/-- After averaging the pointwise estimate, only the comparison error
at the initial deck remains. The other stopped terms are exact. -/
theorem balanced_second_moment {a : ℝ} (ha : IsContact a) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ m : ℕ, 1 ≤ m →
      |stopped (fun r b => ((b:ℝ)-r)^2) m m - (a^2*(1-a^2))*((m:ℝ)+m)| ≤
        (100*K*(m:ℝ)^(3/4:ℝ))*(K - D (1-a^2) m m) := by
  obtain ⟨K,hK,gap⟩ := variance_gap ha
  refine ⟨K,hK,?_⟩
  intro m hm
  rw [← quarter_power, show K - D (1-a^2) m m =
      K + (1-a^2)*H m m - V m m by unfold D; ring]
  apply stopped_bound
  intro r b ht hr hx
  obtain ⟨hR,hg⟩ := gap r b hr hx
  have hw : 1 ≤ √(√m) := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (by exact_mod_cast hm))
  have hs : √(r+b:ℝ) ≤ 2*(√(√m))^2 := by
    rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hh : (r:ℝ)+b ≤ (m:ℝ)+m := by exact_mod_cast ht
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hb := variance_algebra ha.1 ha.2.1 hK hw (Real.sqrt_nonneg _) hs
    (sub_nonneg.mpr (Nat.cast_le.mpr hr)) hx hR hg
  rw [Real.sq_sqrt (by positivity : 0 ≤ (r+b:ℝ))] at hb
  exact hb

/-- A single error constant works for every nonempty balanced deck. -/
theorem variance_bound {a : ℝ} (ha : IsContact a) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      |urnVariance m - varianceRate a * m| ≤ C * (m:ℝ)^(3/4:ℝ) := by
  obtain ⟨K,hK,hsecond⟩ := balanced_second_moment ha
  obtain ⟨e,he,_,B,hB,tube⟩ := tube_estimate ha
  have hk : 0 < K := by linarith
  have hl : 0 ≤ 1 - a^2 := by nlinarith [ha.1,ha.2.1]
  refine ⟨100*K*(K+B) + (B*(B+6)+2), by positivity, ?_⟩
  intro m hm
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hD : |D (1-a^2) m m| ≤ B :=
    (tube m hm m m (by omega) (by rw [sub_self,abs_zero]; positivity)).trans
      (mul_le_of_le_one_right hB.le (Real.rpow_le_one_of_one_le_of_nonpos hm' (by linarith)))
  have hb := square_mean_bound hl (by nlinarith) hB m hm hD
  have hp : √m ≤ (m:ℝ)^(3/4:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hm' (by norm_num)
  have hc : K - D (1-a^2) m m ≤ K + B := by linarith [(abs_le.mp hD).1]
  have h₁ := (hsecond m hm).trans (mul_le_mul_of_nonneg_left hc (by positivity))
  have h₂ := hb.trans (mul_le_mul_of_nonneg_left hp (by positivity))
  rw [urnVariance_eq, varianceRate]
  rw [show ∀ x y : ℝ, x - y - (2*a^2*(1-a^2)-π*(1-a^2)^2)*m =
      (x - (a^2*(1-a^2))*((m:ℝ)+m)) - (y - π*(1-a^2)^2*m) by intros; ring]
  exact (abs_sub ..).trans ((add_le_add h₁ h₂).trans (le_of_eq (by ring)))

theorem variance_limit {a : ℝ} (ha : IsContact a) :
    Tendsto (fun m : ℕ => urnVariance m / m) atTop (𝓝 (varianceRate a)) := by
  obtain ⟨_,_,h⟩ := variance_bound ha
  exact limit_of_variance_bound h

/-- Voepel's Problem 3.2. The limiting variance per pair is positive,
and the error in the unscaled variance is O(m^(3/4)). -/
theorem voepel_3_2 :
    ∃ a : ℝ, IsContact a ∧ (∀ b : ℝ, IsContact b → b = a) ∧
      (0.143038 < varianceRate a ∧ varianceRate a < 0.143040) ∧
      Tendsto (fun m : ℕ => urnVariance m / m) atTop (𝓝 (varianceRate a)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
        |urnVariance m - varianceRate a * m| ≤ C * (m:ℝ)^(3/4:ℝ) := by
  obtain ⟨a,ha,hu⟩ := existsUnique_contact
  exact ⟨a,ha,hu,variance_digits ha,variance_limit ha,variance_bound ha⟩

end RedCard

end

-- Voepel
/-!
# Relating the stopped surplus to the payoff recursion in Voepel

This file uses a test function of the payout, so it avoids any use of
generating functions or differentiation. A red adds one to the payout.
Voepel's m counts negative balls and p counts positive ones. Our order
is r = p and b = m. We draw exactly when taking one more draw and
continuing optimally has strictly positive expected additional value.
-/
noncomputable section
namespace RedCard
open Filter Real Topology

/-- Expected extra profit from committing to one more draw, then playing
optimally. Both colours are present, in counts r+1 and b+1. -/
def oneDraw (r b : ℕ) : ℝ :=
  drawAverage r b (1 + game r (b+1)) (game (r+1) b - 1)

/-- The payoff version of the recurrence in Voepel, Eq. (2.3).
The test function is evaluated on actual total profit from this deck.
If only red cards remain, cash all of them. If only black remain, stop.
At equality the expected additional gain is zero and play ends. -/
def payoffExpectation : ℕ → ℕ → (ℝ → ℝ) → ℝ
  | 0, _, f => f 0
  | r+1, 0, f => f ((r:ℝ)+1)
  | r+1, b+1, f =>
    if 0 < oneDraw r b then
      drawAverage r b (payoffExpectation r (b+1) (fun u => f (1+u)))
        (payoffExpectation (r+1) b (fun u => f (u-1)))
    else f 0

/-- Strict positivity of the additional draw is exactly the continuation
test of the shifted value recursion. -/
theorem oneDraw_pos (r b : ℕ) :
    0 < oneDraw r b ↔ (b:ℝ)-r < V (r+1) (b+1) := by
  have he : game (r+1) (b+1) = max 0 (oneDraw r b) := bellman r b
  rw [← show 0 < game (r+1) (b+1) ↔ 0 < oneDraw r b by
    rw [he,lt_max_iff]; simp]
  unfold game
  push_cast
  constructor <;> intro h <;> linarith

/-- The two ways of tracking profit agree for every test function,
including nonlinear ones, and for all initial colour counts. -/
theorem payoff_eq_stopped (r b : ℕ) (f : ℝ → ℝ) :
    payoffExpectation r b f =
      stopped (fun i j => f (((r:ℝ)-b) + ((j:ℝ)-i))) r b := by
  induction r generalizing b f with
  | zero => simp [payoffExpectation,stopped]
  | succ r ih =>
    induction b generalizing f with
    | zero => simp [payoffExpectation,stopped]
    | succ b jh =>
      rw [payoffExpectation, stopped]
      by_cases h : 0 < oneDraw r b
      · rw [if_pos h, if_pos ((oneDraw_pos r b).mp h), ih, jh]
        apply congrArg₂ (drawAverage r b)
        · apply congrArg (fun g => stopped g r (b+1))
          funext i j
          apply congrArg f
          push_cast
          ring
        · apply congrArg (fun g => stopped g (r+1) b)
          funext i j
          apply congrArg f
          push_cast
          ring
      · rw [if_neg h, if_neg (mt (oneDraw_pos r b).mpr h)]
        apply congrArg f
        ring

/-- The direct recursion recovers the optimal expected value. -/
theorem payoff_mean (r b : ℕ) :
    payoffExpectation r b (fun u => u) = game r b := by
  have shift (i j : ℕ) (c : ℝ) :
      stopped (fun v w => c + ((w:ℝ)-v)) i j = c + V i j := by
    induction i generalizing j with
    | zero => simp [stopped,V]
    | succ i hi =>
      induction j with
      | zero => simp [stopped,V]
      | succ j hj =>
        rw [stopped]
        split
        next h =>
          rw [hi, hj, V_continues h]
          unfold drawAverage
          field_simp
          ring
        next h =>
          have hv := V_payoff (i+1) (j+1)
          push_cast at hv ⊢
          linarith
  rw [payoff_eq_stopped,shift]
  rfl

/-- Central second moment of the payout from a balanced deck. -/
def voepelVariance (m : ℕ) : ℝ :=
  let μ := payoffExpectation m m (fun u => u)
  payoffExpectation m m (fun u => (u - μ)^2)

theorem voepelVariance_eq (m : ℕ) : voepelVariance m = urnVariance m := by
  unfold voepelVariance urnVariance
  simp only [payoff_eq_stopped,sub_self,zero_add]

/-- Problem 3.2 expressed directly in terms of Voepel's payoff recursion. -/
theorem voepel_formula :
    ∃ a : ℝ, IsContact a ∧ (∀ b : ℝ, IsContact b → b = a) ∧
      (0.143038 < varianceRate a ∧ varianceRate a < 0.143040) ∧
      Tendsto (fun m : ℕ => voepelVariance m / m) atTop (𝓝 (varianceRate a)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
        |voepelVariance m - varianceRate a * m| ≤ C * (m:ℝ)^(3/4:ℝ) := by
  simpa only [voepelVariance_eq] using voepel_3_2

end RedCard

end

-- RedCard
/-! Entry point. Complete statement using the public recurrence. -/
namespace RedCard
open Real

/-- Two quantitative error estimates with a common, strictly positive exponent.
The constants and cutoff may depend on the fixed signed offset d. -/
theorem card_game :
    ∃ a : ℝ, IsContact a ∧ (∀ b : ℝ, IsContact b → b = a) ∧
    (0.70547 < a^2 ∧ a^2 < 0.70548) ∧
    ∃ e : ℝ, 0 < e ∧ e ≤ 1/100 ∧ ∀ d : ℤ,
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 ≤ (n:ℤ)+d ∧
      |gameValue ((n:ℤ)+d).toNat n - (1-a^2)*√π*√n - a^2*d| ≤ K*(n:ℝ)^(-e) ∧
      |gameValue ((n:ℤ)+d).toNat n - gameValue n n - a^2*d -
        (1-a^2)*√π*((d:ℝ)^2 + d)/(4*√n)| ≤ K*(n:ℝ)^(-e)/√n := by
  obtain ⟨a,ha,hu⟩ := existsUnique_contact
  refine ⟨a,ha,hu,cents ha,?_⟩
  simpa only [game_eq_gameValue] using signed_expansion ha

end RedCard

-- Audit
#print RedCard.fDelta
#print RedCard.gameValue
#print RedCard.mills
#print RedCard.IsContact
#print RedCard.gain
#check RedCard.card_game
#check RedCard.extra_red_card
#print axioms RedCard.card_game
#print axioms RedCard.extra_red_card
#print axioms RedCard.gain_limit
#print axioms RedCard.gain_correction
#print axioms RedCard.game_eq_gameValue
#print axioms RedCard.tube_estimate
#print axioms RedCard.fixed_gradient
#print axioms RedCard.signed_expansion
#print axioms RedCard.cents
#print RedCard.drawAverage
#print RedCard.oneDraw
#check RedCard.payoffExpectation.eq_1
#check RedCard.payoffExpectation.eq_2
#check RedCard.payoffExpectation.eq_3
#print RedCard.voepelVariance
#print RedCard.urnVariance
#print RedCard.varianceRate
#check RedCard.payoff_eq_stopped
#check RedCard.voepel_formula
#check RedCard.voepel_3_2
#print axioms RedCard.oneDraw_pos
#print axioms RedCard.payoff_eq_stopped
#print axioms RedCard.payoff_mean
#print axioms RedCard.voepelVariance_eq
#print axioms RedCard.stopped_mean
#print axioms RedCard.stopped_centered
#print axioms RedCard.stopped_H
#print axioms RedCard.stopped_time
#print axioms RedCard.stopped_bound
#print axioms RedCard.variance_gap
#print axioms RedCard.variance_algebra
#print axioms RedCard.balanced_second_moment
#print axioms RedCard.square_mean_bound
#print axioms RedCard.variance_digits
#print axioms RedCard.variance_bound
#print axioms RedCard.variance_limit
#print axioms RedCard.voepel_3_2
#print axioms RedCard.voepel_formula
