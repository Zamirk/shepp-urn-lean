import RedCard.Uniform
import RedCard.FixedGradient
import RedCard.FixedProfile
import RedCard.Shift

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
