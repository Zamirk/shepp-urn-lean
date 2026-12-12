import RedCard.Normal
import RedCard.Game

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
