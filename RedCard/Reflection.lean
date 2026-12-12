import RedCard.Base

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
