import RedCard.Base

/-! A general approximation lemma. The triangular array f k m has
a limit v k as m grows at fixed k. If |u m - f k m| is eventually
bounded by C/k for each k, both limits exist and agree. -/
namespace RedCard
open Filter Topology

theorem limit_from_cuts (u v : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (C : ℝ)
    (h : ∀ k : ℕ, 1 ≤ k → ∀ᶠ m in atTop, |u m - f k m| ≤ C / k)
    (hlim : ∀ k : ℕ, Tendsto (f k) atTop (𝓝 (v k))) :
    ∃ L : ℝ, Tendsto u atTop (𝓝 L) ∧ Tendsto v atTop (𝓝 L) ∧
        ∀ k : ℕ, 1 ≤ k → |L - v k| ≤ C / k := by
  have ht : Tendsto (fun k : ℕ => C / (k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have hu : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop (1:ℕ)).and
      (ht.eventually (gt_mem_nhds (show (0:ℝ) < ε/4 by positivity)))).exists
    obtain ⟨N,hN⟩ := eventually_atTop.1 (h k hk)
    obtain ⟨M,hM⟩ := Metric.cauchySeq_iff.mp (hlim k).cauchySeq (ε/2) (by positivity)
    refine ⟨max N M, ?_⟩
    intro m hm n hn
    have h₁ := hN m (by omega)
    have h₂ := hN n (by omega)
    have h₃ := hM m (by omega) n (by omega)
    rw [← Real.dist_eq] at h₁ h₂
    change C/(k:ℝ) < ε/4 at hk'
    linarith only [h₁,h₂,h₃,hk',dist_triangle (u m) (f k m) (u n),
      dist_triangle (f k m) (f k n) (u n),dist_comm (u n) (f k n)]
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete hu
  have he (k : ℕ) (hk : 1 ≤ k) : |L-v k| ≤ C / k :=
    le_of_tendsto (hL.sub (hlim k)).abs (h k hk)
  refine ⟨L,hL,?_,he⟩
  apply tendsto_of_tendsto_of_dist (tendsto_const_nhds (x := L))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun _ => dist_nonneg
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [Real.dist_eq]
  exact he k hk

end RedCard
