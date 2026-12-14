import P.M42869

namespace w595962

open w242173.K Matrix

theorem w768229 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : AddSubgroup E} (closed : IsClosed (H : Set E)) (line : ∀ v, (∀ t : ℝ, t • v ∈ H) → v = 0) {K : Set E}
    (hK : IsCompact K) : (H ∩ K : Set E).Finite := by
  by_contra infinite
  obtain ⟨x₀, -, acc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact infinite hK Set.inter_subset_right
  have mem : x₀ ∈ (H : Set E) := by
    rw [← closed.closure_eq, mem_closure_iff_nhds]
    intro U hU
    obtain ⟨y, hy, -⟩ := accPt_iff_nhds.mp acc U hU
    exact ⟨y, hy.1, hy.2.1⟩
  have small (k : ℕ) : ∃ y ∈ H, y ≠ 0 ∧ ‖y‖ < 1 / ((k : ℝ) + 1) := by
    obtain ⟨y, hy, ne⟩ := accPt_iff_nhds.mp acc _ (Metric.ball_mem_nhds x₀ (Nat.one_div_pos_of_nat (n := k)))
    exact ⟨y - x₀, H.sub_mem hy.2.1 mem, sub_ne_zero.mpr ne, by simpa [dist_eq_norm] using hy.1⟩
  choose x xH x0 xlt using small
  have pos (k : ℕ) : 0 < ‖x k‖ := norm_pos_iff.mpr (x0 k)
  have sphere (k : ℕ) : ‖x k‖⁻¹ • x k ∈ Metric.sphere (0 : E) 1 := by
    simp [norm_smul, (pos k).ne']
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨v, w573381, φ, hφ, lim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq sphere
  have w940452 : Filter.Tendsto (fun k => ‖x (φ k)‖) Filter.atTop (nhds 0) :=
    (squeeze_zero (fun k => (pos k).le) (fun k => (xlt k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ.tendsto_atTop
  have zero : v = 0 := by
    refine line v fun t => ?_
    have w114677 : Filter.Tendsto (fun k => (⌊t / ‖x (φ k)‖⌋ : ℝ) * ‖x (φ k)‖) Filter.atTop (nhds t) := by
      have lower : Filter.Tendsto (fun k => t - ‖x (φ k)‖) Filter.atTop (nhds t) := by
        simpa using w940452.const_sub t
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le lower tendsto_const_nhds (fun k => ?_) fun k => ?_
      · have h := mul_le_mul_of_nonneg_right (Int.sub_one_lt_floor (t / ‖x (φ k)‖)).le (pos (φ k)).le
        rwa [sub_mul, div_mul_cancel₀ _ (pos _).ne', one_mul] at h
      · have h := mul_le_mul_of_nonneg_right (Int.floor_le (t / ‖x (φ k)‖)) (pos (φ k)).le
        rwa [div_mul_cancel₀ _ (pos _).ne'] at h
    refine closed.mem_of_tendsto (w114677.smul lim) (Filter.Eventually.of_forall fun k => ?_)
    have h := H.zsmul_mem (xH (φ k)) ⌊t / ‖x (φ k)‖⌋
    rw [← Int.cast_smul_eq_zsmul ℝ] at h
    simpa [smul_smul, mul_assoc, (pos _).ne'] using h
  simp [zero] at w573381

theorem w929257 {g n : ℕ} (n₀ : n ≠ 0) {H Λ : AddSubgroup (V (Fin g))}
    (closed : IsClosed (H : Set (V (Fin g)))) (line : ∀ v, (∀ t : ℝ, t • v ∈ H) → v = 0) (le : Λ ≤ H)
    (lattice : ∀ l, n • w502884 l ∈ Λ) : Λ.relIndex H ≠ 0 := by
  have w252948 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero n₀)
  have := (w768229 closed line (isCompact_closedBall (0 : V (Fin g)) n)).to_subtype
  have bound (a : ℝ) : |a - n * (⌊a / n⌋ : ℝ)| ≤ n := by
    have h₁ := mul_le_mul_of_nonneg_right (Int.sub_one_lt_floor (a / n)).le w252948.le
    have h₂ := mul_le_mul_of_nonneg_right (Int.floor_le (a / n)) w252948.le
    rw [sub_mul, div_mul_cancel₀ _ w252948.ne', one_mul] at h₁
    rw [div_mul_cancel₀ _ w252948.ne'] at h₂
    rw [abs_le]
    constructor <;> linarith
  have : Finite (H ⧸ Λ.addSubgroupOf H) := by
    refine Finite.of_surjective
      (fun k : ((H : Set (V (Fin g))) ∩ Metric.closedBall 0 n : Set _) =>
        (QuotientAddGroup.mk (⟨k.1, k.2.1⟩ : H) : H ⧸ Λ.addSubgroupOf H)) fun q => ?_
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    let l : (Fin g → ℤ) × (Fin g → ℤ) := (fun i => ⌊x.1.1 i / n⌋, fun i => ⌊x.1.2 i / n⌋)
    refine ⟨⟨x.1 - n • w502884 l, H.sub_mem x.2 (le (lattice l)), ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
      refine ⟨(pi_norm_le_iff_of_nonneg w252948.le).mpr fun i => ?_,
        (pi_norm_le_iff_of_nonneg w252948.le).mpr fun i => ?_⟩
      · simpa [w502884, l] using bound (x.1.1 i)
      · simpa [w502884, l] using bound (x.1.2 i)
    · rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
      simpa using lattice l
  exact AddSubgroup.index_ne_zero_of_finite

end w595962
