import P.M86068

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

namespace w503146

theorem w279225 (n μ : ℕ) : ∃ q : Fin ((μ + n - 1).choose n) → v506607 n → ℂ,
    ∀ k < μ, ∀ j : Fin k → Fin n, (fun y : v506607 n => ∏ i, y (j i)) ∈ range q := by
  classical
  rcases μ with _ | ν
  · exact ⟨0, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  have hcard : Fintype.card (Sym (Option (Fin n)) ν) = (ν + 1 + n - 1).choose n := by
    rw [Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_fin,
      show n + 1 + ν - 1 = ν + n by omega, show ν + 1 + n - 1 = ν + n by omega, Nat.choose_symm_add]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨fun a y => ((Sym.toMultiset (e.symm a)).map fun o => o.elim 1 y).prod, fun k hk j => ?_⟩
  refine ⟨e (Sym.mk (Finset.univ.val.map (fun i => some (j i)) + Multiset.replicate (ν - k) none) ?_), ?_⟩
  · simp only [Multiset.card_add, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin,
      Multiset.card_replicate]
    omega
  · funext y
    simp [Finset.prod_eq_multiset_prod, Function.comp_def]

theorem w813070 (n μ : ℕ) (ξ : v506607 n) : ∃ q : Fin ((μ + n - 1).choose n) → v506607 n → ℂ,
    ∀ g : v506607 n → ℂ, AnalyticAt ℂ g ξ → ∃ t ∈ Submodule.span ℂ (range q),
      (g - t) =O[𝓝 ξ] fun ζ => ‖ζ - ξ‖ ^ μ := by
  classical
  obtain ⟨q, hq⟩ := w279225 n μ
  refine ⟨fun a ζ => q a (ζ - ξ), fun g ⟨p, hp⟩ => ⟨fun ζ => p.partialSum μ (ζ - ξ), ?_, ?_⟩⟩
  · have hsum : (fun ζ => p.partialSum μ (ζ - ξ)) = ∑ k ∈ Finset.range μ, ∑ j : Fin k → Fin n,
        p k (fun i => Pi.single (j i) 1) • fun ζ : v506607 n => ∏ i, (ζ - ξ) (j i) := by
      funext ζ
      simp only [FormalMultilinearSeries.partialSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hy : (fun _ : Fin k => ζ - ξ) = fun _ : Fin k => ∑ l : Fin n, (ζ - ξ) l • (Pi.single l 1 : v506607 n) :=
        funext fun _ => pi_eq_sum_univ' _
      rw [hy, ContinuousMultilinearMap.map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, mul_comm]
    rw [hsum]
    refine Submodule.sum_mem _ fun k hk => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    obtain ⟨a, ha⟩ := hq k (Finset.mem_range.1 hk) j
    exact Submodule.subset_span ⟨a, funext fun ζ => congrFun ha (ζ - ξ)⟩
  · have ht : Tendsto (fun ζ : v506607 n => ζ - ξ) (𝓝 ξ) (𝓝 0) := tendsto_sub_nhds_zero_iff.2 tendsto_id
    exact ((hp.isBigO_sub_partialSum_pow μ).comp_tendsto ht).congr_left fun ζ => by simp

end w503146

end w439130.w705092.v776857
