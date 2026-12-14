import P.M75168

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

theorem w110192 (hL : w325526) {g : ℕ} {C : w569116 ℂ g} (hC : C.v225906) : w060579 C.ring g := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hL g ℂ C hC
  refine ⟨fun y hy => ?_, ?_⟩
  · by_contra hpos
    have hz : ∀ n ≤ (0 : ℤ), y.coeff n = 0 := fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by omega)
    have := h2 y hy 0 fun n hn => hz n (by omega)
    rw [Finset.sum_range_one, hz _ (by simp), zero_smul] at this
    simp [this] at hpos
  set T := Finset.range (2 * g) \ C.w658876 with hT
  have hsub : C.w658876 ⊆ Finset.range (2 * g) := fun i hi => Finset.mem_range.2 (hC.range i hi).2
  have hcard : T.card = g := by
    rw [hT, Finset.card_sdiff_of_subset hsub, Finset.card_range, hC.card]
    omega
  set ι : (T → ℂ) →ₗ[ℂ] ℂ⸨X⸩ := Fintype.linearCombination ℂ fun j : T => C.f j with hι
  have hcoeff : ∀ (c : T → ℂ) (n : ℤ), (ι c).coeff n = ∑ j : T, c j * (C.f j).coeff n := fun c n => by
    simp only [hι, Fintype.linearCombination_apply, HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul]
  have hrank := w208290 ι ⊥ fun c hc => by
    rw [Submodule.mem_bot]
    funext i
    have := hc (-(i : ℤ)) (by omega)
    rw [hcoeff, Finset.sum_eq_single i] at this
    · rwa [hC.w730648 i (Finset.mem_sdiff.1 i.2).2 i (Finset.mem_sdiff.1 i.2).2, ite_eq_left rfl, mul_one] at this
    · intro j _ hj
      rw [hC.w730648 j (Finset.mem_sdiff.1 j.2).2 i (Finset.mem_sdiff.1 i.2).2,
        ite_eq_right fun h => hj (Subtype.ext h).symm, mul_zero]
    · simp
  have hbot : {j : ℕ | ∃ y ∈ (⊥ : Submodule ℂ (T → ℂ)), w371391 j (ι y)} = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro j ⟨y, hy, hm⟩
    rw [Submodule.mem_bot] at hy
    exact hm.v915263 (by rw [hy, map_zero])
  set S := {j : ℕ | ∃ y, w371391 j (ι y)} with hS
  rw [hbot, Set.sdiff_empty, (Submodule.quotEquivOfEqBot _ rfl).rank_eq, rank_fun', Fintype.card_coe, hcard] at hrank
  have hSc : S.encard = g := by
    rw [Set.encard, ENat.card, ← hrank, Cardinal.toENat_nat]
  have w760918 : S ⊆ ↑(Finset.range (2 * g)) := by
    rintro j ⟨c, hc⟩
    by_contra hj
    have hj : 2 * g ≤ j := by simpa using hj
    have := hc.1
    rw [hcoeff, Finset.sum_eq_zero] at this
    · exact zero_ne_one this
    · intro i _
      have hi := Finset.mem_range.1 (Finset.mem_sdiff.1 i.2).1
      rw [h3 i _ (by omega) (by omega), mul_zero]
  have hG : {j : ℕ | ∀ y ∈ C.ring, y.order ≠ -j} = ↑(Finset.range (2 * g)) \ S := by
    ext j
    rw [mem_ofPred_eq, w549443, Set.mem_sdiff, Finset.mem_coe, Finset.mem_range]
    constructor
    · intro h
      refine ⟨lt_of_not_ge fun hj => h ⟨_, (h4 j hj _).2 ⟨0, rfl⟩⟩, fun ⟨c, hc⟩ => h ⟨ι c, (h1 _).2 ?_, hc⟩⟩
      rw [hι, Fintype.linearCombination_apply]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    · rintro ⟨hj, h⟩ ⟨y, hy, hm⟩
      refine h ⟨fun i => y.coeff (-(i : ℤ)), ?_⟩
      have e := h2 y hy (2 * g - 1) fun n hn => hm.2 n (by omega)
      rw [show 2 * g - 1 + 1 = 2 * g by omega,
        ← Finset.sum_subset (Finset.sdiff_subset (t := C.w658876)) fun i hi hi' => by
          rw [hC.zero i (by simpa [Finset.mem_range.1 hi] using hi'), smul_zero]] at e
      rw [hι, Fintype.linearCombination_apply, Finset.sum_coe_sort T fun i => y.coeff (-(i : ℤ)) • C.f i, ← e]
      exact hm
  have := Set.encard_sdiff_add_encard_of_subset w760918
  rw [hSc, Set.encard_coe_eq_coe_finsetCard, Finset.card_range, two_mul, Nat.cast_add] at this
  rw [hG, two_mul]
  exact WithTop.add_right_cancel (ENat.natCast_ne_top g) this

end w439130.w705092.w742786
