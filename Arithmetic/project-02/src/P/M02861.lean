import P.M09808
import P.M04898

noncomputable section

namespace w439130.w902588.Pair

open Module
open scoped Classical

theorem w207103 : w287384 := by
  intro hL k F _ _ _ _ U E E₀ hU hdim
  have : IsAlgClosed k := w030724.w026728 (k := k) (F := F)
  have hbot : ¬ U ≤ ⊥ := by
    intro h
    rw [le_bot_iff] at h
    rw [h, finrank_bot] at hdim
    omega
  obtain ⟨s', w291095, w782775, w055125⟩ := w553072.w278811 hL hU E.support ⊥ hbot
  rw [Submodule.mem_bot] at w782775
  have hTfin : {P : w877358 k F | P.v121985 s' ≠ -E P}.Finite := by
    apply ((hL.w907986 k F s' w782775).union E.support.finite_toSet).subset
    intro P hP
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe, Finsupp.mem_support_iff, not_or,
      not_not] at h hP
    exact hP (by rw [h.1, h.2, neg_zero])
  have w477261 : ¬ U ≤ Submodule.span k {s'} := by
    intro h
    have h1 := Submodule.finrank_mono h
    rw [finrank_span_singleton w782775] at h1
    omega
  obtain ⟨s₀, w063191, hs₀s, w213133⟩ := w553072.w278811 hL hU hTfin.toFinset _ w477261
  have w653721 : s₀ ≠ 0 := fun h => hs₀s (h ▸ Submodule.zero_mem _)
  obtain ⟨f, hf⟩ : ∃ f, f = s₀ / s' := ⟨_, rfl⟩
  have hnc : ∀ c : k, f ≠ algebraMap k F c := by
    intro c hc
    apply hs₀s
    have w679157 : s₀ = c • s' := by rw [Algebra.smul_def, ← hc, hf, div_mul_cancel₀ _ w782775]
    rw [w679157]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self s')
  obtain ⟨D, hD⟩ := hL.w348956 k F f hnc
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Frame k F, Φ.D = D := ⟨⟨f, D, hD⟩, rfl⟩
  obtain ⟨c, -, hc⟩ := (Set.infinite_univ (α := k)).exists_notMem_finset
    ((E.support ∪ E₀.support ∪ Φ.K.support).image fun P => P.val f)
  obtain ⟨s, hs⟩ : ∃ s, s = s₀ - c • s' := ⟨_, rfl⟩
  have w370639 : f - algebraMap k F c ≠ 0 := sub_ne_zero.mpr (hnc c)
  have hss : s = s' * (f - algebraMap k F c) := by
    rw [hs, hf, Algebra.smul_def]
    field_simp
  have hs0 : s ≠ 0 := by
    rw [hss]
    exact mul_ne_zero w782775 w370639
  have w167635 : ∀ P : w877358 k F, P.v121985 s + E P = 0 ∨
      (P.v121985 s + E P = 1 ∧ E P = 0 ∧ E₀ P = 0 ∧ P.v121985 s' = 0) := by
    intro P
    have w718143 : P.v494659 (-E P) s' := (hL.w335429 k F E s').1 (hU.1 w291095) P
    have w053403 : P.v494659 (-E P) s₀ := (hL.w335429 k F E s₀).1 (hU.1 w063191) P
    by_cases hT : P.v121985 s' = -E P
    · have hinv : P.v494659 (E P) s'⁻¹ :=
        Or.inr (by rw [P.w926864 hL.w633397 w782775, hT, neg_neg])
      have hfge : P.v494659 0 f := by
        have h := P.w058150 hL.w633397 w053403 hinv
        rw [hf, div_eq_mul_inv]
        simpa using h
      have w496906 : P.v121985 s = -E P + P.v121985 (f - algebraMap k F c) := by
        rw [hss, hL.w633397 k F P _ _ w782775 w370639, hT]
      by_cases w144612 : P.val f = c
      · right
        have hnot : P ∉ E.support ∪ E₀.support ∪ Φ.K.support :=
          fun hm => hc (Finset.mem_image.mpr ⟨P, hm, w144612⟩)
        simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hnot
        obtain ⟨⟨hE, w636585⟩, hK⟩ := hnot
        have h1 : 1 ≤ P.v121985 (f - algebraMap k F c) := by
          rcases P.w086193 hL.w701526 hfge with h | h
          · rw [w144612] at h
            exact absurd h w370639
          · rwa [w144612] at h
        have hD1 : Φ.D (f - algebraMap k F c) = 1 := by
          rw [hΦ, map_sub, hD, Derivation.map_algebraMap, sub_zero]
        have h2 := w553072.w515080 hL Φ P w370639 hD1 h1 hK
        exact ⟨by omega, hE, w636585, by omega⟩
      · left
        have hsplit : f - algebraMap k F c =
            algebraMap k F (P.val f - c) + (f - algebraMap k F (P.val f)) := by
          rw [map_sub]
          ring
        have w076920 : P.val f - c ≠ 0 := sub_ne_zero.mpr w144612
        have h2 := (w553072.w564978 hL P (n := 0) ((map_ne_zero _).mpr w076920)
          (hL.w041664 k F P _ w076920) (by simpa using P.w086193 hL.w701526 hfge)).2
        rw [← hsplit] at h2
        omega
    · left
      have hP : P ∈ hTfin.toFinset := by simpa using hT
      have h0 := w213133 P hP
      have h' : P.v494659 (-E P + 1) s' := by
        rcases w718143 with h | h
        · exact absurd h w782775
        · exact Or.inr (by omega)
      have hgt : P.v494659 (-E P + 1) (-(c • s')) := by
        apply P.w621548 hL.w633397
        rw [Algebra.smul_def]
        simpa using P.w058150 hL.w633397 (P.w133803 hL.w041664 c) h'
      have h2 := (w553072.w564978 hL P w653721 h0 hgt).2
      rw [hs, sub_eq_add_neg, h2]
      omega
  have w157548 : ∀ P, v964276 k s P = P.v121985 s := v432712 hL.w907986 hs0
  refine ⟨s, ?_, s', w291095, (v964276 k s + E).support, hs0, w782775, ?_, ?_⟩
  · rw [hs]
    exact U.sub_mem w063191 (U.smul_mem c w291095)
  · have w795580 : (v964276 k s + E).v957260 = E.v957260 := by
      rw [v211053.w763942, hL.w962636 k F s hs0, zero_add]
    rw [← w795580, v211053.v957260, Finsupp.sum, Finset.card_eq_sum_ones]
    push_cast
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, w157548] at hP
    simp only [Pi.add_apply, w157548]
    rcases w167635 P with h | h
    · exact absurd h hP
    · exact h.1.symm
  · intro P hP
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, w157548] at hP
    rcases w167635 P with h | h
    · exact absurd h hP
    · exact ⟨h.2.2.1, by omega, h.2.2.2⟩

end w439130.w902588.Pair
