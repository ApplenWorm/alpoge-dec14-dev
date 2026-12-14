import P.M25476

noncomputable section

namespace w439130.w691679

open w439130.w633140

namespace w963676

open w439130.V.w052580

def v452872 {L K : Type} [Field L] [Field K] [Algebra L K] (E : IntermediateField L K)
    (X : v827334 L K) : v827334 E K where
  M := X.M
  x := X.x
  x_zero := X.x_zero
  x_ne := X.x_ne
  w501751 := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ IntermediateField.adjoin L (Set.range X.x) := X.w501751 ▸ trivial
    have hle : IntermediateField.adjoin L (Set.range X.x) ≤
        (IntermediateField.adjoin E (Set.range X.x)).restrictScalars L :=
      IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin E _)
    exact hle hz

theorem w407343 {L K : Type} [Field L] [Field K] [Algebra L K] {n p : ℕ} (τ : Fin n → K)
    (hτ : IsTranscendenceBasis L τ) (J : Fin p → Fin n) (w513829 : Function.Injective J) :
    IsTranscendenceBasis (IntermediateField.adjoin L (τ '' (Set.range J)ᶜ)) (τ ∘ J) := by
  set E := IntermediateField.adjoin L (τ '' (Set.range J)ᶜ) with hE
  have hind : AlgebraicIndependent E (τ ∘ J) := by
    have h := ((AlgebraicIndependent.iff_adjoin_image_compl (Set.range J)).mp hτ.1).2
    have h' : AlgebraicIndependent E (fun i : Set.range J => τ i) :=
      IntermediateField.algebraicIndependent_adjoin_iff.mpr h
    have hc : (fun i : Set.range J => τ i) ∘ Equiv.ofInjective J w513829 = τ ∘ J := by
      funext k
      simp
    exact (algebraicIndependent_equiv' (Equiv.ofInjective J w513829) hc).mpr h'
  refine hind.isTranscendenceBasis_iff_isAlgebraic.mpr ⟨fun x => ?_⟩
  have hle : Algebra.adjoin L (Set.range τ) ≤
      (Algebra.adjoin E (Set.range (τ ∘ J))).restrictScalars L := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_restrictScalars]
    by_cases hi : i ∈ Set.range J
    · obtain ⟨k, rfl⟩ := hi
      have hk : τ (J k) = (τ ∘ J) k := rfl
      rw [hk]
      exact Algebra.subset_adjoin (Set.mem_range_self k)
    · have hmem : τ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, hi, rfl⟩
      have h2 : algebraMap E K ⟨τ i, hmem⟩ = τ i := rfl
      rw [← h2]
      exact Subalgebra.algebraMap_mem _ _
  exact (hτ.isAlgebraic.1 x).tower_top_of_subalgebra_le hle

end w963676

theorem w963676 : w508636 := by
  intro trdeg w130779 dual transport extend embed w379750 closed L K _ _ _ _ t p c y hX w463900
  have : CharZero L := (algebraMap L ℂ).charZero
  obtain ⟨n, τ, hτ⟩ := trdeg L K hX
  obtain ⟨D, hD⟩ := (dual L K n τ).1 hτ
  have key : ∀ J : Fin (p + 1) → Fin n, Function.Injective J →
      ∑ a, v015178 (D ∘ J) (Fin.cons (c a) (y a) : Fin (p + 1) → K) = 0 := by
    intro J w513829
    classical
    set E : IntermediateField L K := IntermediateField.adjoin L (τ '' (Set.range J)ᶜ) with hE
    obtain ⟨X⟩ := hX
    obtain ⟨e⟩ := embed L K E ⟨X⟩
    let _ : Algebra E ℂ := e.toAlgebra
    obtain ⟨K', _, _, φ, hφ, hX', w060712⟩ :=
      w379750 E K (p + 1) (τ ∘ J) ⟨w963676.v452872 E X⟩ (w963676.w407343 τ hτ J w513829)
    obtain ⟨D', hD'⟩ := (dual ℂ K' (p + 1) (φ ∘ τ ∘ J)).1 w060712
    have hbase : ∀ a : L, φ (algebraMap L K a) ∈ Set.range (algebraMap ℂ K') := by
      intro a
      have h := hφ (algebraMap L E a)
      rw [← IsScalarTower.algebraMap_apply] at h
      exact ⟨_, h.symm⟩
    have w406896 : w611105 (v489398 ℂ (φ ∘ c) (fun a => φ ∘ y a)) := by
      intro O' w494166
      obtain ⟨t', c', y', hc', heq⟩ := w463900 (O'.comap φ) (fun a => by
        obtain ⟨b, hb⟩ := hbase a
        show φ _ ∈ O'
        rw [← hb]
        exact w494166 b)
      refine ⟨t', φ ∘ c', fun a => φ ∘ y' a, fun a => hc' a, ?_⟩
      rw [transport L K ℂ K' φ p t t' c y _ y' hbase heq]
      congr 1
      funext a
      simp [map_div₀, map_prod]
    have hsrc := closed p K' t (φ ∘ c) (fun a => φ ∘ y a) D' (φ ∘ τ ∘ J) hX' ⟨_, w060712⟩ w406896 hD'
    have w197245 : ∀ j w, D' j (φ w) = φ (D (J j) w) := by
      intro j w
      rw [extend L K ℂ K' φ n D τ (D' j) w hbase hD]
      rw [Finset.sum_eq_single (J j)]
      · rw [show φ (τ (J j)) = (φ ∘ τ ∘ J) j from rfl, hD'.1 j j]
        simp
      · intro i _ hi
        by_cases w028466 : i ∈ Set.range J
        · obtain ⟨k, rfl⟩ := w028466
          have hkj : j ≠ k := fun h => hi (h ▸ rfl)
          rw [show φ (τ (J k)) = (φ ∘ τ ∘ J) k from rfl, hD'.1 j k]
          simp [hkj]
        · have hmem : τ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, w028466, rfl⟩
          have h := hφ ⟨τ i, hmem⟩
          have h2 : algebraMap E K ⟨τ i, hmem⟩ = τ i := rfl
          rw [h2] at h
          rw [h, Derivation.map_algebraMap, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have w346771 : ∀ v : Fin (p + 1) → K, φ (v015178 (D ∘ J) v) = v015178 D' (φ ∘ v) := by
      intro v
      unfold v015178
      rw [RingHom.map_det]
      congr 1
      ext a i
      simp [w197245]
    apply φ.injective
    rw [map_sum, map_zero]
    unfold v466245 at hsrc
    rw [← hsrc]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [w346771]
    congr 1
    funext i
    refine Fin.cases ?_ (fun k => ?_) i <;> simp
  have h := ((w130779 L K (p + 1)).2 t 0 (fun _ => 1) (fun a => Fin.cons (c a) (y a))
    Fin.elim0 Fin.elim0).2 n D τ hD (fun J w513829 => by simpa using key J w513829)
  simpa [v489398] using h

end w439130.w691679
