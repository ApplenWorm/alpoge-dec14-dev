module
public import P.M56167

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual
namespace w886378
open Cardinal Polynomial IntermediateField

variable [Algebra w687479 ℂ]

def w013380 {X : Type} [Field X] [Algebra w687479 X] (j : X →ₐ[w687479] ℂ) : X ≃ₐ[w687479] j.fieldRange :=
  AlgEquiv.ofBijective (j.codRestrict j.fieldRange.toSubalgebra fun x => AlgHom.mem_fieldRange.2 ⟨x, rfl⟩)
    ⟨fun _ _ h => j.toRingHom.injective (congrArg Subtype.val h), fun y => by
      obtain ⟨x, hx⟩ := AlgHom.mem_fieldRange.1 y.2
      exact ⟨x, Subtype.ext hx⟩⟩

theorem w411037 {A : IntermediateField w687479 ℂ} [Countable A] {s : Set ℂ}
    (hs : IsTranscendenceBasis A ((↑) : s → ℂ)) : #s = #ℂ :=
  (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs Cardinal.mk_le_aleph0
    (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)).symm

theorem v973109 (hX : w656491) (B : IntermediateField w687479 ℂ) [Countable B] (j : B →ₐ[w687479] ℂ) :
    ∃ σ : ℂ ≃ₐ[w687479] ℂ, ∀ x : B, σ x = j x := by
  haveI : Countable j.fieldRange := Countable.of_equiv B (w013380 j).toEquiv
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis B ℂ
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis j.fieldRange ℂ
  obtain ⟨e⟩ := Cardinal.eq.1 ((w411037 hs).trans (w411037 ht).symm)
  obtain ⟨σ, hσ, -⟩ := hX B j.fieldRange (w013380 j) s t _ _ hs ht e
  exact ⟨σ, fun x => hσ x⟩

theorem v251235 (hX : w656491) (E : Type) [Field E] [Algebra w687479 E] [Countable E] (i i' : E →ₐ[w687479] ℂ) :
    ∃ σ : ℂ ≃ₐ[w687479] ℂ, ∀ y, σ (i y) = i' y := by
  haveI : Countable i.fieldRange := Countable.of_equiv E (w013380 i).toEquiv
  obtain ⟨σ, hσ⟩ := v973109 hX i.fieldRange (i'.comp (w013380 i).symm.toAlgHom)
  refine ⟨σ, fun y => ?_⟩
  have h := hσ (w013380 i y)
  rw [show ((w013380 i y : i.fieldRange) : ℂ) = i y from rfl] at h
  simpa using h

theorem w985020 (hX : w656491) (E : Type) [Field E] [Algebra w687479 E] [Countable E]
    (i : E →ₐ[w687479] ℂ) (a : ℂ) (ha : ∀ σ : ℂ ≃ₐ[w687479] ℂ, (∀ y, σ (i y) = i y) → σ a = a) : a ∈ Set.range i := by
  by_contra hna
  set A := i.fieldRange
  haveI : Countable A := Countable.of_equiv E (w013380 i).toEquiv
  have hA : ∀ x : ℂ, x ∈ A → x ∈ Set.range i := fun x hx => AlgHom.mem_fieldRange.1 hx
  have hmem : ∀ y, i y ∈ A := fun y => AlgHom.mem_fieldRange.2 ⟨y, rfl⟩
  by_cases halg : IsAlgebraic A a
  ·
    have hint : IsIntegral A a := halg.isIntegral
    have w795580 : 1 < (minpoly A a).natDegree := by
      refine lt_of_le_of_ne (minpoly.natDegree_pos hint) fun h => hna ?_
      obtain ⟨y, hy⟩ := minpoly.natDegree_eq_one_iff.1 h.symm
      exact hA a (hy ▸ y.2)
    obtain ⟨b, hb, hba⟩ : ∃ b ∈ (minpoly A a).aroots ℂ, b ≠ a := by
      by_contra h
      push_neg at h
      have hnd : ((minpoly A a).aroots ℂ).Nodup :=
        nodup_roots ((minpoly.irreducible hint).separable.map)
      have hcard : ((minpoly A a).aroots ℂ).card = (minpoly A a).natDegree := by
        rw [aroots_def, IsAlgClosed.card_roots_eq_natDegree, natDegree_map]
      have h1 := Multiset.nodup_iff_count_le_one.1 hnd a
      rw [Multiset.count_eq_card.2 fun x hx => (h x hx).symm, hcard] at h1
      omega
    have w725415 : Countable (adjoin A {a}) := by
      have h := cardinalMk_adjoin_le A {a}
      refine Cardinal.mk_le_aleph0_iff.1 (h.trans ?_)
      simp [Cardinal.mk_le_aleph0]
    let j := (algHomAdjoinIntegralEquiv A hint).symm ⟨b, hb⟩
    obtain ⟨σ, hσ⟩ := v251235 hX (adjoin A {a}) ((adjoin A {a}).val.restrictScalars w687479) (j.restrictScalars w687479)
    have w634888 : σ a = b := by
      have h := hσ (AdjoinSimple.gen A a)
      simpa [j, algHomAdjoinIntegralEquiv_symm_apply_gen] using h
    refine hba (w634888 ▸ ha σ fun y => ?_)
    have h := hσ (algebraMap A (adjoin A {a}) ⟨i y, hmem y⟩)
    simpa using h
  ·
    obtain ⟨t, hat, w802162⟩ := exists_isTranscendenceBasis_superset (R := A) (s := {a})
      (algebraicIndependent_unique_type_iff.2 (by unfold Transcendental; simpa using halg))
    obtain ⟨a₂, ha₂, w713276⟩ : ∃ a₂ ∈ t, a₂ ≠ a := by
      by_contra h
      push_neg at h
      have hc : t.Countable := (Set.countable_singleton a).mono fun x hx => h x hx
      haveI := hc.to_subtype
      have h1 : #t ≤ ℵ₀ := Cardinal.mk_le_aleph0
      rw [w411037 w802162, Cardinal.mk_complex] at h1
      exact absurd h1 (not_le.2 Cardinal.aleph0_lt_continuum)
    obtain ⟨σ, w492202, w346909⟩ := hX A A (AlgEquiv.refl) t t _ _ w802162 w802162
      (Equiv.swap ⟨a, hat (Set.mem_singleton a)⟩ ⟨a₂, ha₂⟩)
    have w634888 : σ a = a₂ := by
      have h := w346909 ⟨a, hat (Set.mem_singleton a)⟩
      simpa using h
    refine w713276 (w634888 ▸ ha σ fun y => ?_)
    exact w492202 ⟨i y, hmem y⟩

theorem w666908 (hX : w656491) : w983895 := by
  unfold w983895 w886378
  intro _ E _ _ _ i
  exact ⟨fun a ha => w985020 hX E i a ha, fun i' => v251235 hX E i i'⟩

end w886378

public theorem w529585 : w983895 :=
  w886378.w666908 w886378.w943173

end w439130.w611278.Dual
