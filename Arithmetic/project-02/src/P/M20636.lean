import P.M58392

noncomputable section

namespace w439130.w285463

open w705092

namespace w464259

variable {κ₁ L₁ κ₂ L₂ : Type} [Field κ₁] [Field L₁] [Algebra κ₁ L₁] [Field κ₂] [Field L₂]
  [Algebra κ₂ L₂]

theorem v669538 (e : L₁ ≃+* L₂)
    (h : ∀ c, e (algebraMap κ₁ L₁ c) ∈ (algebraMap κ₂ L₂).range) (x a : L₁)
    (ha : a ∈ Algebra.adjoin κ₁ {x}) : e a ∈ Algebra.adjoin κ₂ {e x} := by
  have hs : (Algebra.adjoin κ₁ {x}).toSubring ≤
      ((Algebra.adjoin κ₂ {e x}).toSubring).comap e.toRingHom := by
    rw [Algebra.adjoin_eq_ring_closure, Subring.closure_le]
    rintro b (⟨c, rfl⟩ | hb)
    · obtain ⟨d, hd⟩ := h c
      show e (algebraMap κ₁ L₁ c) ∈ Algebra.adjoin κ₂ {e x}
      rw [← hd]
      exact Subalgebra.algebraMap_mem _ d
    · rw [Set.mem_singleton_iff.mp hb]
      exact Algebra.subset_adjoin (Set.mem_singleton _)
  exact hs ha

theorem v553281 (e : L₁ ≃+* L₂)
    (h : ∀ c, e (algebraMap κ₁ L₁ c) ∈ (algebraMap κ₂ L₂).range) (x y : L₁)
    (hy : IsIntegral (Algebra.adjoin κ₁ {x}) y) : IsIntegral (Algebra.adjoin κ₂ {e x}) (e y) := by
  let φ : Algebra.adjoin κ₁ {x} →+* Algebra.adjoin κ₂ {e x} :=
    (e.toRingHom.comp (Algebra.adjoin κ₁ {x}).val.toRingHom).codRestrict
      (Algebra.adjoin κ₂ {e x}) fun a => v669538 e h x a.1 a.2
  exact IsIntegral.map_of_comp_eq φ e.toRingHom (RingHom.ext fun a => rfl) hy

theorem w346178 (e : L₁ ≃+* L₂)
    (h : ∀ c, e (algebraMap κ₁ L₁ c) ∈ (algebraMap κ₂ L₂).range) (x : L₁)
    (hx : IsAlgebraic κ₁ x) : IsAlgebraic κ₂ (e x) := by
  let σ : κ₁ →+* κ₂ := (RingEquiv.ofBijective (algebraMap κ₂ L₂).rangeRestrict
      ⟨fun a b hab => (algebraMap κ₂ L₂).injective (congrArg Subtype.val hab),
        (algebraMap κ₂ L₂).rangeRestrict_surjective⟩).symm.toRingHom.comp
    ((e.toRingHom.comp (algebraMap κ₁ L₁)).codRestrict _ h)
  have hσ : ∀ c, algebraMap κ₂ L₂ (σ c) = e (algebraMap κ₁ L₁ c) := by
    intro c
    have := (RingEquiv.ofBijective (algebraMap κ₂ L₂).rangeRestrict
      ⟨fun a b hab => (algebraMap κ₂ L₂).injective (congrArg Subtype.val hab),
        (algebraMap κ₂ L₂).rangeRestrict_surjective⟩).apply_symm_apply
      (⟨e (algebraMap κ₁ L₁ c), h c⟩ : (algebraMap κ₂ L₂).range)
    exact congrArg Subtype.val this
  rw [isAlgebraic_iff_isIntegral] at hx ⊢
  exact IsIntegral.map_of_comp_eq σ e.toRingHom (RingHom.ext hσ) hx

end w464259

theorem w464259 : w501690 := by
  intro hb F K _ _ _ _ g w O j hO hF ht V φ κ L _ _ _ ρ hk hs hc
  obtain ⟨κ', L', _, _, _, ρ', hV, hs', hc', hg', hn', hd'⟩ := hk
  let D : Field.v760493 F K g :=
    ⟨w, O.toSubring, V, κ', L', ρ', φ, fun a => ⟨hO a, hV a⟩, hs', hc', ⟨hF, hg'⟩, hn', hd'⟩
  have hon := hb.w069986 F K g D
  have w441061 : RingHom.ker ρ' = RingHom.ker ρ := by
    rw [IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ρ' hs'),
      IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ρ hs)]
  let e : L' ≃+* L := ((RingHom.quotientKerEquivOfSurjective hs').symm.trans
    (Ideal.quotEquivOfEq w441061)).trans (RingHom.quotientKerEquivOfSurjective hs)
  have he : ∀ v, e (ρ' v) = ρ v := by
    intro v
    simp only [e, RingEquiv.trans_apply, RingHom.quotientKerEquivOfSurjective_symm_apply,
      Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]
  have w162504 : ∀ v, e.symm (ρ v) = ρ' v := fun v => by rw [← he, RingEquiv.symm_apply_apply]
  have h1 : ∀ c, e (algebraMap κ' L' c) ∈ (algebraMap κ L).range := by
    intro c
    obtain ⟨v, w573381, hv'⟩ := (Set.ext_iff.mp hc' (algebraMap κ' L' c)).mpr ⟨c, rfl⟩
    rw [← hv', he]
    have hm : ρ v ∈ ρ '' {f | f.1 ∈ (algebraMap F K).range} := ⟨v, w573381, rfl⟩
    rw [hc] at hm
    exact hm
  have h2 : ∀ c, e.symm (algebraMap κ L c) ∈ (algebraMap κ' L').range := by
    intro c
    obtain ⟨v, w573381, hv'⟩ := (Set.ext_iff.mp hc (algebraMap κ L c)).mpr ⟨c, rfl⟩
    rw [← hv', w162504]
    have hm : ρ' v ∈ ρ' '' {f | f.1 ∈ (algebraMap F K).range} := ⟨v, w573381, rfl⟩
    rw [hc'] at hm
    exact hm
  refine ⟨fun halg => (hg'.2 (ρ' φ) hn').1 ?_, ?_⟩
  · have := w464259.w346178 e.symm h2 (ρ φ) halg
    rwa [w162504] at this
  · ext y
    constructor
    · rintro ⟨f, hf, rfl⟩
      have := w464259.v553281 e h1 (ρ' φ) (ρ' f) ((hon (ρ' f)).mpr ⟨f, hf, rfl⟩)
      rwa [he, he] at this
    · intro hy
      have := w464259.v553281 e.symm h2 (ρ φ) y hy
      rw [w162504] at this
      obtain ⟨f, hf, hf'⟩ := (hon (e.symm y)).mp this
      exact ⟨f, hf, by rw [← he, hf', RingEquiv.apply_symm_apply]⟩

end w439130.w285463
