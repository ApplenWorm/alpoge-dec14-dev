import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

open IntermediateField in
theorem w067810 {k K : Type} [Field k] [Field K] [Algebra k K] {t : K}
    (h : w903725 k t) : w903725 k t⁻¹ := by
  have e : k⟮t⁻¹⟯ = k⟮t⟯ := by
    refine le_antisymm (IntermediateField.adjoin_simple_le_iff.2
      (IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self k t))) ?_
    refine IntermediateField.adjoin_simple_le_iff.2 ?_
    have := IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self k t⁻¹)
    rwa [inv_inv] at this
  refine ⟨fun ha => h.1 (IsAlgebraic.inv_iff.1 ha), ?_⟩
  rw [e]
  exact h.2

open KaehlerDifferential in
theorem w303057 {k K : Type} [Field k] [Field K] [Algebra k K] {t : K} (ht : t ≠ 0)
    (s : K) : (t ^ 2 * s) • D k K t⁻¹ = -(s • D k K t) := by
  rw [Derivation.leibniz_inv, smul_smul, mul_neg, neg_smul]
  congr 2
  field_simp

open IntermediateField KaehlerDifferential Module in
theorem w349589 : w063045 := by
  unfold w063045 w734735
  intro w143018 w047115 w418712 w363461 w208019 w039027 k K _ _ _ _
  have two : w199692 k K → FiniteDimensional k (w097822 k K) ∧
      ∀ A B : Subalgebra k K, v665085 A B →
        FiniteDimensional k (H A B) ∧ finrank k (H A B) = finrank k (w097822 k K) := by
    intro hF
    obtain ⟨-, ⟨t, ht⟩, hbij⟩ := w143018 k K hF.1
    have w654578 : Transcendental k t := ht.1
    have w846707 : t ≠ 0 := fun h => w654578 (h ▸ isAlgebraic_zero)
    let f : K →ₗ[k] Ω[K⁄k] :=
      { toFun := fun s => s • D k K t
        map_add' := fun a b => add_smul a b _
        map_smul' := fun c a => by simp only [RingHom.id_apply]; exact smul_assoc c a _ }
    let e : K ≃ₗ[k] Ω[K⁄k] := LinearEquiv.ofBijective f (hbij t ht)
    let N : Submodule k K := (w097822 k K).comap (e : K →ₗ[k] Ω[K⁄k])
    have hmem : ∀ s, s ∈ N ↔ w101243 k t s ∧ w101243 k t⁻¹ (t ^ 2 * s) := by
      intro s
      rw [w039027 k K hF.1 t s ht, w039027 k K hF.1 t⁻¹ _ (w067810 ht)]
      simp only [N, e, f, Submodule.mem_comap, w097822, Submodule.mem_iInf,
        w303057 w846707, neg_mem_iff, LinearEquiv.coe_coe, LinearEquiv.ofBijective_apply,
        LinearMap.coe_mk, AddHom.coe_mk]
      exact ⟨fun h => ⟨fun W hW _ => h W hW, fun W hW _ => h W hW⟩,
        fun h W hW => (W.mem_or_inv_mem t).elim (h.1 W hW) (h.2 W hW)⟩
    obtain ⟨φ⟩ := w208019 k K hF.1 t N ht hmem
    have hfin : FiniteDimensional k (H (v911682 k t) (v911682 k t⁻¹)) :=
      (w363461 k K hF.1 hF t w654578).1
    let Ψ : w097822 k K ≃ₗ[k] Module.Dual k (H (v911682 k t) (v911682 k t⁻¹)) :=
      (e.ofSubmodules N (w097822 k K)
        (Submodule.map_comap_eq_of_surjective e.surjective _)).symm.trans φ
    have hreg : FiniteDimensional k (w097822 k K) := Ψ.symm.finiteDimensional
    have hrank : finrank k (w097822 k K) = finrank k (H (v911682 k t) (v911682 k t⁻¹)) :=
      Ψ.finrank_eq.trans Subspace.dual_finrank_eq
    refine ⟨hreg, fun A B hAB => ?_⟩
    obtain ⟨ψ⟩ := w418712 k K hF.1 A B _ _ hAB (w047115 k K hF.1 t w654578).1
    exact ⟨ψ.symm.finiteDimensional, ψ.finrank_eq.trans hrank.symm⟩
  refine ⟨fun g => ⟨fun hg => ?_, fun hg => ?_⟩, two⟩
  · obtain ⟨⟨φ, hφ⟩, w264725⟩ := hg
    obtain ⟨hφt, w285404, w000881⟩ := w264725 φ hφ
    have hF : w199692 k K := by
      refine ⟨⟨φ, hφt, w285404⟩, fun x hx => ?_⟩
      by_contra w713276
      push Not at w713276
      refine (w264725 x fun hx' => ?_).1 hx
      obtain ⟨c, hc⟩ := RingHom.mem_range.1 hx'
      exact w713276 c hc
    refine ⟨hF, ?_⟩
    obtain ⟨_, hH⟩ := (two hF).2 _ _ (w047115 k K hF.1 φ hφt).1
    obtain ⟨m, hm⟩ := ((w363461 k K hF.1 hF φ hφt).2.and w000881).exists
    exact hH.symm.trans (Nat.add_left_cancel (hm.1.trans hm.2.symm))
  · obtain ⟨hF, hr⟩ := hg
    obtain ⟨-, hAB⟩ := two hF
    obtain ⟨t, w654578, -⟩ := hF.1
    have w962180 : ∀ φ : K, φ ∉ (algebraMap k K).range → Transcendental k φ :=
      fun φ hφ ha => by
      obtain ⟨c, hc⟩ := hF.2 φ ha
      exact hφ (RingHom.mem_range.2 ⟨c, hc⟩)
    refine ⟨⟨t, fun ht => ?_⟩, fun φ hφ => ?_⟩
    · obtain ⟨c, hc⟩ := RingHom.mem_range.1 ht
      exact w654578 (by rw [← hc]; exact isAlgebraic_algebraMap c)
    · have hφt := w962180 φ hφ
      refine ⟨hφt, (w143018 k K hF.1).1 φ hφt, ?_⟩
      obtain ⟨_, hH⟩ := hAB _ _ (w047115 k K hF.1 φ hφt).1
      filter_upwards [(w363461 k K hF.1 hF φ hφt).2] with m hm
      rw [← hr, ← hH]
      exact hm

end w439130.w285463
