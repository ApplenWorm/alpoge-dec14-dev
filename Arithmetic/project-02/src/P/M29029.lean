import P.M93033

noncomputable section

namespace w439130.w893729.w135607

open CategoryTheory w285463 AlgebraicGeometry KaehlerDifferential v287062
open w122520 (w478414 w696114 v022325)

variable {𝒳 : Scheme.{0}} [IsIntegral 𝒳]

theorem w189907 (hC : v861911.w199437) {O B : Type} [CommRing O] [CommRing B] [Algebra O B] [Nontrivial B]
    (t : 𝒳 ⟶ Spec (.of O)) (j : Spec (.of B) ⟶ 𝒳) [IsOpenImmersion j] (δ : Derivation O B B)
    (w268762 : j ≫ t = spec (algebraMap O B)) (hδ : δ ≠ 0) (hD : w251316 δ) (hN : w300133 δ) :
    ∃ (θ : _) (ι : B →+* 𝒳.functionField), w290935 t j.opensRange θ ∧ Function.Injective ι ∧
      spec ι ≫ j = 𝒳.fromSpecStalk (genericPoint 𝒳) ∧
      (∀ b, ι b ∈ v124024 j.opensRange ∧ D (Base t) _ (ι b) = ι (δ b) • θ) ∧
      ∀ (q : PrimeSpectrum B) (a : O), v996365 t a ∈ Submodule.span
      (w461946 (j q)) {c | ∃ f ∈ v124024 j.opensRange, D (Base t) _ f = c • θ} →
        ∃ s ∉ q.asIdeal, s * algebraMap O B a ∈ Ideal.span (Set.range δ) := by
  rw [← Scheme.Hom.image_top_eq_opensRange]
  have hUV : j ''ᵁ ⊤ ≤ t ⁻¹ᵁ ⊤ := le_top
  have hg : genericPoint 𝒳 ∈ j ''ᵁ ⊤ := by
    obtain ⟨x⟩ : Nonempty (Spec (.of B)) := inferInstance
    exact ((genericPoint_spec 𝒳).mem_open_set_iff (j ''ᵁ ⊤).isOpen).mpr
      ⟨j x, trivial, x, trivial, rfl⟩
  let e : O ≃+* Γ(Spec (.of O), ⊤) := (Scheme.ΓSpecIso (.of O)).symm.commRingCatIsoToRingEquiv
  let f : Γ(𝒳, j ''ᵁ ⊤) ≃+* B :=
    (j.appIso ⊤ ≪≫ Scheme.ΓSpecIso (.of B)).commRingCatIsoToRingEquiv
  let _ := (t.appLE ⊤ (j ''ᵁ ⊤) hUV).hom.toAlgebra
  have key : (Scheme.ΓSpecIso (.of O)).inv ≫ t.appLE ⊤ (j ''ᵁ ⊤) hUV ≫ (j.appIso ⊤).hom ≫
      (Scheme.ΓSpecIso (.of B)).hom = CommRingCat.ofHom (algebraMap O B) := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.appLE_comp_appLE_assoc]
    generalize_proofs hle
    revert hle
    rw [w268762]
    intro hle
    rw [show (spec (algebraMap O B)).appLE ⊤ ⊤ hle = (spec (algebraMap O B)).app ⊤ from
      Scheme.Hom.appLE_eq_app _]
    simp [Scheme.ΓSpecIso_naturality]
  have hcomp : ∀ a, f.symm (algebraMap O B a) =
      algebraMap Γ(Spec (.of O), ⊤) Γ(𝒳, j ''ᵁ ⊤) (e a) := by
    intro a
    rw [RingEquiv.symm_apply_eq]
    exact (congrArg (fun φ => φ.hom a) key).symm
  obtain ⟨hD', hN'⟩ := w680973.w111512 e f.symm hcomp δ hD hN
  set δ' := w680973.w043798 e f.symm hcomp δ
  obtain ⟨u, hu⟩ : ∃ u, δ' u ≠ 0 := by
    by_contra! H
    apply hδ
    ext b
    have := H (f.symm b)
    rw [w680973.w351784] at this
    simpa using this
  set K := 𝒳.functionField
  let germ : Γ(𝒳, j ''ᵁ ⊤) →+* K := (𝒳.presheaf.germ (j ''ᵁ ⊤) _ hg).hom
  have hinj : Function.Injective germ := germ_injective_of_isIntegral 𝒳 _ hg
  let M := Ω[K⁄Base t]
  let _ : Module Γ(𝒳, j ''ᵁ ⊤) M := Module.compHom M germ
  let _ : Module Γ(Spec (.of O), ⊤) M :=
    Module.compHom M (germ.comp (t.appLE ⊤ (j ''ᵁ ⊤) hUV).hom)
  have : IsScalarTower Γ(Spec (.of O), ⊤) Γ(𝒳, j ''ᵁ ⊤) M := ⟨fun a b m => by
    change germ (a • b) • m = germ (algebraMap _ _ a) • germ b • m
    rw [Algebra.smul_def, map_mul, mul_smul]⟩
  have hconst : ∀ a, D (Base t) K (germ (algebraMap Γ(Spec (.of O), ⊤) Γ(𝒳, j ''ᵁ ⊤) a)) = 0 := fun a =>
    (congrArg (D (Base t) K) (w478414 t hUV hg a)).trans ((D (Base t) _).map_algebraMap _)
  let d : Derivation Γ(Spec (.of O), ⊤) Γ(𝒳, j ''ᵁ ⊤) M :=
    { toFun := fun b => D (Base t) K (germ b)
      map_add' := fun x y => by simp
      map_smul' := fun a b => by
        change D (Base t) K (germ (a • b)) = germ (algebraMap _ _ a) • D (Base t) K (germ b)
        rw [Algebra.smul_def, map_mul, Derivation.leibniz, hconst, smul_zero, add_zero]
      map_one_eq_zero' := by simp
      leibniz' := fun x y => by
        change D (Base t) K (germ (x * y)) = germ x • D (Base t) K (germ y) +
          germ y • D (Base t) K (germ x)
        rw [map_mul, Derivation.leibniz] }
  have w652731 := fun g => hC _ _ δ' hD' M d u g
  have hU : IsAffineOpen (j ''ᵁ ⊤) := by
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact isAffineOpen_opensRange j
  obtain ⟨θ, hθ⟩ : ∃ θ : M, ∀ g, D (Base t) K (germ g) = germ (δ' g) • θ := by
    refine ⟨(germ (δ' u))⁻¹ • D (Base t) K (germ u), fun g => ?_⟩
    have h1 := w652731 g
    change germ (δ' u) • D (Base t) K (germ g) = germ (δ' g) • D (Base t) K (germ u) at h1
    have h0 : germ (δ' u) ≠ 0 := fun h => hu (hinj (by rw [h, map_zero]))
    rw [smul_smul, mul_comm, ← smul_smul, ← h1, smul_smul, inv_mul_cancel₀ h0, one_smul]
  have w010263 : θ ≠ 0 := fun h =>
    hu (w696114 t hUV hg hU (isAffineOpen_top _) (fun a => (hθ a).trans (by rw [h, smul_zero])) δ' u)
  let ι : B →+* K := germ.comp f.symm.toRingHom
  have hι (b) : ι (f b) = germ b := congrArg germ (f.symm_apply_apply b)
  refine ⟨θ, ι, ⟨⊤, hUV, hg, hU, isAffineOpen_top _, δ', hD', hN', hθ⟩, hinj.comp f.symm.injective, ?_,
    fun b => ⟨⟨hg, _, rfl⟩, ?_⟩, fun q a ha => ?_⟩
  · have h1 : Spec.map (j.appIso ⊤).hom ≫ hU.fromSpec = Spec.map (Scheme.ΓSpecIso (.of B)).inv ≫ j := by
      rw [Scheme.Hom.appIso_hom', hU.SpecMap_appLE_fromSpec j (isAffineOpen_top _), IsAffineOpen.fromSpec_top,
        Scheme.isoSpec_Spec_inv]
    change Spec.map ((Scheme.ΓSpecIso (.of B)).inv ≫ (j.appIso ⊤).inv ≫ 𝒳.presheaf.germ _ _ hg) ≫ j = _
    rw [Spec.map_comp, Category.assoc, ← h1, ← Spec.map_comp_assoc, Iso.hom_inv_id_assoc]
    exact hU.fromSpecStalk_eq_fromSpecStalk hg
  · obtain ⟨b, rfl⟩ := f.surjective b
    rw [hι]
    exact hθ b
  have main (c : K) (hc : c ∈ Submodule.span (w461946 (j q)) {c | ∃ f ∈ v124024 (j ''ᵁ ⊤), D (Base t) _ f = c • θ}) :
      ∃ s ∉ q.asIdeal, ∃ b ∈ Ideal.span (Set.range δ), ι s * c = ι b := by
    have one : 1 ∉ q.asIdeal := (Ideal.ne_top_iff_one _).mp q.2.ne_top
    induction hc using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨_, ⟨_, b, rfl⟩, hb⟩ := hc
      refine ⟨1, one, δ (f b), Ideal.subset_span ⟨_, rfl⟩, ?_⟩
      rw [map_one, one_mul]
      exact smul_left_injective K w010263 (hb.symm.trans (hθ b))
    | zero => exact ⟨1, one, 0, zero_mem _, by simp⟩
    | add c c' _ _ h h' =>
      obtain ⟨s, hs, b, hb, h⟩ := h
      obtain ⟨s', hs', b', hb', h'⟩ := h'
      refine ⟨s * s', fun h => (q.2.mem_or_mem h).elim hs hs', s' * b + s * b',
        add_mem (Ideal.mul_mem_left _ _ hb) (Ideal.mul_mem_left _ _ hb'), ?_⟩
      simp only [map_add, map_mul, ← h, ← h']
      ring
    | smul r c _ h =>
      obtain ⟨s, hs, b, hb, h⟩ := h
      obtain ⟨a', s', hs', h'⟩ := v022325 hU hg (⟨q, trivial, rfl⟩ : j q ∈ j ''ᵁ ⊤) r
      have h1 : f s' ∉ q.asIdeal := by
        have h2 : q ∈ (Spec (.of B)).basicOpen ((j.appIso ⊤).hom s') := by
          rw [Scheme.Hom.appIso_hom', Scheme.basicOpen_appLE]
          exact ⟨trivial, hs'⟩
        rw [basicOpen_eq_of_affine'] at h2
        exact h2
      refine ⟨f s' * s, fun h => (q.2.mem_or_mem h).elim h1 hs, f a' * b, Ideal.mul_mem_left _ _ hb, ?_⟩
      change r.1 * germ s' = germ a' at h'
      rw [map_mul, map_mul, hι, hι, ← h, ← h', Subring.smul_def, smul_eq_mul]
      ring
  obtain ⟨s, hs, b, hb, h⟩ := main _ ha
  have h1 : v996365 t a = ι (algebraMap O B a) :=
    ((congrArg germ (hcomp a)).trans ((w478414 t hUV hg _).trans
      (Scheme.Hom.germ_stalkMap_apply t ⊤ (genericPoint 𝒳) trivial _))).symm
  rw [h1, ← map_mul] at h
  exact ⟨s, hs, (f.symm.injective (hinj h) : _ = b) ▸ hb⟩

end w439130.w893729.w135607
