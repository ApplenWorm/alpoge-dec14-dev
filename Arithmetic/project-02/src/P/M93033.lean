import P.M82275
import P.M73897

noncomputable section

namespace w439130.w893729.w122520

open CategoryTheory w285463 AlgebraicGeometry KaehlerDifferential v287062

theorem w836126 {A A' B K : Type} [CommRing A] [CommRing A'] [CommRing B] [IsDomain B] [Field K] [Algebra A A']
    [Algebra A B] [Algebra B K] [Algebra A' K] [Algebra A K] [IsScalarTower A A' K] [IsScalarTower A B K]
    [IsFractionRing B K] (M : Submonoid A) [IsLocalization M A'] (δ : Derivation A B B)
    (h : ∀ b, D A' K (algebraMap B K b) = 0) (u : B) : δ u = 0 := by
  have h1 (f : K) : D A' K f = 0 := by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := B) f
    simp [Derivation.leibniz_div, h]
  have : Algebra.FormallyUnramified A' K := ⟨subsingleton_of_forall_eq 0 fun w => by
    have h2 : Submodule.span K (Set.range (D A' K)) ≤ ⊥ := Submodule.span_le.mpr (by rintro _ ⟨f, rfl⟩; exact h1 f)
    exact h2 ((span_range_derivation A' K).ge trivial)⟩
  have := Algebra.FormallyUnramified.of_isLocalization (Rₘ := A') M
  have := Algebra.FormallyUnramified.comp A A' K
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors B) (KaehlerDifferential.map A A B K)).mp
    (Subsingleton.elim (KaehlerDifferential.map A A B K (D A B u)) 0)
  have h3 := congrArg δ.liftKaehlerDifferential hs
  rw [Submonoid.smul_def, map_smul, δ.liftKaehlerDifferential_comp_D, map_zero, smul_eq_mul] at h3
  exact (mul_eq_zero.mp h3).resolve_left (nonZeroDivisors.ne_zero s.2)

variable {𝒳 T : Scheme.{0}} [IsIntegral 𝒳]

theorem w478414 (t : 𝒳 ⟶ T) {U : 𝒳.Opens} {V : T.Opens} (h : U ≤ t ⁻¹ᵁ V) (g : genericPoint 𝒳 ∈ U) (a : Γ(T, V)) :
    𝒳.presheaf.germ U _ g (t.appLE V U h a) = algebraMap (Base t) 𝒳.functionField (T.presheaf.germ V _ (h g) a) := by
  have h3 : t.appLE V U h ≫ 𝒳.presheaf.germ _ _ g = t.app V ≫ 𝒳.presheaf.germ (t ⁻¹ᵁ V) _ (h g) := by
    rw [Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res]
  exact congrArg (fun φ => φ.hom a) (h3.trans (Scheme.Hom.germ_stalkMap t V (genericPoint 𝒳) (h g)).symm)

theorem w696114 (t : 𝒳 ⟶ T) {U : 𝒳.Opens} {V : T.Opens} (h : U ≤ t ⁻¹ᵁ V) (g : genericPoint 𝒳 ∈ U)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (H : ∀ a, D (Base t) 𝒳.functionField (𝒳.presheaf.germ U _ g a) = 0) : letI := (t.appLE V U h).hom.toAlgebra
    ∀ (δ : Derivation Γ(T, V) Γ(𝒳, U) Γ(𝒳, U)) u, δ u = 0 := by
  let _ := (t.appLE V U h).hom.toAlgebra
  intro δ u
  have : Nonempty U := ⟨⟨_, g⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen 𝒳 U hU
  let _ : Algebra Γ(T, V) (Base t) := T.presheaf.algebra_section_stalk ⟨_, h g⟩
  have : IsLocalization (hV.primeIdealOf ⟨_, h g⟩).asIdeal.primeCompl (Base t) := hV.isLocalization_stalk ⟨_, h g⟩
  let _ : Algebra Γ(T, V) 𝒳.functionField := ((𝒳.presheaf.germ U _ g).hom.comp (t.appLE V U h).hom).toAlgebra
  have : IsScalarTower Γ(T, V) (Base t) 𝒳.functionField := .of_algebraMap_eq (w478414 t h g)
  have : IsScalarTower Γ(T, V) Γ(𝒳, U) 𝒳.functionField := .of_algebraMap_eq fun _ => rfl
  exact w836126 (A' := Base t) (K := 𝒳.functionField) (hV.primeIdealOf ⟨_, h g⟩).asIdeal.primeCompl δ H u

theorem v022325 {U : 𝒳.Opens} (hU : IsAffineOpen U) (g : genericPoint 𝒳 ∈ U) {y : 𝒳} (hy : y ∈ U)
    (r : w461946 y) : ∃ a s : Γ(𝒳, U), y ∈ 𝒳.basicOpen s ∧
      r.1 * 𝒳.presheaf.germ U _ g s = 𝒳.presheaf.germ U _ g a := by
  obtain ⟨_, w, rfl⟩ := r
  have : Nonempty U := ⟨⟨_, g⟩⟩
  let _ := 𝒳.presheaf.algebra_section_stalk ⟨y, hy⟩
  have := hU.isLocalization_stalk ⟨y, hy⟩
  obtain ⟨⟨a, s⟩, e⟩ := IsLocalization.surj (hU.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl w
  have h (b : Γ(𝒳, U)) : algebraMap (𝒳.presheaf.stalk y) 𝒳.functionField (algebraMap _ (𝒳.presheaf.stalk y) b) =
      𝒳.presheaf.germ U _ g b := Scheme.algebraMap_germ_eq_germToFunctionField 𝒳 hy b
  refine ⟨a, s, (𝒳.mem_basicOpen _ y hy).mpr (IsLocalization.map_units (𝒳.presheaf.stalk y) s), ?_⟩
  rw [← h, ← h, ← map_mul]
  exact congrArg _ e

theorem w189907 (hC : v861911.w199437) {O B : Type} [CommRing O] [CommRing B] [Algebra O B] [Nontrivial B]
    (t : 𝒳 ⟶ Spec (.of O)) (j : Spec (.of B) ⟶ 𝒳) [IsOpenImmersion j] (δ : Derivation O B B)
    (w268762 : j ≫ t = spec (algebraMap O B)) (hδ : δ ≠ 0) (hD : w251316 δ) (hN : w300133 δ) :
    ∃ θ, w290935 t j.opensRange θ ∧ ∀ (q : PrimeSpectrum B) (a : O), v996365 t a ∈ Submodule.span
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
  refine ⟨θ, ⟨⊤, hUV, hg, hU, isAffineOpen_top _, δ', hD', hN', hθ⟩, fun q a ha => ?_⟩
  let ι : B →+* K := germ.comp f.symm.toRingHom
  have hι (b) : ι (f b) = germ b := congrArg germ (f.symm_apply_apply b)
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

end w439130.w893729.w122520
