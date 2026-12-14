import P.M98757

noncomputable section

namespace w439130.w893729.v287062

open w285463 AlgebraicGeometry Polynomial IntermediateField KaehlerDifferential
open scoped TensorProduct

namespace w680973

section w618230

variable {A B A' B' : Type} [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
  [Algebra A B] [Algebra A' B']

theorem w541277 (e : A ≃+* A') (f : B ≃+* B')
    (h : ∀ a, f (algebraMap A B a) = algebraMap A' B' (e a)) {ι : Type} (x : ι → B)
    (p : MvPolynomial ι A) :
    MvPolynomial.aeval (f ∘ x) (MvPolynomial.map (e : A →+* A') p) =
      f (MvPolynomial.aeval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [h]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem w909125 (e : A →+* A') {n : ℕ} (r : Fin n → MvPolynomial (Fin (n + 1)) A)
    (p : MvPolynomial (Fin (n + 1)) A) :
    w094155 (fun i => MvPolynomial.map e (r i)) (MvPolynomial.map e p) =
      MvPolynomial.map e (w094155 r p) := by
  unfold w094155
  rw [RingHom.map_det]
  congr 1
  ext i k
  refine Fin.cases ?_ (fun l => ?_) i <;> simp [MvPolynomial.pderiv_map]

def w043798 (e : A ≃+* A') (f : B ≃+* B')
    (h : ∀ a, f (algebraMap A B a) = algebraMap A' B' (e a)) (δ : Derivation A B B) :
    Derivation A' B' B' where
  toFun b := f (δ (f.symm b))
  map_add' x y := by simp
  map_smul' a b := by
    have hs : f.symm (algebraMap A' B' a) = algebraMap A B (e.symm a) := by
      rw [RingEquiv.symm_apply_eq, h, RingEquiv.apply_symm_apply]
    simp only [Algebra.smul_def, RingHom.id_apply, map_mul, hs]
    rw [← Algebra.smul_def, δ.map_smul, Algebra.smul_def, map_mul, h, e.apply_symm_apply]
  map_one_eq_zero' := by simp
  leibniz' x y := by simp [smul_eq_mul]

theorem w351784 (e : A ≃+* A') (f : B ≃+* B')
    (h : ∀ a, f (algebraMap A B a) = algebraMap A' B' (e a)) (δ : Derivation A B B) (b : B) :
    w043798 e f h δ (f b) = f (δ b) := by
  simp [w043798]

theorem v403300 (e : A ≃+* A') (f : B ≃+* B')
    (h : ∀ a, f (algebraMap A B a) = algebraMap A' B' (e a)) {ι σ : Type}
    (P : Algebra.Presentation A B ι σ) :
    Function.Surjective (MvPolynomial.aeval (R := A') (f ∘ P.val)) := fun b =>
  ⟨MvPolynomial.map (e : A →+* A') (P.σ (f.symm b)), by rw [w541277 e f h]; simp⟩

def w474936 (e : A ≃+* A') (f : B ≃+* B')
    (h : ∀ a, f (algebraMap A B a) = algebraMap A' B' (e a)) {ι σ : Type}
    (P : Algebra.Presentation A B ι σ) : Algebra.Presentation A' B' ι σ where
  toGenerators := Algebra.Generators.ofSurjective (f ∘ P.val) (v403300 e f h P)
  relation i := MvPolynomial.map (e : A →+* A') (P.relation i)
  span_range_relation_eq_ker := by
    rw [Algebra.Generators.ker_eq_ker_aeval_val]
    ext q
    simp only [RingHom.mem_ker]
    have hq : q = MvPolynomial.map (e : A →+* A') (MvPolynomial.map (e.symm : A' →+* A) q) := by
      rw [MvPolynomial.map_map]; simp [MvPolynomial.map_id]
    have hr : Set.range (fun i => MvPolynomial.map (e : A →+* A') (P.relation i)) =
        (MvPolynomial.mapEquiv ι e) '' Set.range P.relation := by
      rw [← Set.range_comp]; rfl
    rw [hr, ← Ideal.map_span]
    change q ∈ Ideal.map
      ((MvPolynomial.mapEquiv ι e : MvPolynomial ι A →+* MvPolynomial ι A')) _ ↔ _
    rw [Ideal.map_comap_of_equiv, Ideal.mem_comap,
      P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val, RingHom.mem_ker]
    change _ ↔ MvPolynomial.aeval (f ∘ P.val) q = 0
    conv_rhs => rw [hq, w541277 e f h]
    simp

theorem w111512 (e : A ≃+* A') (f : B ≃+* B')
    (h : ∀ a, f (algebraMap A B a) = algebraMap A' B' (e a)) (δ : Derivation A B B)
    (hD : w251316 δ) (hN : w300133 δ) :
    w251316 (w043798 e f h δ) ∧ w300133 (w043798 e f h δ) := by
  constructor
  · obtain ⟨n, P, hP⟩ := hD
    refine ⟨n, w474936 e f h P, fun p => ?_⟩
    have hp : p = MvPolynomial.map (e : A →+* A') (MvPolynomial.map (e.symm : A' →+* A) p) := by
      rw [MvPolynomial.map_map]; simp [MvPolynomial.map_id]
    rw [hp]
    change w043798 e f h δ (MvPolynomial.aeval (f ∘ P.val) _) =
      MvPolynomial.aeval (f ∘ P.val) (w094155 (fun i => MvPolynomial.map
        (e : A →+* A') (P.relation i)) _)
    rw [w909125, w541277 e f h, w541277 e f h, w351784, hP]
  · unfold w300133 at hN ⊢
    set I := Ideal.span (Set.range δ)
    have hI : Ideal.span (Set.range (w043798 e f h δ)) = I.map (f : B →+* B') := by
      rw [Ideal.map_span]
      congr 1
      ext b
      constructor
      · rintro ⟨c, rfl⟩
        exact ⟨δ (f.symm c), ⟨_, rfl⟩, by simp [w043798]⟩
      · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
        exact ⟨f c, w351784 e f h δ c⟩
    let g := Ideal.quotientEquiv I _ f hI
    let _ : Algebra A A' := (e : A →+* A').toAlgebra
    let _ : Algebra A (B' ⧸ Ideal.span (Set.range (w043798 e f h δ))) :=
      ((algebraMap A' _).comp (e : A →+* A')).toAlgebra
    have : IsScalarTower A A' (B' ⧸ Ideal.span (Set.range (w043798 e f h δ))) :=
      IsScalarTower.of_algebraMap_eq' rfl
    let g' : (B ⧸ I) ≃ₐ[A] (B' ⧸ Ideal.span (Set.range (w043798 e f h δ))) :=
      AlgEquiv.ofRingEquiv (f := g) (fun a => by
        change g (Ideal.Quotient.mk I (algebraMap A B a)) =
          Ideal.Quotient.mk _ (algebraMap A' B' (e a))
        simp [g, h])
    have : Algebra.FormallyUnramified A (B' ⧸ Ideal.span (Set.range (w043798 e f h δ))) :=
      Algebra.FormallyUnramified.of_equiv g'
    exact Algebra.FormallyUnramified.of_restrictScalars A A' _

end w618230

end w680973

theorem w680973 : w124432 := by
  intro hC O B _ _ _ _ 𝒳 _ t j _ δ w268762 hδ hD hN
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
  open CategoryTheory in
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
  have hconst : ∀ a, D (Base t) K (germ (algebraMap Γ(Spec (.of O), ⊤) Γ(𝒳, j ''ᵁ ⊤) a)) = 0 := by
    intro a
    have hx : t (genericPoint 𝒳) ∈ (⊤ : (Spec (.of O)).Opens) := trivial
    have h2 := Scheme.Hom.germ_stalkMap t ⊤ (genericPoint 𝒳) hx
    have h3 : CategoryTheory.CategoryStruct.comp (t.appLE ⊤ (j ''ᵁ ⊤) hUV)
        (𝒳.presheaf.germ _ _ hg) = CategoryTheory.CategoryStruct.comp (t.app ⊤)
          (𝒳.presheaf.germ (t ⁻¹ᵁ ⊤) _ hx) := by
      rw [Scheme.Hom.appLE, CategoryTheory.Category.assoc, TopCat.Presheaf.germ_res]
    have hga : germ (algebraMap _ _ a) = algebraMap (Base t) K
        ((Spec (.of O)).presheaf.germ ⊤ (t (genericPoint 𝒳)) hx a) :=
      congrArg (fun φ => φ.hom a) (h3.trans h2.symm)
    rw [hga]
    exact (D (Base t) _).map_algebraMap _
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
  refine ⟨(germ (δ' u))⁻¹ • D (Base t) K (germ u), ⊤, hUV, hg, ?_, isAffineOpen_top _, δ', hD',
    hN', ?_⟩
  · rw [Scheme.Hom.image_top_eq_opensRange]; exact isAffineOpen_opensRange j
  · intro g
    have h1 := w652731 g
    change germ (δ' u) • D (Base t) K (germ g) = germ (δ' g) • D (Base t) K (germ u) at h1
    have h0 : germ (δ' u) ≠ 0 := fun h => hu (hinj (by rw [h, map_zero]))
    rw [smul_smul, mul_comm, ← smul_smul, ← h1, smul_smul, inv_mul_cancel₀ h0, one_smul]

end w439130.w893729.v287062
