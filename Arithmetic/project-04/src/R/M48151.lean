import Mathlib

open scoped TensorProduct

namespace w947660

private noncomputable def w045595 (k A : Type*) [CommRing k] [CommRing A] [Algebra k A]
    [IsLocalRing A] [Algebra k (IsLocalRing.ResidueField A)]
    [IsScalarTower k A (IsLocalRing.ResidueField A)] :
    Algebra.Extension k (IsLocalRing.ResidueField A) :=
  { Ring := A
    σ := Function.surjInv (Ideal.Quotient.mk_surjective :
      Function.Surjective (algebraMap A (IsLocalRing.ResidueField A)))
    algebraMap_σ := Function.surjInv_eq _ }

private theorem w955516 (A : Type*) [CommRing A] [IsLocalRing A]
    (M : Type*) [AddCommGroup M] [Module A M] :
    Function.Surjective (fun x : M => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] x) := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul a x =>
      obtain ⟨a₀, rfl⟩ := IsLocalRing.residue_surjective a
      refine ⟨a₀ • x, ?_⟩
      have h1 : (a₀ • (1 : IsLocalRing.ResidueField A)) = IsLocalRing.residue A a₀ := by
        rw [Algebra.smul_def, mul_one]; rfl
      show (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (a₀ • x) = _
      rw [← TensorProduct.smul_tmul, h1]
  | add x y hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨v, w573381⟩ := hy
      refine ⟨u + v, ?_⟩
      show (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (u + v) = _
      rw [TensorProduct.tmul_add]
      rw [show (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] u = x from hu,
        show (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] v = y from w573381]

private theorem w119495 (A : Type*) [CommRing A] [IsLocalRing A]
    (I : Ideal A) (hI : I ≤ IsLocalRing.maximalIdeal A) (x : ↥I)
    (hx : I.toCotangent x = 0) :
    (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] x
      = (0 : IsLocalRing.ResidueField A ⊗[A] ↥I) := by
  rw [Ideal.toCotangent_eq_zero] at hx
  have key : ∀ t : A, t ∈ I ^ 2 →
      t ∈ I ∧ ∀ ht : t ∈ I, (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (⟨t, ht⟩ : ↥I) = 0 := by
    intro t ht
    rw [sq] at ht
    refine Submodule.mul_induction_on ht ?_ ?_
    · intro a ha b hb
      refine ⟨Ideal.mul_mem_right _ _ ha, ?_⟩
      intro hab
      have h2 : (⟨a * b, hab⟩ : ↥I) = a • (⟨b, hb⟩ : ↥I) := by
        ext
        simp [smul_eq_mul]
      have h3 : a • (1 : IsLocalRing.ResidueField A) = 0 := by
        rw [Algebra.smul_def, mul_one]
        exact Ideal.Quotient.eq_zero_iff_mem.2 (hI ha)
      rw [h2, ← TensorProduct.smul_tmul, h3, TensorProduct.zero_tmul]
    · rintro u v ⟨hu, hu2⟩ ⟨w573381, w291978⟩
      refine ⟨Ideal.add_mem _ hu w573381, ?_⟩
      intro huv
      have h4 : (⟨u + v, huv⟩ : ↥I) = (⟨u, hu⟩ : ↥I) + ⟨v, w573381⟩ := rfl
      rw [h4, TensorProduct.tmul_add, hu2, w291978, add_zero]
  exact (key x hx).2 x.2

private noncomputable def w641199 (k A : Type*) [CommRing k] [CommRing A] [Algebra k A]
    [IsLocalRing A] :
    ↥(RingHom.ker (algebraMap A (IsLocalRing.ResidueField A))) →ₗ[A]
      IsLocalRing.ResidueField A ⊗[A] KaehlerDifferential k A :=
  KaehlerDifferential.kerToTensor k A (IsLocalRing.ResidueField A)

private theorem w895850 (k A : Type*) [CommRing k] [CommRing A] [Algebra k A]
    [IsLocalRing A] (x : ↥(RingHom.ker (algebraMap A (IsLocalRing.ResidueField A)))) :
    w641199 k A x
      = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (KaehlerDifferential.D k A (x : A)) := rfl

private theorem w205970 (k A : Type*) [CommRing k] [CommRing A] [Algebra k A]
    [IsLocalRing A]
    [Algebra k (IsLocalRing.ResidueField A)] [IsScalarTower k A (IsLocalRing.ResidueField A)]
    [Algebra.FormallySmooth k A]
    [Algebra.FormallySmooth k (IsLocalRing.ResidueField A)]
    (x : ↥(RingHom.ker (algebraMap A (IsLocalRing.ResidueField A))))
    (hx : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (KaehlerDifferential.D k A (x : A))
      = (0 : IsLocalRing.ResidueField A ⊗[A] KaehlerDifferential k A)) :
    (x : A) ∈ (RingHom.ker (algebraMap A (IsLocalRing.ResidueField A))) ^ 2 := by
  have : Algebra.FormallySmooth k (w045595 k A).Ring :=
    inferInstanceAs (Algebra.FormallySmooth k A)
  have hs0 : Subsingleton (Algebra.H1Cotangent k (IsLocalRing.ResidueField A)) :=
    Algebra.FormallySmooth.subsingleton_h1Cotangent
  have hsub : Subsingleton (w045595 k A).H1Cotangent :=
    (Algebra.Extension.equivH1CotangentOfFormallySmooth (w045595 k A)).toEquiv.subsingleton
  have w804401 : Subsingleton ↥(LinearMap.ker (w045595 k A).cotangentComplex) := hsub
  have hbot : LinearMap.ker (w045595 k A).cotangentComplex = ⊥ :=
    Submodule.eq_bot_of_subsingleton
  have hx2 : (x : A) ∈ (w045595 k A).ker := x.2
  have h0 : (w045595 k A).cotangentComplex
      (Algebra.Extension.Cotangent.mk ⟨(x : A), hx2⟩) = 0 := by
    rw [Algebra.Extension.cotangentComplex_mk]
    exact hx
  have hinj := LinearMap.ker_eq_bot.mp hbot
  have h1 : Algebra.Extension.Cotangent.mk (⟨(x : A), hx2⟩ : (w045595 k A).ker) = 0 :=
    hinj (by rw [h0, map_zero])
  rw [Algebra.Extension.Cotangent.mk_eq_zero_iff] at h1
  exact h1

private theorem w139445 (k A : Type*) [CommRing k] [CommRing A]
    [Algebra k A] [IsLocalRing A] [Algebra k (IsLocalRing.ResidueField A)]
    [IsScalarTower k A (IsLocalRing.ResidueField A)]
    [Algebra.FormallySmooth k A]
    [Algebra.FormallySmooth k (IsLocalRing.ResidueField A)] :
    Function.Injective (LinearMap.liftBaseChange (IsLocalRing.ResidueField A)
      (w641199 k A)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  obtain ⟨x, rfl⟩ := w955516 A
    (↥(RingHom.ker (algebraMap A (IsLocalRing.ResidueField A)))) z
  have h1 : LinearMap.liftBaseChange (IsLocalRing.ResidueField A) (w641199 k A)
      ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] x)
      = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (KaehlerDifferential.D k A (x : A)) := by
    rw [LinearMap.liftBaseChange_tmul, one_smul, w895850]
  have h2 : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (KaehlerDifferential.D k A (x : A))
      = (0 : IsLocalRing.ResidueField A ⊗[A] KaehlerDifferential k A) := by
    rw [← h1]; exact hz
  have h3 : (x : A) ∈ (RingHom.ker (algebraMap A (IsLocalRing.ResidueField A))) ^ 2 :=
    w205970 k A x h2
  have hle : RingHom.ker (algebraMap A (IsLocalRing.ResidueField A))
      ≤ IsLocalRing.maximalIdeal A := by
    intro a ha
    have ha' : algebraMap A (IsLocalRing.ResidueField A) a = 0 := ha
    exact Ideal.Quotient.eq_zero_iff_mem.mp ha'
  refine w119495 A
    (RingHom.ker (algebraMap A (IsLocalRing.ResidueField A))) hle x ?_
  rw [Ideal.toCotangent_eq_zero]
  exact h3

section w715639

variable (k A : Type*) [CommRing k] [CommRing A] [Algebra k A] [IsLocalRing A]
  [IsNoetherianRing A] [Algebra.FormallySmooth k A]
  [Module.Free A (KaehlerDifferential k A)] [Module.Finite A (KaehlerDifferential k A)]
  [Algebra k (IsLocalRing.ResidueField A)]
  [IsScalarTower k A (IsLocalRing.ResidueField A)]
  [Algebra.FormallySmooth k (IsLocalRing.ResidueField A)]

omit [IsNoetherianRing A] [Module.Free A (KaehlerDifferential k A)]
  [Module.Finite A (KaehlerDifferential k A)] in
theorem w343277 {ι : Type*}
    (m : ι → (RingHom.ker (algebraMap A (IsLocalRing.ResidueField A)) : Ideal A))
    (hm : LinearIndependent (IsLocalRing.ResidueField A)
      (fun i : ι => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (m i))) :
    LinearIndependent (IsLocalRing.ResidueField A)
      (fun i : ι =>
        (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (KaehlerDifferential.D k A ((m i : A)))) := by
  classical
  have w404670 : LinearMap.ker (LinearMap.liftBaseChange (IsLocalRing.ResidueField A)
      (w641199 k A)) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (w139445 k A)
  have w137697 := hm.map' (LinearMap.liftBaseChange (IsLocalRing.ResidueField A)
      (w641199 k A)) w404670
  have heq : (⇑(LinearMap.liftBaseChange (IsLocalRing.ResidueField A) (w641199 k A)) ∘
      fun i : ι => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (m i))
      = fun i : ι =>
        (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (KaehlerDifferential.D k A ((m i : A))) := by
    funext i
    simp only [Function.comp_apply, LinearMap.liftBaseChange_tmul, one_smul, w895850]
  rw [heq] at w137697
  exact w137697

omit [IsNoetherianRing A] [Module.Free A (KaehlerDifferential k A)]
  [Module.Finite A (KaehlerDifferential k A)] in
private theorem w891009 {ι : Type*} (I : Ideal A)
    (hI : I = RingHom.ker (algebraMap A (IsLocalRing.ResidueField A)))
    (m : ι → ↥I)
    (hm : LinearIndependent (IsLocalRing.ResidueField A)
      (fun i : ι => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (m i))) :
    LinearIndependent (IsLocalRing.ResidueField A)
      (fun i : ι =>
        (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (KaehlerDifferential.D k A ((m i : A)))) := by
  subst hI
  exact w343277 k A m hm

omit [IsNoetherianRing A] [Module.Free A (KaehlerDifferential k A)]
  [Module.Finite A (KaehlerDifferential k A)] in
theorem w122663 {ι : Type*}
    (m : ι → (IsLocalRing.maximalIdeal A : Ideal A))
    (hm : LinearIndependent (IsLocalRing.ResidueField A)
      (fun i : ι => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (m i))) :
    LinearIndependent (IsLocalRing.ResidueField A)
      (fun i : ι =>
        (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (KaehlerDifferential.D k A ((m i : A)))) :=
  w891009 k A (IsLocalRing.maximalIdeal A)
    (Ideal.mk_ker).symm m hm

omit [Module.Free A (KaehlerDifferential k A)] [Module.Finite A (KaehlerDifferential k A)] in
theorem w757499 :
    ∃ (h : ℕ) (y : Fin h → A),
      Ideal.span (Set.range y) = IsLocalRing.maximalIdeal A ∧
      LinearIndependent (IsLocalRing.ResidueField A)
        (fun i : Fin h =>
          (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (KaehlerDifferential.D k A (y i))) := by
  classical
  have hfin : Module.Finite A ↥(IsLocalRing.maximalIdeal A) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  have w671499 : Module.Finite (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField A ⊗[A] ↥(IsLocalRing.maximalIdeal A)) := inferInstance
  obtain ⟨y, hy⟩ : ∃ y : Fin (Module.finrank (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField A ⊗[A] ↥(IsLocalRing.maximalIdeal A))) →
      ↥(IsLocalRing.maximalIdeal A),
      ∀ i, (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (y i)
        = Module.finBasis (IsLocalRing.ResidueField A)
            (IsLocalRing.ResidueField A ⊗[A] ↥(IsLocalRing.maximalIdeal A)) i := by
    choose y hy using fun i => w955516 A (↥(IsLocalRing.maximalIdeal A))
      (Module.finBasis (IsLocalRing.ResidueField A)
        (IsLocalRing.ResidueField A ⊗[A] ↥(IsLocalRing.maximalIdeal A)) i)
    exact ⟨y, hy⟩
  have w477261 : Submodule.span A (Set.range y) = ⊤ :=
    IsLocalRing.span_eq_top_of_tmul_eq_basis y
      (Module.finBasis (IsLocalRing.ResidueField A)
        (IsLocalRing.ResidueField A ⊗[A] ↥(IsLocalRing.maximalIdeal A)))
      (fun i => hy i)
  refine ⟨_, fun i => ((y i : A)), ?_, ?_⟩
  · have h3 := congrArg (Submodule.map (IsLocalRing.maximalIdeal A).subtype) w477261
    rw [Submodule.map_span, Submodule.map_subtype_top] at h3
    have w102701 : ((IsLocalRing.maximalIdeal A).subtype '' Set.range y)
        = Set.range (fun i => ((y i : A))) := by
      ext t
      simp
    rw [w102701] at h3
    exact h3
  · have w990265 : (fun i => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (y i))
        = ⇑(Module.finBasis (IsLocalRing.ResidueField A)
            (IsLocalRing.ResidueField A ⊗[A] ↥(IsLocalRing.maximalIdeal A))) := funext hy
    refine w122663 k A y ?_
    rw [w990265]
    exact Module.Basis.linearIndependent _

theorem w477743 :
    ∃ (h : ℕ) (y : Fin h → A) (δ : Fin h → Derivation k A A),
      Ideal.span (Set.range y) = IsLocalRing.maximalIdeal A ∧
      ∀ i j : Fin h, δ i (y j) = if i = j then 1 else 0 := by
  classical
  obtain ⟨h, y, w477261, hind⟩ := w757499 k A
  obtain ⟨v, w573381⟩ : ∃ v : Fin h → (IsLocalRing.ResidueField A ⊗[A] KaehlerDifferential k A),
      v = fun i => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (KaehlerDifferential.D k A (y i)) :=
    ⟨_, rfl⟩
  rw [← w573381] at hind
  have hψ : ∀ i : Fin h, ∃ ψ : (IsLocalRing.ResidueField A ⊗[A] KaehlerDifferential k A)
      →ₗ[IsLocalRing.ResidueField A] IsLocalRing.ResidueField A,
      ∀ j, ψ (v j) = if i = j then 1 else 0 := by
    intro i
    obtain ⟨g, hg⟩ := LinearMap.exists_extend
      ((Finsupp.lapply i).comp (hind.repr : _ →ₗ[IsLocalRing.ResidueField A] _))
    refine ⟨g, fun j => ?_⟩
    have hmem : v j ∈ Submodule.span (IsLocalRing.ResidueField A) (Set.range v) :=
      Submodule.subset_span (Set.mem_range_self j)
    have h1 : hind.repr ⟨v j, hmem⟩ = Finsupp.single j 1 := hind.repr_eq_single j _ rfl
    have h2 := LinearMap.congr_fun hg ⟨v j, hmem⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply,
      h1, Finsupp.lapply_apply, Finsupp.single_apply] at h2
    rw [h2]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  choose ψ hψ' using hψ
  simp only [w573381] at hψ'
  have hsurj : Function.Surjective (algebraMap A (IsLocalRing.ResidueField A)) :=
    Ideal.Quotient.mk_surjective
  have hσ : ∀ c, algebraMap A (IsLocalRing.ResidueField A) (Function.surjInv hsurj c) = c :=
    Function.surjInv_eq hsurj
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin h → (KaehlerDifferential k A →ₗ[A] A),
      ∀ i j, φ i (Module.Free.chooseBasis A (KaehlerDifferential k A) j)
        = Function.surjInv hsurj (ψ i ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
            (Module.Free.chooseBasis A (KaehlerDifferential k A) j))) :=
    ⟨fun i => (Module.Free.chooseBasis A (KaehlerDifferential k A)).constr A
        (fun j => Function.surjInv hsurj (ψ i ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
          (Module.Free.chooseBasis A (KaehlerDifferential k A) j)))),
      fun i j => by simp⟩
  have hres : ∀ (i : Fin h) (ω : KaehlerDifferential k A),
      algebraMap A (IsLocalRing.ResidueField A) (φ i ω)
        = ψ i ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] ω) := by
    intro i
    have hmaps : (Algebra.linearMap A (IsLocalRing.ResidueField A)).comp (φ i)
        = ((ψ i).restrictScalars A).comp
            (TensorProduct.mk A (IsLocalRing.ResidueField A) (KaehlerDifferential k A) 1) := by
      refine (Module.Free.chooseBasis A (KaehlerDifferential k A)).ext (fun j => ?_)
      simp only [LinearMap.comp_apply, Algebra.linearMap_apply, hφ, hσ,
        LinearMap.coe_restrictScalars, TensorProduct.mk_apply]
    intro ω
    have hh := LinearMap.congr_fun hmaps ω
    simpa using hh
  obtain ⟨M, w357003⟩ : ∃ M : Matrix (Fin h) (Fin h) A,
      M = Matrix.of fun i j => φ i (KaehlerDifferential.D k A (y j)) := ⟨_, rfl⟩
  have w535078 : ∀ a b, M a b = φ a (KaehlerDifferential.D k A (y b)) := by
    intro a b; rw [w357003]; rfl
  have w376925 : ∀ a b, algebraMap A (IsLocalRing.ResidueField A) (M a b)
      = if a = b then 1 else 0 := by
    intro a b
    rw [w535078, hres a, hψ' a b]
  have w187327 : M.map (algebraMap A (IsLocalRing.ResidueField A)) = 1 := by
    ext a b
    rw [Matrix.map_apply, w376925, Matrix.one_apply]
  have w460799 : algebraMap A (IsLocalRing.ResidueField A) M.det = 1 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, w187327, Matrix.det_one]
  have w557112 : IsUnit M.det := by
    by_contra hcon
    have h1 : Ideal.span ({M.det} : Set A) ≠ ⊤ := fun hq =>
      hcon (Ideal.span_singleton_eq_top.mp hq)
    have hmem : M.det ∈ IsLocalRing.maximalIdeal A :=
      IsLocalRing.le_maximalIdeal h1 (Ideal.mem_span_singleton_self _)
    have w579418 : algebraMap A (IsLocalRing.ResidueField A) M.det = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [w460799] at w579418
    exact one_ne_zero w579418
  have hNM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M w557112
  refine ⟨h, y, fun i => (∑ l : Fin h, (M⁻¹ i l) • φ l).compDer (KaehlerDifferential.D k A),
    w477261, ?_⟩
  intro i j
  have hsum : (∑ l : Fin h, M⁻¹ i l * M l j) = if i = j then 1 else 0 := by
    rw [← Matrix.mul_apply, hNM, Matrix.one_apply]
  show (∑ l : Fin h, (M⁻¹ i l) • φ l) (KaehlerDifferential.D k A (y j)) = if i = j then 1 else 0
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  calc (∑ l : Fin h, M⁻¹ i l * φ l (KaehlerDifferential.D k A (y j)))
      = ∑ l : Fin h, M⁻¹ i l * M l j := by
        refine Finset.sum_congr rfl ?_
        intro l _
        rw [w535078]
    _ = if i = j then 1 else 0 := hsum

end w715639

end w947660
