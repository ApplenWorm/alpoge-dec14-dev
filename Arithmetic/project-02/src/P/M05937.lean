import P.M85951

noncomputable section
namespace w439130.w893729.w052580.w297497
open w614923 MvPolynomial
open scoped TensorProduct
set_option linter.unusedSectionVars false

section
variable {A S M ι : Type} [CommRing A] [CommRing S] [Algebra A S] [AddCommGroup M] [Module A M] [Module S M]
  [IsScalarTower A S M]

theorem w200661 (g : MvPolynomial ι A →ₐ[A] S) (hg : g.toRingHom.FormallyUnramified) (D : Derivation A S M)
    (h : ∀ i, D (g (X i)) = 0) : D = 0 := by
  algebraize [g.toRingHom]
  refine w836126 (MvPolynomial ι A) D fun p => ?_
  change D (g p) = 0
  induction p using MvPolynomial.induction_on with
  | C a => exact (congrArg D (g.commutes a)).trans (D.map_algebraMap a)
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p j hp => rw [map_mul, Derivation.leibniz, hp, h, smul_zero, smul_zero, add_zero]

theorem w385465 [Fintype ι] (g : MvPolynomial ι A →ₐ[A] S) (hg : Function.Surjective g) (G : Set (MvPolynomial ι A))
    (hG : Ideal.span G = RingHom.ker g) (c : ι → M) (h : ∀ r ∈ G, ∑ j, g (pderiv j r) • c j = 0) :
    ∃ D : Derivation A S M, ∀ p, D (g p) = ∑ j, g (pderiv j p) • c j := by
  classical
  algebraize [g.toRingHom]
  let : Module (MvPolynomial ι A) M := Module.compHom M g.toRingHom
  have e : ∀ (z : MvPolynomial ι A) (m : M), z • m = g z • m := fun _ _ => rfl
  have : IsScalarTower (MvPolynomial ι A) S M := .of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower A (MvPolynomial ι A) M := .of_algebraMap_smul fun c m => by
    rw [e, AlgHom.commutes, algebraMap_smul]
  have hD : ∀ p, mkDerivation A c p = ∑ j, g (pderiv j p) • c j := fun p => by
    induction p using MvPolynomial.induction_on with
    | C a => simp [derivation_C]
    | add p q hp hq => simp [hp, hq, add_smul, Finset.sum_add_distrib]
    | mul_X p i hp =>
      rw [Derivation.leibniz, hp, mkDerivation_X, e, e]
      simp [pderiv_X, Pi.single_apply, add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul, apply_ite g,
        ite_smul]
  obtain ⟨D, hD'⟩ := w660660 (T := S) hg (mkDerivation A c) fun p hp =>
    (w165437 (mkDerivation A c) G (fun r hr => ⟨(hD r).trans (h r hr), fun m => by
      rw [e, show g r = 0 from hG.le (Ideal.subset_span hr), zero_smul]⟩) p (hG.ge hp)).1
  exact ⟨D, fun p => (hD' p).trans (hD p)⟩

end

theorem v738330 {R B K : Type} [CommRing R] [CommRing B] [Algebra R B] [Algebra.FiniteType R B] [Field K] [Algebra B K]
    [Algebra R K] [IsScalarTower R B K] (h : ∀ D : Derivation R B K, D = 0) : ∃ f, algebraMap B K f ≠ 0 ∧
      ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S) (_ : Algebra.Etale R S) (π : S →ₐ[R] Localization.Away f),
        Function.Surjective π := by
  obtain ⟨s, h1, h2⟩ := w757497 h
  have hq := RingHom.ker_isPrime (algebraMap B K)
  have : (⟨_, hq⟩ : PrimeSpectrum B) ∈ Algebra.unramifiedLocus R B := by
    rw [Algebra.unramifiedLocus_eq_compl_support]
    exact Module.notMem_support_iff'.mpr fun m => ⟨s, h1, h2 m⟩
  have : Algebra.IsUnramifiedAt R (RingHom.ker (algebraMap B K)) := this
  obtain ⟨f, hf, P, π, hπ⟩ := Algebra.IsUnramifiedAt.exists_hasStandardEtaleSurjectionOn (R := R)
    (RingHom.ker (algebraMap B K))
  exact ⟨f, hf, P.Ring, inferInstance, inferInstance, inferInstance, π, hπ⟩

theorem w212719 {R B K : Type} [CommRing R] [IsNoetherianRing R] [CommRing B] [Field K] (g : R →+* B)
    (h1 : g.FiniteType) (h2 : g.FormallyUnramified) (ρ : B →+* K) : ∃ (T C : Type) (_ : CommRing T) (_ : CommRing C)
      (_ : IsLocalRing T) (_ : IsNoetherianRing T) (f : R →+* T) (l : B →+* C) (ψ : T →+* C) (ρ' : C →+* K),
        f.FormallyEtale ∧ f.Flat ∧ f.EssFiniteType ∧ l.FormallyEtale ∧ Function.Surjective ψ ∧ ψ.comp f = l.comp g ∧
          ρ'.comp l = ρ ∧ ∀ t, ρ' (ψ t) ≠ 0 → IsUnit t := by
  algebraize [g, ρ, ρ.comp g]
  obtain ⟨h, hh, S, _, _, _, π, hπ⟩ := v738330 (R := R) (B := B) (K := K) w842595
  let ρ₁ : Localization.Away h →+* K := IsLocalization.Away.lift h (IsUnit.mk0 _ hh)
  have hq := RingHom.ker_isPrime ρ₁
  let q := RingHom.ker ρ₁
  let Q := q.comap π.toRingHom
  have := Algebra.FiniteType.isNoetherianRing R S
  let ρ₂ : Localization.AtPrime q →+* K := IsLocalization.lift (M := q.primeCompl) (g := ρ₁) fun y => IsUnit.mk0 _ y.2
  have e2 : ∀ x, ρ₂ (algebraMap _ _ x) = ρ₁ x := IsLocalization.lift_eq _
  let ψ := Localization.localRingHom Q q π.toRingHom rfl
  have w694113 : ∀ s, ψ (algebraMap S _ s) = algebraMap _ _ (π s) := Localization.localRingHom_to_map _ _ _ _
  refine ⟨Localization.AtPrime Q, Localization.AtPrime q, inferInstance, inferInstance, inferInstance, inferInstance,
    algebraMap R _, algebraMap B _, ψ, ρ₂, RingHom.formallyEtale_algebraMap.mpr (.comp R S _),
    RingHom.flat_algebraMap_iff.mpr (.trans R S _), RingHom.essFiniteType_algebraMap.mpr inferInstance,
    RingHom.formallyEtale_algebraMap.mpr (.comp B (Localization.Away h) _),
    RingHom.surjective_localRingHom_of_surjective _ hπ q, RingHom.ext fun a => ?_, RingHom.ext fun b => ?_,
    fun t ht => ?_⟩
  · rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply R S, w694113, π.commutes]
    rfl
  · rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply B (Localization.Away h), e2]
    exact IsLocalization.Away.lift_eq h _ b
  · obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj Q.primeCompl t
    have ha : a ∈ Q.primeCompl := fun h0 => by
      have := congrArg (fun x => ρ₂ (ψ x)) hs
      simp only [map_mul, w694113, e2] at this
      exact mul_ne_zero ht s.2 (this.trans h0)
    exact isUnit_of_mul_isUnit_left (hs ▸ IsLocalization.map_units _ (⟨a, ha⟩ : Q.primeCompl))

variable (A : Type) {k : Type} (B : Type) {B' : Type} (K : Type) [CommRing A] [Field k] [CommRing B] [CommRing B']
  [Field K] [Algebra A k] [Algebra A B] [Algebra A B'] [Algebra k B'] [Algebra B B'] [IsScalarTower A k B']
  [IsScalarTower A B B'] [Algebra B' K] {n : ℕ} {φ : MvPolynomial (Fin n) k}

structure w042895 (v : (MvPolynomial (Fin n) k ⧸ Ideal.span {φ}) →ₐ[k] B') : Prop where
  left : (v665522 A k B B').toRingHom.FormallyEtale
  right : v.toRingHom.FormallyEtale
  fin : Algebra.FiniteType k B'
  w939442 : ∀ j, algebraMap B' K (v (Ideal.Quotient.mk _ (pderiv j φ))) = 0

variable {A B K}

theorem both {R S : Type} [CommRing R] [CommRing S] {f : R →+* S} (h : f.FormallyEtale) :
    f.FormallyUnramified ∧ f.FormallySmooth := by
  algebraize [f]
  exact ⟨inferInstanceAs (Algebra.FormallyUnramified R S), inferInstanceAs (Algebra.FormallySmooth R S)⟩

theorem v466447 [Algebra k K] [IsScalarTower k B' K] (v : (MvPolynomial (Fin n) k ⧸ Ideal.span {φ}) →ₐ[k] B')
    (w573381 : v.toRingHom.FormallyEtale) (h : ∀ j, algebraMap B' K (v (Ideal.Quotient.mk _ (pderiv j φ))) = 0)
    (c : Fin n → K) : ∃ D : Derivation k B' K, ∀ i, D (v (Ideal.Quotient.mk _ (X i))) = c i := by
  algebraize [v.toRingHom, (algebraMap B' K).comp v.toRingHom]
  have : IsScalarTower k (MvPolynomial (Fin n) k ⧸ Ideal.span {φ}) K := .of_algebraMap_eq fun a =>
    (IsScalarTower.algebraMap_apply k B' K a).trans (congrArg _ (v.commutes a).symm)
  obtain ⟨D, hD⟩ := w385465 (Ideal.Quotient.mkₐ k (Ideal.span {φ})) Ideal.Quotient.mk_surjective {φ}
    Ideal.mk_ker.symm c fun r hr => Finset.sum_eq_zero fun j _ => by
      rw [hr, Algebra.smul_def]
      exact mul_eq_zero_of_left (h j) _
  obtain ⟨D', hD'⟩ := w958936 B' D
  refine ⟨D', fun i => (hD' _).trans ((hD _).trans ?_)⟩
  simp [pderiv_X, Pi.single_apply, apply_ite, ite_smul]

def ev (k : Type) {T : Type} (K : Type) [CommRing k] [CommRing T] [Field K] [Algebra k T] [Algebra T K] [Algebra k K]
    (t : T) : Module.Dual K (Derivation k T K) := ⟨⟨fun D => D t, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem w042895.w817967 {v : (MvPolynomial (Fin n) k ⧸ Ideal.span {φ}) →ₐ[k] B'} (h : w042895 A B K v) [Algebra B K]
    [IsScalarTower B B' K] [Algebra A K] [IsScalarTower A B K] :
    ∃ s : Fin n → B, ∀ D : Derivation A B K, (∀ i, D (s i) = 0) → D = 0 := by
  algebraize [(algebraMap B' K).comp (algebraMap k B')]
  have : Inhabited B := ⟨0⟩
  obtain ⟨s, hs⟩ := v918387 (LinearMap.pi fun i => ev k K (v (Ideal.Quotient.mk _ (X i))))
    ((injective_iff_map_eq_zero _).mpr fun D hD => w200661 (v.comp (Ideal.Quotient.mkₐ k _))
      (.comp (.of_surjective Ideal.Quotient.mk_surjective) (both h.right).1) D fun i => congrFun hD i)
    fun b => ev k K (algebraMap B B' b)
  refine ⟨s, fun D hD => Derivation.ext fun b => ?_⟩
  obtain ⟨D', hD'⟩ := w832043 h.left D
  exact (hD' b).symm.trans (hs D' (fun i => (hD' _).trans (hD i)) b)

theorem frames [Algebra k K] [IsScalarTower k B' K] (h : (v665522 A k B B').toRingHom.FormallyUnramified)
    (g : MvPolynomial (Fin n) A →ₐ[A] B) (hg : g.toRingHom.FormallyUnramified) (x : Fin n → B')
    (hx : ∀ c : Fin n → K, ∃ D : Derivation k B' K, ∀ i, D (x i) = c i) (D : Derivation k B' K)
    (hD : ∀ i, D (x i) = 0) : D = 0 := by
  algebraize [(algebraMap B' K).comp (algebraMap B B'), (algebraMap B' K).comp (algebraMap A B')]
  have w105799 : IsScalarTower A B K := .to₁₂₄ A B B' K
  have t8 : IsScalarTower A k K := .to₁₂₄ A k B' K
  have w674330 : Function.Injective (LinearMap.pi fun i => ev k K (algebraMap B B' (g (X i)))) :=
    (injective_iff_map_eq_zero _).mpr fun D hD => w282495 h D fun s =>
      DFunLike.congr_fun (w200661 g hg ((D.restrictScalars A).compAlgebraMap B) fun i => congrFun hD i) s
  have s1 : Function.Surjective (LinearMap.pi fun i => ev k K (x i)) := fun c => (hx c).imp fun _ h => funext h
  have := Module.Finite.of_injective _ w674330
  have w399631 := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm
    (LinearMap.finrank_le_finrank_of_injective w674330) (LinearMap.finrank_le_finrank_of_surjective s1))).mpr s1
  exact (injective_iff_map_eq_zero _).mp w399631 D (funext hD)

theorem w595605 [Algebra k K] [IsScalarTower k B' K] [Algebra.EssFiniteType k B'] (x : Fin n → B')
    (hu : ∀ t, algebraMap B' K t ≠ 0 → IsUnit t) (hD : ∀ D : Derivation k B' K, (∀ i, D (x i) = 0) → D = 0) :
    (aeval x : _ →ₐ[k] B').toRingHom.FormallyUnramified := by
  algebraize [(aeval x : _ →ₐ[k] B').toRingHom, (algebraMap B' K).comp (aeval x : _ →ₐ[k] B').toRingHom]
  have : Algebra.EssFiniteType (MvPolynomial (Fin n) k) B' := .of_comp k _ B'
  have : IsScalarTower k (MvPolynomial (Fin n) k) K := .to₁₂₄ k _ B' K
  obtain ⟨s, h1, h2⟩ := w757497 (R := MvPolynomial (Fin n) k) (S := B') (K := K) fun D => Derivation.ext fun t =>
    DFunLike.congr_fun (hD (D.restrictScalars k) fun i =>
      (congrArg D (aeval_X x i).symm).trans (D.map_algebraMap (X i))) t
  exact ⟨subsingleton_of_forall_eq 0 fun m => (hu s h1).smul_eq_zero.mp (h2 m)⟩

theorem w042895.w399135 {v : (MvPolynomial (Fin n) k ⧸ Ideal.span {φ}) →ₐ[k] B'} (h : w042895 A B K v) {S : Type} [CommRing S]
    [Algebra A S] [Algebra.FiniteType A S] (π : S →ₐ[A] B) (hπ : Function.Surjective π)
    (g : MvPolynomial (Fin n) A →ₐ[A] S) (hg : g.toRingHom.FormallyUnramified) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra A T) (_ : Algebra k T) (_ : Algebra S T) (_ : IsScalarTower A k T)
      (_ : IsScalarTower A S T) (_ : Algebra T K) (_ : Algebra k K) (_ : IsScalarTower k T K) (x : Fin n → T),
      (v665522 A k S T).toRingHom.FormallyEtale ∧ (v665522 A k S T).toRingHom.Flat ∧
      (∀ s, algebraMap T K (algebraMap S T s) = algebraMap B' K (algebraMap B B' (π s))) ∧
      (∀ i, algebraMap T K (x i) = algebraMap B' K (v (Ideal.Quotient.mk _ (X i)))) ∧
      (∀ t, algebraMap T K t ≠ 0 → IsUnit t) ∧ (∀ D : Derivation k T K, (∀ i, D (x i) = 0) → D = 0) ∧
      (RingHom.ker π).map (algebraMap S T) = Ideal.span {aeval x φ} := by
  let p : k ⊗[A] S →ₐ[k] k ⊗[A] B := Algebra.TensorProduct.map (AlgHom.id k k) π
  have pp : ∀ z, p z = Algebra.TensorProduct.map (AlgHom.id A k) π z := fun z => by
    induction z with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul c s => simp [p]
  have hp : Function.Surjective p := fun z => (LinearMap.lTensor_surjective k (g := π.toLinearMap) hπ z).imp fun y => (pp y).trans
  have w794211 : RingHom.ker p.toRingHom = (RingHom.ker π).map Algebra.TensorProduct.includeRight.toRingHom :=
    Eq.trans (b := RingHom.ker (Algebra.TensorProduct.map (AlgHom.id A k) π))
      (Ideal.ext fun z => congr($(pp z) = 0).to_iff) (Algebra.TensorProduct.lTensor_ker (A := k) π hπ)
  have := Algebra.FiniteType.isNoetherianRing k (k ⊗[A] S)
  have hft : ((v665522 A k B B').toRingHom.comp p.toRingHom).FiniteType := by
    refine .of_comp_finiteType (f := algebraMap k _) ?_
    have := ((v665522 A k B B').comp p).comp_algebraMap
    exact this.symm ▸ RingHom.finiteType_algebraMap.mpr h.fin
  obtain ⟨T, C, _, _, _, _, f, l, ψ, ρ, f1, f2, w207706, l1, hψ, e1, e2, hu⟩ := w212719 _ hft
    (.comp (.of_surjective hp) (both h.left).1) (algebraMap B' K)
  have := ρ.domain_nontrivial
  have w456038 := v933488 p.toRingHom f (l.comp (v665522 A k B B').toRingHom) ψ hp hψ e1 (both f1).1 (both (h.left.comp l1)).2
  algebraize [f, f.comp (algebraMap k _), f.comp Algebra.TensorProduct.includeRight.toRingHom, f.comp (algebraMap A _),
    ρ.comp ψ, ρ, ψ, l.comp (algebraMap k B'), (algebraMap B' K).comp (algebraMap k B')]
  have t1 : IsScalarTower A k T := .of_algebraMap_eq fun a => rfl
  have t2 : IsScalarTower A S T := .of_algebraMap_eq fun a =>
    congrArg f (Algebra.TensorProduct.includeRight.commutes a).symm
  have w823203 : IsScalarTower k T C := .of_algebraMap_eq fun a =>
    ((congr($e1 (algebraMap k _ a))).trans (congrArg l (((v665522 A k B B').comp p).commutes a))).symm
  have w748634 : IsScalarTower k C K := .of_algebraMap_eq fun a => (congr($e2 (algebraMap k B' a))).symm
  have w874698 : IsScalarTower T C K := .of_algebraMap_eq fun a => rfl
  have w673434 : IsScalarTower k T K := .to₁₂₄ k T C K
  have hm : (v665522 A k S T).toRingHom = f := RingHom.ext fun z => by
    induction z with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul c s => exact (map_mul f _ _).symm.trans (congrArg f (by simp))
  let v' : (MvPolynomial (Fin n) k ⧸ Ideal.span {φ}) →ₐ[k] C := ⟨l.comp v.toRingHom, fun a => congrArg l (v.commutes a)⟩
  have hv' : v'.toRingHom.FormallyEtale := h.right.comp l1
  choose x hx using fun i => hψ (v' (Ideal.Quotient.mk _ (X i)))
  have hD : ∀ D : Derivation k T K, (∀ i, D (x i) = 0) → D = 0 := frames (hm ▸ (both f1).1) g hg x fun c => by
    obtain ⟨D, hD⟩ := v466447 (K := K) v' hv' (fun j => (RingHom.congr_fun e2 (v _)).trans (h.w939442 j)) c
    exact ⟨D.compAlgebraMap T, fun i => (congrArg D (hx i)).trans (hD i)⟩
  have : Algebra.EssFiniteType k T := .comp k (k ⊗[A] S) T
  have un := w595605 x hu hD
  have w475049 := v933488 (Ideal.Quotient.mk (Ideal.span {φ})) (aeval x : _ →ₐ[k] T).toRingHom v'.toRingHom ψ
    Ideal.Quotient.mk_surjective hψ (congrArg AlgHom.toRingHom (algHom_ext (f := (IsScalarTower.toAlgHom k T C).comp
      (aeval x)) (g := v'.comp (Ideal.Quotient.mkₐ k _)) fun i => (congrArg ψ (aeval_X x i)).trans (hx i))) un
    (both hv').2
  refine ⟨T, inferInstance, inferInstance, inferInstance, inferInstance, t1, t2, inferInstance, inferInstance, w673434, x,
    hm ▸ f1, hm ▸ f2, fun s => ?_, fun i => (congrArg ρ (hx i)).trans (RingHom.congr_fun e2 (v _)), hu, hD, ?_⟩
  · refine (congrArg ρ congr($e1 (1 ⊗ₜ s))).trans ((RingHom.congr_fun e2 (v665522 A k B B' (p (1 ⊗ₜ s)))).trans (congrArg _ ?_))
    exact (w026404 1 (π s)).trans (by simp)
  · rw [Ideal.mk_ker, Ideal.map_span, Set.image_singleton] at w475049
    refine Eq.trans ?_ (w456038.symm.trans w475049)
    exact (Ideal.map_map Algebra.TensorProduct.includeRight.toRingHom f).symm.trans (congrArg (Ideal.map f) w794211.symm)

end w439130.w893729.w052580.w297497
