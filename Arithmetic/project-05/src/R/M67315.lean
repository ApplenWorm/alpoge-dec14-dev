import Mathlib
import R.M86160
import R.M88175
import R.M73645
import R.M97060
import R.M26590
import R.M17658
import R.M27649

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

theorem w044898 {X : Scheme.{u}} (Z : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) : IsAffineOpen (Z.subschemeι ⁻¹ᵁ U) :=
  hU.preimage Z.subschemeι

private theorem w934167 (m : ℕ) (S : Finset (Fin m)) : Sᶜ.card = m - S.card := by
  rw [Finset.card_compl, Fintype.card_fin]

def w677404 (m : ℕ) (S : Finset (Fin m)) : Fin (m - S.card) ↪o Fin m :=
  Sᶜ.orderEmbOfFin (w934167 m S)

theorem w246968 (m : ℕ) (S : Finset (Fin m)) (i : Fin (m - S.card)) :
    w677404 m S i ∉ S :=
  Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Sᶜ (w934167 m S) i)

theorem w695951 (m : ℕ) (S : Finset (Fin m)) {j : Fin m} (hj : j ∉ S) :
    ∃ i : Fin (m - S.card), w677404 m S i = j := by
  have hmem : j ∈ (↑(Sᶜ) : Set (Fin m)) := Finset.mem_coe.mpr (Finset.mem_compl.mpr hj)
  rw [← Finset.range_orderEmbOfFin Sᶜ (w934167 m S)] at hmem
  obtain ⟨i, hi⟩ := hmem
  exact ⟨i, hi⟩

def w234372 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    Ideal (MvPolynomial (ULift.{u} (Fin m)) k) :=
  Ideal.span ((fun j : Fin m => MvPolynomial.X (ULift.up.{u} j)) '' (S : Set (Fin m)))

theorem w128603 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    w234372 k m S =
      Ideal.span ((fun j : Fin m => MvPolynomial.X (ULift.up.{u} j)) '' (S : Set (Fin m))) :=
  rfl

theorem w495795 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) {j : Fin m}
    (hj : j ∈ S) :
    MvPolynomial.X (ULift.up.{u} j) ∈ w234372 k m S :=
  Ideal.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩

def w299130 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    MvPolynomial (ULift.{u} (Fin (m - S.card))) k →ₐ[k] MvPolynomial (ULift.{u} (Fin m)) k :=
  MvPolynomial.aeval fun i : ULift.{u} (Fin (m - S.card)) =>
    MvPolynomial.X (ULift.up.{u} (w677404 m S i.down))

@[simp] theorem w410592 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (i : Fin (m - S.card)) :
    w299130 k m S (MvPolynomial.X (ULift.up.{u} i)) =
      MvPolynomial.X (ULift.up.{u} (w677404 m S i)) :=
  MvPolynomial.aeval_X _ _

theorem w357392 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (a : k) :
    w299130 k m S (MvPolynomial.C a) = MvPolynomial.C a := by
  show MvPolynomial.aeval
      (fun i : ULift.{u} (Fin (m - S.card)) => MvPolynomial.X (ULift.up.{u} (w677404 m S i.down)))
      (MvPolynomial.C a) = MvPolynomial.C a
  simp

private def w029036 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (j : ULift.{u} (Fin m)) : MvPolynomial (ULift.{u} (Fin (m - S.card))) k :=
  if h : j.down ∈ S then 0
  else MvPolynomial.X (ULift.up.{u} (Classical.choose (w695951 m S h)))

def w477373 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] MvPolynomial (ULift.{u} (Fin (m - S.card))) k :=
  MvPolynomial.aeval (w029036 k m S)

theorem w582418 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) {j : Fin m}
    (hj : j ∈ S) : w477373 k m S (MvPolynomial.X (ULift.up.{u} j)) = 0 := by
  have h1 : w477373 k m S (MvPolynomial.X (ULift.up.{u} j)) = w029036 k m S (ULift.up.{u} j) :=
    MvPolynomial.aeval_X _ _
  rw [h1]
  exact dif_pos hj

theorem w932491 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (i : Fin (m - S.card)) :
    w477373 k m S (MvPolynomial.X (ULift.up.{u} (w677404 m S i))) =
      MvPolynomial.X (ULift.up.{u} i) := by
  have hnot : w677404 m S i ∉ S := w246968 m S i
  have h1 : w477373 k m S (MvPolynomial.X (ULift.up.{u} (w677404 m S i)))
      = w029036 k m S (ULift.up.{u} (w677404 m S i)) := MvPolynomial.aeval_X _ _
  have h2 : w029036 k m S (ULift.up.{u} (w677404 m S i))
      = MvPolynomial.X (ULift.up.{u} (Classical.choose (w695951 m S hnot))) :=
    dif_neg hnot
  have h3 : Classical.choose (w695951 m S hnot) = i :=
    (w677404 m S).injective (Classical.choose_spec (w695951 m S hnot))
  rw [h1, h2, h3]

theorem w955474 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (a : k) :
    w477373 k m S (MvPolynomial.C a) = MvPolynomial.C a := by
  show MvPolynomial.aeval (w029036 k m S) (MvPolynomial.C a) = MvPolynomial.C a
  simp

theorem w866687 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    {q : MvPolynomial (ULift.{u} (Fin m)) k} (hq : q ∈ w234372 k m S) :
    w477373 k m S q = 0 := by
  have w441061 : w234372 k m S ≤ RingHom.ker ((w477373 k m S).toRingHom) := by
    rw [w128603, Ideal.span_le]
    rintro x ⟨j, hj, rfl⟩
    have hx : (w477373 k m S).toRingHom (MvPolynomial.X (ULift.up.{u} j)) = 0 :=
      w582418 k m S (Finset.mem_coe.mp hj)
    exact RingHom.mem_ker.mpr hx
  have h : q ∈ RingHom.ker ((w477373 k m S).toRingHom) := w441061 hq
  have h2 : (w477373 k m S).toRingHom q = 0 := RingHom.mem_ker.mp h
  exact h2

open scoped TensorProduct in
theorem w263189 {P A : Type u} [CommRing P] [CommRing A] {f : P →+* A}
    (hf : f.Etale) (I : Ideal P) :
    (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map).Etale := by
  let w688131 : Algebra P A := f.toAlgebra
  have hfA : Algebra.Etale P A := hf
  let instQuot : Algebra (P ⧸ I) (A ⧸ Ideal.map f I) :=
    (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map).toAlgebra
  have hqm : ∀ x : P, algebraMap (P ⧸ I) (A ⧸ Ideal.map f I) (Ideal.Quotient.mk I x)
      = Ideal.Quotient.mk (Ideal.map f I) (f x) := by
    intro x
    show Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map (Ideal.Quotient.mk I x) = _
    rw [Ideal.quotientMap_mk]
  have hst : IsScalarTower P (P ⧸ I) (A ⧸ Ideal.map f I) := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    show Ideal.Quotient.mk (Ideal.map f I) (f x)
      = algebraMap (P ⧸ I) (A ⧸ Ideal.map f I) (algebraMap P (P ⧸ I) x)
    rw [Ideal.Quotient.algebraMap_eq, hqm x]
  have hcomm : ∀ x : P, (1 : P ⧸ I) ⊗ₜ[P] (f x) = (Ideal.Quotient.mk I x) ⊗ₜ[P] (1 : A) := by
    intro x
    have h1 : (Algebra.TensorProduct.includeRight : A →ₐ[P] ((P ⧸ I) ⊗[P] A)) (f x)
        = algebraMap P ((P ⧸ I) ⊗[P] A) x :=
      AlgHom.commutes (Algebra.TensorProduct.includeRight : A →ₐ[P] ((P ⧸ I) ⊗[P] A)) x
    have h2 : (Algebra.TensorProduct.includeLeft : (P ⧸ I) →ₐ[P] ((P ⧸ I) ⊗[P] A))
        (Ideal.Quotient.mk I x) = algebraMap P ((P ⧸ I) ⊗[P] A) x :=
      AlgHom.commutes (Algebra.TensorProduct.includeLeft : (P ⧸ I) →ₐ[P] ((P ⧸ I) ⊗[P] A)) x
    have h3 : (Algebra.TensorProduct.includeRight : A →ₐ[P] ((P ⧸ I) ⊗[P] A)) (f x)
        = (1 : P ⧸ I) ⊗ₜ[P] (f x) := rfl
    have h4 : (Algebra.TensorProduct.includeLeft : (P ⧸ I) →ₐ[P] ((P ⧸ I) ⊗[P] A))
        (Ideal.Quotient.mk I x) = (Ideal.Quotient.mk I x) ⊗ₜ[P] (1 : A) := rfl
    rw [← h3, ← h4, h1, h2]
  have hb : ∀ (x : P) (a : A),
      (1 : P ⧸ I) ⊗ₜ[P] (f x * a) = (Ideal.Quotient.mk I x) ⊗ₜ[P] a := by
    intro x a
    have e1 : ((1 : P ⧸ I) ⊗ₜ[P] (f x)) * ((1 : P ⧸ I) ⊗ₜ[P] a)
        = (1 : P ⧸ I) ⊗ₜ[P] (f x * a) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    have e2 : ((Ideal.Quotient.mk I x) ⊗ₜ[P] (1 : A)) * ((1 : P ⧸ I) ⊗ₜ[P] a)
        = (Ideal.Quotient.mk I x) ⊗ₜ[P] a := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [← e1, ← e2, hcomm]
  obtain ⟨φ, hφ⟩ : ∃ φ : ((P ⧸ I) ⊗[P] A) →ₐ[P ⧸ I] (A ⧸ Ideal.map f I),
      ∀ (q : P ⧸ I) (a : A), φ (q ⊗ₜ[P] a)
        = algebraMap (P ⧸ I) (A ⧸ Ideal.map f I) q * Ideal.Quotient.mk (Ideal.map f I) a :=
    ⟨Algebra.TensorProduct.lift (Algebra.ofId (P ⧸ I) (A ⧸ Ideal.map f I))
        (Ideal.Quotient.mkₐ P (Ideal.map f I)) (fun _ _ => Commute.all _ _),
      fun q a => by
        simp [Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, Ideal.Quotient.mkₐ_eq_mk]⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (A ⧸ Ideal.map f I) →+* ((P ⧸ I) ⊗[P] A),
      ∀ a : A, ψ (Ideal.Quotient.mk (Ideal.map f I) a) = (1 : P ⧸ I) ⊗ₜ[P] a := by
    have w579418 : ∀ a ∈ Ideal.map f I,
        (Algebra.TensorProduct.includeRight : A →ₐ[P] ((P ⧸ I) ⊗[P] A)).toRingHom a = 0 := by
      have hle : Ideal.map f I ≤ RingHom.ker
          (Algebra.TensorProduct.includeRight : A →ₐ[P] ((P ⧸ I) ⊗[P] A)).toRingHom := by
        rw [Ideal.map_le_iff_le_comap]
        intro x hx
        rw [Ideal.mem_comap, RingHom.mem_ker]
        show (1 : P ⧸ I) ⊗ₜ[P] (f x) = 0
        rw [hcomm, Ideal.Quotient.eq_zero_iff_mem.mpr hx, TensorProduct.zero_tmul]
      intro a ha
      exact RingHom.mem_ker.mp (hle ha)
    exact ⟨Ideal.Quotient.lift (Ideal.map f I)
      (Algebra.TensorProduct.includeRight : A →ₐ[P] ((P ⧸ I) ⊗[P] A)).toRingHom w579418,
      fun _ => rfl⟩
  have hleft : ∀ t : ((P ⧸ I) ⊗[P] A), ψ (φ t) = t := by
    intro t
    refine TensorProduct.induction_on (motive := fun t => ψ (φ t) = t) t ?_ ?_ ?_
    · simp
    · intro q a
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [hφ, hqm, ← map_mul (Ideal.Quotient.mk (Ideal.map f I)), hψ]
      exact hb x a
    · intro u v hu w573381
      rw [map_add, map_add, hu, w573381]
  have hsurj : Function.Surjective φ := by
    intro b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨(1 : P ⧸ I) ⊗ₜ[P] a, by rw [hφ, map_one, one_mul]⟩
  have e : ((P ⧸ I) ⊗[P] A) ≃ₐ[P ⧸ I] (A ⧸ Ideal.map f I) :=
    AlgEquiv.ofBijective φ ⟨Function.LeftInverse.injective hleft, hsurj⟩
  have hbc : Algebra.Etale (P ⧸ I) ((P ⧸ I) ⊗[P] A) := inferInstance
  have hfe : Algebra.FormallyEtale (P ⧸ I) ((P ⧸ I) ⊗[P] A) := hbc.formallyEtale
  have hfp : Algebra.FinitePresentation (P ⧸ I) ((P ⧸ I) ⊗[P] A) := hbc.finitePresentation
  show Algebra.Etale (P ⧸ I) (A ⧸ Ideal.map f I)
  exact ⟨Algebra.FormallyEtale.of_equiv e, hfp.equiv e⟩

private theorem w568708 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (q : MvPolynomial (ULift.{u} (Fin (m - S.card))) k) :
    w477373 k m S (w299130 k m S q) = q := by
  have h : (w477373 k m S).comp (w299130 k m S) = AlgHom.id k _ := by
    refine MvPolynomial.algHom_ext fun i => ?_
    obtain ⟨i⟩ := i
    rw [AlgHom.comp_apply, w410592, w932491, AlgHom.id_apply]
  exact DFunLike.congr_fun h q

private theorem w991518 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (p : MvPolynomial (ULift.{u} (Fin m)) k) :
    Ideal.Quotient.mk (w234372 k m S) (w299130 k m S (w477373 k m S p))
      = Ideal.Quotient.mk (w234372 k m S) p := by
  have h : (Ideal.Quotient.mkₐ k (w234372 k m S)).comp
        ((w299130 k m S).comp (w477373 k m S))
      = Ideal.Quotient.mkₐ k (w234372 k m S) := by
    refine MvPolynomial.algHom_ext fun j => ?_
    obtain ⟨j⟩ := j
    by_cases hj : j ∈ S
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, w582418 k m S hj, map_zero, map_zero]
      symm
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact w495795 k m S hj
    · obtain ⟨i, rfl⟩ := w695951 m S hj
      rw [AlgHom.comp_apply, AlgHom.comp_apply, w932491, w410592]
  exact DFunLike.congr_fun h p

private theorem w258272 (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) :
    Function.Bijective
      ((Ideal.Quotient.mk (w234372 k m S)).comp (w299130 k m S).toRingHom) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro q hq
    have hq' : w299130 k m S q ∈ w234372 k m S :=
      (Ideal.Quotient.eq_zero_iff_mem).1 hq
    have h0 := w866687 k m S hq'
    rwa [w568708] at h0
  · intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨w477373 k m S p, ?_⟩
    show Ideal.Quotient.mk (w234372 k m S) (w299130 k m S (w477373 k m S p))
        = Ideal.Quotient.mk (w234372 k m S) p
    exact w991518 k m S p

theorem w003769 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    {A : Type u} [CommRing A] (f : MvPolynomial (ULift.{u} (Fin m)) k →+* A)
    (hf : f.Etale) (J : Ideal A) (w513829 : J = Ideal.map f (w234372 k m S)) :
    (((Ideal.Quotient.mk J).comp f).comp (w299130 k m S).toRingHom).Etale := by
  subst w513829
  have hcomp : ((Ideal.Quotient.mk (Ideal.map f (w234372 k m S))).comp f).comp
        (w299130 k m S).toRingHom
      = (Ideal.quotientMap (Ideal.map f (w234372 k m S)) f Ideal.le_comap_map).comp
        ((Ideal.Quotient.mk (w234372 k m S)).comp (w299130 k m S).toRingHom) :=
    RingHom.ext fun q => by
      simp only [RingHom.comp_apply, Ideal.quotientMap_mk]
  rw [hcomp]
  apply RingHom.Etale.stableUnderComposition
  · apply RingHom.Etale.of_bijective
    exact w258272 k m S
  · exact w263189 hf (w234372 k m S)

private theorem w823061 {k : Type u} [Field k] {n : ℕ}
    {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (f : MvPolynomial (ULift.{u} (Fin n)) k →+* A)
    (hfe : @Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) A _ _ f.toAlgebra)
    (ρ : A →+* B) (D : Derivation k A A) (D' : Derivation k B B)
    (hC : ∀ a : k, f (MvPolynomial.C a) = algebraMap k A a)
    (w749410 : ∀ a : k, ρ (algebraMap k A a) = algebraMap k B a)
    (hX : ∀ j : ULift.{u} (Fin n),
      ρ (D (f (MvPolynomial.X j))) = D' (ρ (f (MvPolynomial.X j))))
    (x : A) : ρ (D x) = D' (ρ x) := by
  let w688131 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) A := f.toAlgebra
  let w372390 : Algebra A B := ρ.toAlgebra
  let w949198 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) B := (ρ.comp f).toAlgebra
  have hst : IsScalarTower (MvPolynomial (ULift.{u} (Fin n)) k) A B :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have w311748 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) A := hfe
  have hfu : Algebra.FormallyUnramified (MvPolynomial (ULift.{u} (Fin n)) k) A := inferInstance
  have hsub : Subsingleton (KaehlerDifferential (MvPolynomial (ULift.{u} (Fin n)) k) A) :=
    Algebra.FormallyUnramified.subsingleton_kaehlerDifferential ..
  have key : ∀ a y : A, ρ (D (a * y)) - D' (ρ (a * y))
      = ρ a * (ρ (D y) - D' (ρ y)) + ρ y * (ρ (D a) - D' (ρ a)) := by
    intro a y
    simp only [Derivation.leibniz, map_mul, map_add, smul_eq_mul]
    ring
  have hP : ∀ q : MvPolynomial (ULift.{u} (Fin n)) k, ρ (D (f q)) = D' (ρ (f q)) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp [hC a, w749410 a]
    | add q₁ q₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul_X q j hq =>
        have hk := key (f q) (f (MvPolynomial.X j))
        rw [hq, hX j, sub_self, sub_self, mul_zero, mul_zero, add_zero, ← map_mul f] at hk
        exact sub_eq_zero.mp hk
  let G : Derivation (MvPolynomial (ULift.{u} (Fin n)) k) A B :=
    { toFun := fun y => ρ (D y) - D' (ρ y)
      map_add' := by
        intro a b
        show ρ (D (a + b)) - D' (ρ (a + b))
            = (ρ (D a) - D' (ρ a)) + (ρ (D b) - D' (ρ b))
        simp only [map_add]
        ring
      map_smul' := by
        intro r y
        show ρ (D (r • y)) - D' (ρ (r • y)) = r • (ρ (D y) - D' (ρ y))
        have hsA : r • y = f r * y := rfl
        have hsB : ∀ b : B, r • b = ρ (f r) * b := fun _ => rfl
        rw [hsA, hsB, key, hP r]
        ring
      map_one_eq_zero' := by
        show ρ (D 1) - D' (ρ 1) = 0
        simp
      leibniz' := by
        intro a b
        show ρ (D (a * b)) - D' (ρ (a * b))
            = a • (ρ (D b) - D' (ρ b)) + b • (ρ (D a) - D' (ρ a))
        have hsA : ∀ (a : A) (b : B), a • b = ρ a * b := fun _ _ => rfl
        rw [hsA, hsA]
        exact key a b }
  have hfin : ρ (D x) - D' (ρ x) = 0 := by
    have w062492 : (KaehlerDifferential.D (MvPolynomial (ULift.{u} (Fin n)) k) A) x = 0 :=
      Subsingleton.elim _ _
    have h2 : G.liftKaehlerDifferential
        ((KaehlerDifferential.D (MvPolynomial (ULift.{u} (Fin n)) k) A) x) = G x :=
      Derivation.liftKaehlerDifferential_comp_D G x
    rw [w062492, map_zero] at h2
    exact h2.symm
  exact sub_eq_zero.mp hfin

theorem w624375.w415454 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U V : X.Opens} {m : ℕ} (c : w624375 p U m)
    (hVU : V ≤ U) (j : Fin m) :
    (c.v243971 hVU).v724479 j = (X.presheaf.map (homOfLE hVU).op).hom (c.v724479 j) := by
  have key : ∀ {A B C D : (Opens ↥X)ᵒᵖ} {R : CommRingCat.{u}} (f : R ⟶ X.presheaf.obj A)
      (α : A ⟶ B) (β : B ⟶ D) (γ : A ⟶ C) (δ : C ⟶ D) (z : R),
      (X.presheaf.map β).hom ((f ≫ X.presheaf.map α).hom z)
        = (X.presheaf.map δ).hom ((X.presheaf.map γ).hom (f.hom z)) := by
    intro A B C D R f α β γ δ z
    have h : X.presheaf.map α ≫ X.presheaf.map β = X.presheaf.map γ ≫ X.presheaf.map δ :=
      (X.presheaf.map_comp α β).symm.trans
        ((congrArg X.presheaf.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _))).trans
          (X.presheaf.map_comp γ δ))
    exact congrArg (fun g : X.presheaf.obj A ⟶ X.presheaf.obj D => g.hom (f.hom z)) h
  simp [w624375.v243971, w624375.v724479]
  all_goals
    first
      | rfl
      | exact key _ _ _ _ _ _

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
  {U : X.Opens} {m : ℕ}

theorem w624375.w684096 (c : w624375 p U m) (hU : IsAffineOpen U)
    (Z : X.IdealSheafData) (S : Finset (Fin m)) (h : w360251 Z U = c.w230504 S) :
    Ideal.map c.w501774 (w234372 k m S) = Z.ideal ⟨U, hU⟩ := by
  have w990265 : (fun j : Fin m => c.w501774 (MvPolynomial.X (ULift.up.{u} j))) = c.v724479 :=
    funext fun j => c.w162317 j
  rw [c.w301477 hU Z S h, w128603, Ideal.map_span]
  congr 1
  rw [Set.image_image]
  exact congrArg (fun g => g '' (S : Set (Fin m))) w990265

def w624375.w420607 (c : w624375 p U m) (Z : X.IdealSheafData)
    (S : Finset (Fin m)) (i : ULift.{u} (Fin (m - S.card))) :
    Γ((Z.subschemeι ⁻¹ᵁ U).toScheme, ⊤) :=
  (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
    ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.v724479 (w677404 m S i.down)))

private theorem w164807 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : Γ(C, ⊤)) :
    ((f ≫ g).appTop).hom x = (f.appTop).hom ((g.appTop).hom x) := rfl

private theorem w545494 {A B : CommRingCat.{u}} (e : A ≅ B) (x : A) :
    e.inv.hom (e.hom.hom x) = x := by
  simp

private theorem w967156 {A B : CommRingCat.{u}} (e : A ≅ B) (x : B) :
    e.hom.hom (e.inv.hom x) = x := by
  simp

private theorem w259434 {A B : CommRingCat.{u}} (e : A ≅ B) :
    Function.Bijective e.inv.hom := by
  constructor
  · intro x y hxy
    have h := congrArg e.hom.hom hxy
    rwa [w967156, w967156] at h
  · intro x
    exact ⟨e.hom.hom x, w545494 e x⟩

private theorem w322448 {A B : Scheme.{u}} (e : A ≅ B) (x : Γ(A, ⊤)) :
    (e.hom.appTop).hom ((e.inv.appTop).hom x) = x := by
  have h1 : ((e.hom ≫ e.inv).appTop).hom x
      = ((CategoryTheory.CategoryStruct.id A : A ⟶ A).appTop).hom x := by rw [e.hom_inv_id]
  rw [w164807] at h1
  rw [h1]
  simp

private theorem w275526 (K : Type u) [Field K] (n : ℕ)
    (x : MvPolynomial (ULift.{u} (Fin n)) K) :
    w253563 K n x =
      ((AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).hom.appTop).hom
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv.hom x) :=
  rfl

private theorem w243291 (K : Type u) [Field K] (n : ℕ) (i : ULift.{u} (Fin n)) :
    w253563 K n (MvPolynomial.X i) =
      AffineSpace.coord (Spec (CommRingCat.of K)) i := by
  have h := AffineSpace.SpecIso_inv_appTop_coord (CommRingCat.of K) i
  rw [w275526, ← h]
  exact w322448
    (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)) _

private theorem w233629 (K : Type u) [Field K] (n : ℕ) (a : K) :
    w253563 K n (MvPolynomial.C a) =
      ((w382548 K n).appTop).hom
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom a) := by
  have w330382 : (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).inv ≫
      w382548 K n =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K)) :=
    AffineSpace.SpecIso_inv_over ..
  have w536100 : (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).hom ≫
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K))
      = w382548 K n := by
    rw [← w330382, Iso.hom_inv_id_assoc]
  have h1 : ((Scheme.ΓSpecIso
        (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv).hom (MvPolynomial.C a)
      = ((Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K))).appTop).hom
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom a) := by
    have w083233 := Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K))
    show ((CommRingCat.ofHom (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K)) ≫
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv).hom a = _
    conv_lhs => rw [w083233]
    rfl
  rw [w275526, h1, ← w164807, w536100]

private theorem w005143 {R T : CommRingCat.{u}} (φ : R ⟶ T) (hφ : φ.hom.Etale) :
    Etale (Spec.map φ) := by
  rw [AlgebraicGeometry.HasRingHomProperty.Spec_iff (P := @Etale)]
  exact hφ

private theorem w328449 {w189631 : Scheme.{u}} [IsAffine w189631]
    {K : Type u} [Field K]
    {n : ℕ} (q : w189631 ⟶ Spec (CommRingCat.of K)) (v : ULift.{u} (Fin n) → Γ(w189631, ⊤))
    (w573381 : (((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv ≫
      (AffineSpace.homOfVector q v ≫
        (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).hom).appTop).hom).Etale) :
    Etale (AffineSpace.homOfVector q v) := by
  set f := AffineSpace.homOfVector q v
  set e := AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)
  set φ := (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv ≫
      (f ≫ e.hom).appTop with hφ
  have w063781 : φ.hom.Etale := w573381
  have nat : (f ≫ e.hom) ≫
      (Spec (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).toSpecΓ
      = w189631.toSpecΓ ≫ Spec.map (f ≫ e.hom).appTop := Scheme.toSpecΓ_naturality _
  have key : f = w189631.toSpecΓ ≫ Spec.map φ ≫ e.inv := by
    rw [hφ, Spec.map_comp]
    calc f = ((f ≫ e.hom) ≫
        (Spec (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).toSpecΓ) ≫
          Spec.map (Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv ≫ e.inv := by simp
      _ = (w189631.toSpecΓ ≫ Spec.map (f ≫ e.hom).appTop) ≫
          Spec.map (Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv ≫ e.inv := by rw [nat]
      _ = w189631.toSpecΓ ≫ (Spec.map (f ≫ e.hom).appTop ≫
          Spec.map (Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv) ≫ e.inv := by
            simp [Category.assoc]
  have : Etale (Spec.map φ) := w005143 φ w063781
  rw [key]
  infer_instance

private theorem w340801 {w189631 : Scheme.{u}} {K : Type u} [Field K] {n : ℕ}
    (F : w189631 ⟶ w517865 K n) (x : MvPolynomial (ULift.{u} (Fin n)) K) :
    (((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv ≫
        (F ≫ (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).hom).appTop).hom) x
      = (F.appTop).hom (w253563 K n x) := by
  rw [w275526]
  show ((F ≫ (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).hom).appTop).hom
      ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv.hom x) = _
  rw [w164807]

private theorem w123390 (w873665 : X.IdealSheafData) (w752047 : X.Opens)
    (hUo : IsAffineOpen w752047) (z : Γ(X, w752047)) :
    (w873665.subschemeι.appLE w752047 (w873665.subschemeι ⁻¹ᵁ w752047) le_rfl).hom z
      = (w873665.subschemeObjIso ⟨w752047, hUo⟩).inv.hom
          (Ideal.Quotient.mk (w873665.ideal ⟨w752047, hUo⟩) z) := by
  have hh : w873665.subschemeι.app w752047
      = CommRingCat.ofHom (Ideal.Quotient.mk (w873665.ideal ⟨w752047, hUo⟩)) ≫
        (w873665.subschemeObjIso ⟨w752047, hUo⟩).inv :=
    Scheme.IdealSheafData.subschemeι_app w873665 ⟨w752047, hUo⟩
  have h2 : w873665.subschemeι.appLE w752047 (w873665.subschemeι ⁻¹ᵁ w752047) le_rfl = w873665.subschemeι.app w752047 := by
    simp [Scheme.Hom.appLE]
  rw [h2]
  conv_lhs => rw [hh]
  rfl

private theorem w676545 (c : w624375 p U m)
    (x : MvPolynomial (ULift.{u} (Fin m)) k) :
    c.w501774 x = U.topIso.hom.hom (c.map.appTop.hom (w253563 k m x)) :=
  rfl

private theorem w859174 {w189631 w599615 : Scheme.{u}} (q : w189631 ⟶ w599615)
    (w873665 : w189631.IdealSheafData) (w752047 : w189631.Opens) (x : Γ(w599615, ⊤)) :
    (w873665.subschemeι ⁻¹ᵁ w752047).topIso.inv.hom
        ((w873665.subschemeι.appLE w752047 (w873665.subschemeι ⁻¹ᵁ w752047) le_rfl).hom
          (w752047.topIso.hom.hom (((w752047.ι ≫ q).appTop).hom x)))
      = (((w873665.subschemeι ⁻¹ᵁ w752047).ι ≫ (w873665.subschemeι ≫ q)).appTop).hom x := by
  have w341318 : q ⁻¹ᵁ (⊤ : w599615.Opens) = ⊤ := by simp
  have w841570 : (w873665.subschemeι ≫ q) ⁻¹ᵁ (⊤ : w599615.Opens) = ⊤ := by simp
  have e1 : w752047 ≤ q ⁻¹ᵁ (⊤ : w599615.Opens) := le_top.trans w341318.ge
  have e2 : (w873665.subschemeι ⁻¹ᵁ w752047) ≤ (w873665.subschemeι ≫ q) ⁻¹ᵁ (⊤ : w599615.Opens) :=
    le_top.trans w841570.ge
  have hq : (w752047.ι ≫ q).appTop = q.appLE ⊤ w752047 e1 ≫ w752047.topIso.inv :=
    (w081069 q w752047 e1).symm
  have w423175 : (w873665.subschemeι ≫ q).appLE ⊤ (w873665.subschemeι ⁻¹ᵁ w752047) e2 ≫
        (w873665.subschemeι ⁻¹ᵁ w752047).topIso.inv
      = ((w873665.subschemeι ⁻¹ᵁ w752047).ι ≫ (w873665.subschemeι ≫ q)).appTop :=
    w081069 (w873665.subschemeι ≫ q) (w873665.subschemeι ⁻¹ᵁ w752047) e2
  have key : (w752047.ι ≫ q).appTop ≫ w752047.topIso.hom ≫
        w873665.subschemeι.appLE w752047 (w873665.subschemeι ⁻¹ᵁ w752047) le_rfl ≫
          (w873665.subschemeι ⁻¹ᵁ w752047).topIso.inv
      = ((w873665.subschemeι ⁻¹ᵁ w752047).ι ≫ (w873665.subschemeι ≫ q)).appTop := by
    rw [hq, ← w423175, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc,
      Scheme.Hom.appLE_comp_appLE]
  show ((w752047.ι ≫ q).appTop ≫ w752047.topIso.hom ≫
      w873665.subschemeι.appLE w752047 (w873665.subschemeι ⁻¹ᵁ w752047) le_rfl ≫
        (w873665.subschemeι ⁻¹ᵁ w752047).topIso.inv).hom x = _
  rw [key]

private theorem w920947 (c : w624375 p U m)
    (hU : IsAffineOpen U) (Z : X.IdealSheafData) (S : Finset (Fin m)) :
    (((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin (m - S.card))) k))).inv ≫
        (AffineSpace.homOfVector ((Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p))
            (c.w420607 Z S) ≫
          (AffineSpace.SpecIso (ULift.{u} (Fin (m - S.card)))
            (CommRingCat.of k)).hom).appTop).hom)
      = ((((Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom).comp
            ((Z.subschemeObjIso ⟨U, hU⟩).inv.hom)).comp
          (((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)).comp c.w501774).comp
            (w299130 k m S).toRingHom)) := by
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · have w257393 : AffineSpace.homOfVector ((Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p))
        (c.w420607 Z S) ≫ w382548 k (m - S.card)
        = (Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p) := AffineSpace.homOfVector_over ..
    rw [w340801, w233629, ← w164807, w257393]
    show _ = (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
      ((Z.subschemeObjIso ⟨U, hU⟩).inv.hom
        (Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)
          (c.w501774 (w299130 k m S (MvPolynomial.C a)))))
    rw [w357392, w676545, w233629, ← w164807,
      c.w876678, ← w123390 Z U hU, w859174]
  · obtain ⟨i⟩ := i
    rw [w340801, w243291, AffineSpace.homOfVector_appTop_coord]
    show (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
        ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.v724479 (w677404 m S i)))
      = (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
        ((Z.subschemeObjIso ⟨U, hU⟩).inv.hom
          (Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)
            (c.w501774 (w299130 k m S (MvPolynomial.X (ULift.up.{u} i))))))
    rw [w410592, w624375.w162317, ← w123390 Z U hU]

theorem w624375.w410033 (c : w624375 p U m)
    (hU : IsAffineOpen U) (Z : X.IdealSheafData) (S : Finset (Fin m))
    (h : w360251 Z U = c.w230504 S) :
    Etale (AffineSpace.homOfVector ((Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p))
      (c.w420607 Z S)) := by
  have w814983 : IsAffine (Z.subschemeι ⁻¹ᵁ U).toScheme := w044898 Z hU
  refine w328449 _ _ ?_
  rw [w920947 c hU Z S]
  apply RingHom.Etale.stableUnderComposition
  · exact w003769 k m S c.w501774 (c.w042043 hU) (Z.ideal ⟨U, hU⟩)
      (c.w684096 hU Z S h).symm
  · apply RingHom.Etale.of_bijective
    exact (w259434 (Z.subschemeι ⁻¹ᵁ U).topIso).comp
      (w259434 (Z.subschemeObjIso ⟨U, hU⟩))

def w624375.w417310 (c : w624375 p U m) (hU : IsAffineOpen U)
    (Z : X.IdealSheafData) (S : Finset (Fin m)) (h : w360251 Z U = c.w230504 S) :
    w624375 (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U) (m - S.card) :=
  w624375.w430494 (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U) (c.w420607 Z S)
    (c.w410033 hU Z S h)

theorem w624375.w275204 (c : w624375 p U m) (hU : IsAffineOpen U)
    (Z : X.IdealSheafData) (S : Finset (Fin m)) (h : w360251 Z U = c.w230504 S)
    (i : Fin (m - S.card)) :
    (c.w417310 hU Z S h).v724479 i =
      (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.v724479 (w677404 m S i)) := by
  have w909957 : (c.w417310 hU Z S h).map =
      AffineSpace.homOfVector ((Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p))
        (c.w420607 Z S) :=
    w624375.w462867 (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U)
      (c.w420607 Z S) (c.w410033 hU Z S h)
  have w721131 : ((c.w417310 hU Z S h).map.appTop).hom
      (AffineSpace.coord (Spec (CommRingCat.of k))
        (ULift.up i : ULift.{u} (Fin (m - S.card))))
      = (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
          ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom
            (c.v724479 (w677404 m S i))) := by
    rw [w909957]
    apply AffineSpace.homOfVector_appTop_coord
  rw [w624375.w581783 (c.w417310 hU Z S h) i, w721131]
  exact w967156 _ _

private theorem w988421 (c : w624375 p U m) (hU : IsAffineOpen U)
    (Z : X.IdealSheafData) (S : Finset (Fin m)) (h : w360251 Z U = c.w230504 S)
    (x : MvPolynomial (ULift.{u} (Fin (m - S.card))) k) :
    (c.w417310 hU Z S h).w501774 x
      = (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom
          (c.w501774 (w299130 k m S x)) := by
  have w909957 : (c.w417310 hU Z S h).map =
      AffineSpace.homOfVector ((Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p))
        (c.w420607 Z S) :=
    w624375.w462867 (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U)
      (c.w420607 Z S) (c.w410033 hU Z S h)
  have hψ := DFunLike.congr_fun (w920947 c hU Z S) x
  simp only [RingHom.comp_apply] at hψ
  rw [w676545 (c.w417310 hU Z S h) x, w909957, ← w340801, hψ,
    w967156]
  exact (w123390 Z U hU _).symm

private theorem w505823 {W : Scheme.{u}} {A B C : (Opens ↥W)ᵒᵖ}
    (α : A ⟶ B) (β : B ⟶ C) (γ : A ⟶ C) :
    W.presheaf.map α ≫ W.presheaf.map β = W.presheaf.map γ :=
  (W.presheaf.map_comp α β).symm.trans
    (congrArg W.presheaf.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))

private theorem w885012 {W : Scheme.{u}} (V : W.Opens)
    (e : (⊤ : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ V) :
    V.ι.appLE V ⊤ e = V.topIso.inv := by
  simp [Scheme.Hom.appLE]
  exact w505823 _ _ _

private theorem w443465 (c : w624375 p U m)
    (hU : IsAffineOpen U)
    (Z : X.IdealSheafData) (S : Finset (Fin m)) (h : w360251 Z U = c.w230504 S)
    (i : Fin (m - S.card)) :
    ((c.w417310 hU Z S h).map.appTop).hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) =
      (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
        ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.v724479 (w677404 m S i))) := by
  simp [w624375.w417310, w624375.w462867,
    w624375.w420607]

theorem w624375.w886291 (c : w624375 p U m)
    (hU : IsAffineOpen U) (Z : X.IdealSheafData) (S : Finset (Fin m))
    (h : w360251 Z U = c.w230504 S) (i : Fin (m - S.card)) (E : X.IdealSheafData)
    (hE : w360251 E U = c.w230504 {w677404 m S i}) :
    w360251 (E.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U) =
      (c.w417310 hU Z S h).w230504 {i} := by
  have w440107 : IsAffineOpen (Z.subschemeι ⁻¹ᵁ U) := w044898 Z hU
  have w814983 : IsAffine (Z.subschemeι ⁻¹ᵁ U).toScheme := w440107
  have hAa : IsAffine (w517865 k (m - S.card)) := inferInstance
  have e1 : (⊤ : ((Z.subschemeι ⁻¹ᵁ U).toScheme).Opens) ≤
      (Z.subschemeι ⁻¹ᵁ U).ι ⁻¹ᵁ (Z.subschemeι ⁻¹ᵁ U) := by simp
  have w831488 : (w360251 (E.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U)).ideal
        ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.map ((Z.subschemeι ⁻¹ᵁ U).ι.appLE (Z.subschemeι ⁻¹ᵁ U) ⊤ e1).hom
        ((E.comap Z.subschemeι).ideal ⟨Z.subschemeι ⁻¹ᵁ U, w440107⟩) :=
    Scheme.IdealSheafData.w513275 (E.comap Z.subschemeι)
      (Z.subschemeι ⁻¹ᵁ U).ι ⟨Z.subschemeι ⁻¹ᵁ U, w440107⟩ ⟨⊤, isAffineOpen_top _⟩ e1
  have hL2 : (E.comap Z.subschemeι).ideal ⟨Z.subschemeι ⁻¹ᵁ U, w440107⟩ =
      Ideal.map (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (E.ideal ⟨U, hU⟩) :=
    Scheme.IdealSheafData.w513275 E Z.subschemeι ⟨U, hU⟩
      ⟨Z.subschemeι ⁻¹ᵁ U, w440107⟩ le_rfl
  have w643367 : E.ideal ⟨U, hU⟩ = Ideal.span {c.v724479 (w677404 m S i)} := by
    rw [c.w301477 hU E {w677404 m S i} hE, Finset.coe_singleton,
      Set.image_singleton]
  have hR1 : ((c.w417310 hU Z S h).w230504 {i}).ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.map ((c.w417310 hU Z S h).map.appTop).hom
        ((w774289 k (m - S.card) {i}).ideal ⟨⊤, isAffineOpen_top _⟩) := by
    rw [w624375.w165618]
    exact Scheme.IdealSheafData.w784848 _ _
  have w043364 : (w774289 k (m - S.card) {i}).ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)} := by
    rw [w583822, Scheme.IdealSheafData.w396587, Finset.coe_singleton,
      Set.image_singleton]
  refine Scheme.IdealSheafData.ext_of_isAffine ?_
  show (w360251 (E.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U)).ideal
      ⟨⊤, isAffineOpen_top _⟩ =
    ((c.w417310 hU Z S h).w230504 {i}).ideal ⟨⊤, isAffineOpen_top _⟩
  rw [w831488, hL2, w643367, hR1, w043364]
  simp only [Ideal.map_span, Set.image_singleton]
  rw [w443465, w885012]

theorem w475252 {X : Scheme.{u}} (Z : X.IdealSheafData)
    (U : X.Opens) (E : X.IdealSheafData) (hE : w360251 E U = ⊤) :
    w360251 (E.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U) = ⊤ := by
  rw [w830706] at hE
  rw [w830706, ← Scheme.IdealSheafData.comap_comp,
    ← morphismRestrict_ι Z.subschemeι U, Scheme.IdealSheafData.comap_comp, hE,
    Scheme.IdealSheafData.comap_top]

theorem w620545 {X : Scheme.{u}} (Z : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) :
    Function.Surjective (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom := by
  intro y
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (I := Z.ideal ⟨U, hU⟩)
    ((Z.subschemeObjIso ⟨U, hU⟩).hom.hom y)
  refine ⟨z, ?_⟩
  rw [w123390 Z U hU, hz]
  exact w545494 _ y

theorem w624375.w448911 [Algebra k Γ(X, U)]
    (halg : (algebraMap k Γ(X, U)) = w966520 k p U)
    (c : w624375 p U m) (hU : IsAffineOpen U) :
    ∃ B : Module.Basis (Fin m) Γ(X, U) (Derivation k Γ(X, U) Γ(X, U)),
      ∀ i j : Fin m, B i (c.v724479 j) = if j = i then 1 else 0 := by
  classical
  let w175795 : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.algebra
  have hst : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    rw [halg, MvPolynomial.algebraMap_eq]
    exact (w624375.w909018 c x).symm
  have hfe : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
    c.w808649 hU
  refine ⟨(w165449.w026912 k (ULift.{u} (Fin m)) Γ(X, U)).reindex
      (Equiv.ulift), fun i j => ?_⟩
  have hB : ((w165449.w026912 k (ULift.{u} (Fin m)) Γ(X, U)).reindex
        (Equiv.ulift)) i
      = w165449.w175951 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up i) := by
    rw [Module.Basis.reindex_apply, w165449.w872675]
    rfl
  have w721131 : c.v724479 j
      = w165449.v724479 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j) :=
    (w624375.w603858 c j).symm
  rw [hB, w721131, w165449.w400839]
  by_cases hij : j = i
  · subst hij
    simp
  · rw [if_neg (fun hh : (ULift.up i : ULift.{u} (Fin m)) = ULift.up j =>
      hij (congrArg ULift.down hh).symm), if_neg hij]

theorem w624375.w105920 (c : w624375 p U m)
    (hU : IsAffineOpen U) (Z : X.IdealSheafData) (S : Finset (Fin m))
    (h : w360251 Z U = c.w230504 S) [Algebra k Γ(X, U)]
    [Algebra k Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U)]
    (halg : (algebraMap k Γ(X, U)) = w966520 k p U)
    (w067769 : (algebraMap k Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U)) =
      w966520 k (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U))
    (i : Fin (m - S.card))
    (D : Derivation k Γ(X, U) Γ(X, U))
    (D' : Derivation k Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U)
      Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U))
    (hD : ∀ j : Fin m, D (c.v724479 j) = if j = w677404 m S i then 1 else 0)
    (hD' : ∀ j : Fin (m - S.card),
      D' ((c.w417310 hU Z S h).v724479 j) = if j = i then 1 else 0)
    (x : Γ(X, U)) :
    (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (D x) =
      D' ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom x) := by
  classical
  have w721131 : ∀ j : Fin m,
      (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (D (c.v724479 j))
        = D' ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.v724479 j)) := by
    intro j
    by_cases hj : j ∈ S
    · have w703215 : c.v724479 j ∈ Z.ideal ⟨U, hU⟩ := by
        rw [c.w301477 hU Z S h]
        exact Ideal.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩
      have w579418 : (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.v724479 j) = 0 := by
        rw [w123390 Z U hU, Ideal.Quotient.eq_zero_iff_mem.mpr w703215, map_zero]
      have w713276 : j ≠ w677404 m S i := fun hh => w246968 m S i (hh ▸ hj)
      rw [hD j, if_neg w713276, w579418]
      simp
    · obtain ⟨l, rfl⟩ := w695951 m S hj
      have w005232 : (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom
          (c.v724479 (w677404 m S l)) = (c.w417310 hU Z S h).v724479 l :=
        (w624375.w275204 c hU Z S h l).symm
      rw [hD (w677404 m S l), w005232, hD' l]
      by_cases hli : l = i
      · subst hli
        simp
      · rw [if_neg hli, if_neg (fun hh : w677404 m S l = w677404 m S i =>
          hli ((w677404 m S).injective hh))]
        exact map_zero _
  refine w823061 c.w501774 (c.w808649 hU)
    (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom D D' ?_ ?_ ?_ x
  · intro a
    rw [halg]
    exact c.w909018 a
  · intro a
    rw [halg, w067769, ← w624375.w909018 c a,
      ← w624375.w909018 (c.w417310 hU Z S h) a,
      w988421 c hU Z S h, w357392]
  · rintro ⟨j⟩
    rw [w624375.w162317]
    exact w721131 j

end w947660
