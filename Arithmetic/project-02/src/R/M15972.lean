import Mathlib

open scoped TensorProduct

namespace w947660
namespace w291920

universe u

section Data

variable {S R B : Type u} [CommRing S] [CommRing R] [CommRing B]
  [Algebra S R] [Algebra R B] {ι σ : Type} [Finite σ]
  (hsurj : Function.Surjective (algebraMap S R))
  (P : Algebra.SubmersivePresentation R B ι σ)

noncomputable def w475541 (j : σ) : MvPolynomial ι S :=
  Function.surjInv (MvPolynomial.map_surjective (algebraMap S R) hsurj) (P.relation j)

theorem w773973 (j : σ) :
    MvPolynomial.map (algebraMap S R) (w475541 hsurj P j) = P.relation j :=
  Function.surjInv_eq (MvPolynomial.map_surjective (algebraMap S R) hsurj) (P.relation j)

abbrev w855011 : Type u :=
  MvPolynomial ι S ⧸ Ideal.span (Set.range (w475541 hsurj P))

private theorem w961329 :
    Function.Surjective
      ⇑(MvPolynomial.aeval (fun i : ι =>
          Ideal.Quotient.mk (Ideal.span (Set.range (w475541 hsurj P))) (MvPolynomial.X i)) :
        MvPolynomial ι S →ₐ[S] w855011 hsurj P) := by
  have w214820 : (MvPolynomial.aeval (fun i : ι =>
      Ideal.Quotient.mk (Ideal.span (Set.range (w475541 hsurj P))) (MvPolynomial.X i)) :
        MvPolynomial ι S →ₐ[S] w855011 hsurj P) =
      Ideal.Quotient.mkₐ S (Ideal.span (Set.range (w475541 hsurj P))) :=
    MvPolynomial.algHom_ext (fun i => by simp)
  have h : ∀ q : MvPolynomial ι S,
      (MvPolynomial.aeval (fun i : ι =>
        Ideal.Quotient.mk (Ideal.span (Set.range (w475541 hsurj P))) (MvPolynomial.X i)) :
        MvPolynomial ι S →ₐ[S] w855011 hsurj P) q =
      Ideal.Quotient.mk (Ideal.span (Set.range (w475541 hsurj P))) q := by
    intro q
    rw [w214820]
    rfl
  intro x
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨q, h q⟩

noncomputable def w502422 : Algebra.Generators S (w855011 hsurj P) ι where
  val i := Ideal.Quotient.mk (Ideal.span (Set.range (w475541 hsurj P))) (MvPolynomial.X i)
  σ' := Function.surjInv (w961329 hsurj P)
  aeval_val_σ' := Function.surjInv_eq (w961329 hsurj P)

private theorem w922899 :
    Ideal.span (Set.range (w475541 hsurj P)) = (w502422 hsurj P).ker := by
  have w107972 : (w502422 hsurj P).val =
      fun i : ι => Ideal.Quotient.mk (Ideal.span (Set.range (w475541 hsurj P)))
        (MvPolynomial.X i) := rfl
  have h : (MvPolynomial.aeval (w502422 hsurj P).val :
        MvPolynomial ι S →ₐ[S] w855011 hsurj P) =
      Ideal.Quotient.mkₐ S (Ideal.span (Set.range (w475541 hsurj P))) :=
    MvPolynomial.algHom_ext fun i => by
      simp [w107972]
  have hq : ∀ q : MvPolynomial ι S,
      (MvPolynomial.aeval (w502422 hsurj P).val) q =
        Ideal.Quotient.mk (Ideal.span (Set.range (w475541 hsurj P))) q :=
    fun q => DFunLike.congr_fun h q
  refine Ideal.ext fun q => ?_
  have hmem : q ∈ (w502422 hsurj P).ker ↔
      (MvPolynomial.aeval (w502422 hsurj P).val) q = 0 := Iff.rfl
  rw [hmem, hq q, Ideal.Quotient.eq_zero_iff_mem]

noncomputable def w138883 : Algebra.Presentation S (w855011 hsurj P) ι σ where
  toGenerators := w502422 hsurj P
  relation := w475541 hsurj P
  span_range_relation_eq_ker := w922899 hsurj P

noncomputable def w665158 :
    Algebra.PreSubmersivePresentation S (w855011 hsurj P) ι σ where
  toPresentation := w138883 hsurj P
  map := P.map
  map_inj := P.map_inj

@[simp] theorem w445289 (j : σ) :
    (w665158 hsurj P).relation j = w475541 hsurj P j := rfl

@[simp] theorem w081917 :
    (w665158 hsurj P).map = P.map := rfl

abbrev w752423 : Type u := Localization.Away (w665158 hsurj P).jacobian

private theorem w503598 :
    IsUnit (Algebra.PreSubmersivePresentation.comp
      (Algebra.PreSubmersivePresentation.localizationAway (S := w752423 hsurj P)
        (w665158 hsurj P).jacobian) (w665158 hsurj P)).jacobian := by
  rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
    Algebra.smul_def]
  exact (IsLocalization.Away.algebraMap_isUnit (S := w752423 hsurj P)
      (w665158 hsurj P).jacobian).mul
    (Algebra.SubmersivePresentation.localizationAway (S := w752423 hsurj P)
      (w665158 hsurj P).jacobian).jacobian_isUnit

noncomputable def w070246 :
    Algebra.SubmersivePresentation S (w752423 hsurj P) (Unit ⊕ ι) (Unit ⊕ σ) where
  toPreSubmersivePresentation :=
    Algebra.PreSubmersivePresentation.comp
      (Algebra.PreSubmersivePresentation.localizationAway (S := w752423 hsurj P)
        (w665158 hsurj P).jacobian) (w665158 hsurj P)
  jacobian_isUnit := w503598 hsurj P

theorem w245234 [Finite ι] :
    Algebra.IsStandardSmooth S (w752423 hsurj P) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype σ := Fintype.ofFinite σ
  exact ⟨Unit ⊕ ι, Unit ⊕ σ, inferInstance, inferInstance, ⟨w070246 hsurj P⟩⟩

noncomputable def w024012 :
    MvPolynomial ι R →ₐ[R] R ⊗[S] w752423 hsurj P :=
  MvPolynomial.aeval fun i : ι =>
    (1 : R) ⊗ₜ[S] (algebraMap (w855011 hsurj P) (w752423 hsurj P)
      (Ideal.Quotient.mk (Ideal.span (Set.range (w475541 hsurj P))) (MvPolynomial.X i)))

private theorem w253328 (f : MvPolynomial ι S) :
    w024012 hsurj P (MvPolynomial.map (algebraMap S R) f) =
      (1 : R) ⊗ₜ[S] (algebraMap (w855011 hsurj P) (w752423 hsurj P)
        (Ideal.Quotient.mk (Ideal.span (Set.range (w475541 hsurj P))) f)) := by
  induction f using MvPolynomial.induction_on
  next a =>
    have hI : Ideal.Quotient.mk (Ideal.span (Set.range (w475541 hsurj P)))
        (MvPolynomial.C a) = algebraMap S (w855011 hsurj P) a := by
      rw [← MvPolynomial.algebraMap_eq]
      exact (Ideal.Quotient.mkₐ S (Ideal.span (Set.range (w475541 hsurj P)))).commutes a
    have hL : w024012 hsurj P (MvPolynomial.map (algebraMap S R) (MvPolynomial.C a))
        = algebraMap S (R ⊗[S] w752423 hsurj P) a := by
      rw [MvPolynomial.map_C]
      simp only [w024012, MvPolynomial.aeval_C]
      rw [← IsScalarTower.algebraMap_apply S R (R ⊗[S] w752423 hsurj P) a]
    rw [hL, hI, ← IsScalarTower.algebraMap_apply S (w855011 hsurj P) (w752423 hsurj P) a,
      Algebra.algebraMap_eq_smul_one a, Algebra.algebraMap_eq_smul_one a,
      Algebra.TensorProduct.one_def, TensorProduct.tmul_smul]
  next p q hp hq =>
    simp [hp, hq, TensorProduct.tmul_add]
  next p i hp =>
    have hX : w024012 hsurj P (MvPolynomial.X i)
        = (1 : R) ⊗ₜ[S] (algebraMap (w855011 hsurj P) (w752423 hsurj P)
            (Ideal.Quotient.mk (Ideal.span (Set.range (w475541 hsurj P)))
              (MvPolynomial.X i))) := by
      simp [w024012]
    simp [hp, hX, Algebra.TensorProduct.tmul_mul_tmul]

private theorem w316945 (j : σ) :
    w024012 hsurj P (P.relation j) = 0 := by
  have hz : Ideal.Quotient.mk (Ideal.span (Set.range (w475541 hsurj P)))
      (w475541 hsurj P j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j))
  have h := w253328 hsurj P (w475541 hsurj P j)
  rw [w773973 hsurj P j, hz] at h
  simpa using h

private theorem w059596 (q : MvPolynomial ι R)
    (hq : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B) q = 0) :
    w024012 hsurj P q = 0 := by
  have hmem : q ∈ Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val]
    simpa only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hq
  have hsub : Ideal.span (Set.range P.relation) ≤
      RingHom.ker (w024012 hsurj P : MvPolynomial ι R →+* R ⊗[S] w752423 hsurj P) := by
    rw [Ideal.span_le]
    rintro x ⟨j, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.coe_toRingHom]
    exact w316945 hsurj P j
  simpa only [RingHom.mem_ker, AlgHom.coe_toRingHom] using hsub hmem

private theorem w048112 :
    w024012 hsurj P (P.σ' 1) = 1 := by
  have h1 : (MvPolynomial.aeval P.val) (P.σ' (1 : B) - 1) = 0 := by
    rw [map_sub, map_one, P.aeval_val_σ' 1, sub_self]
  have hA : P.σ' (1 : B) - 1 ∈ Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val]
    exact RingHom.mem_ker.mpr h1
  have hsub : Ideal.span (Set.range P.relation) ≤
      RingHom.ker (w024012 hsurj P).toRingHom := by
    rw [Ideal.span_le]
    intro x hx
    obtain ⟨j, rfl⟩ := hx
    exact w316945 hsurj P j
  have h0 : w024012 hsurj P (P.σ' (1 : B) - 1) = 0 :=
    RingHom.mem_ker.mp (hsub hA)
  rw [map_sub, map_one] at h0
  linear_combination h0

private theorem w916440 (x y : B) :
    w024012 hsurj P (P.σ' (x * y)) =
      w024012 hsurj P (P.σ' x) * w024012 hsurj P (P.σ' y) := by
  have w441061 : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B)
      (P.σ' (x * y) - P.σ' x * P.σ' y) = 0 := by
    simp [P.aeval_val_σ']
  have h := w059596 hsurj P _ w441061
  rw [map_sub, map_mul] at h
  linear_combination h

private theorem w349546 :
    w024012 hsurj P (P.σ' 0) = 0 := by
  have hrel : ∀ j : σ, w024012 hsurj P (P.relation j) = 0 := by
    intro j
    have hq : Ideal.Quotient.mk (Ideal.span (Set.range (w475541 hsurj P)))
        (w475541 hsurj P j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
    rw [← w773973 hsurj P j, w253328]
    simp [hq]
  have h0 : (MvPolynomial.aeval P.val) (P.σ' (0 : B)) = 0 := P.aeval_val_σ' 0
  have hmem : P.σ' (0 : B) ∈ Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val]
    exact RingHom.mem_ker.mpr h0
  have hsub : Ideal.span (Set.range P.relation) ≤
      RingHom.ker (w024012 hsurj P).toRingHom := by
    rw [Ideal.span_le]
    rintro x ⟨j, rfl⟩
    exact SetLike.mem_coe.mpr (RingHom.mem_ker.mpr (hrel j))
  exact RingHom.mem_ker.mp (hsub hmem)

private theorem w184036 (x y : B) :
    w024012 hsurj P (P.σ' (x + y)) =
      w024012 hsurj P (P.σ' x) + w024012 hsurj P (P.σ' y) := by
  have h1 : (MvPolynomial.aeval P.val) (P.σ' (x + y) - (P.σ' x + P.σ' y)) = 0 := by
    rw [map_sub, map_add, P.aeval_val_σ' (x + y), P.aeval_val_σ' x, P.aeval_val_σ' y, sub_self]
  have hA : P.σ' (x + y) - (P.σ' x + P.σ' y) ∈ Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val]
    exact RingHom.mem_ker.mpr h1
  have hsub : Ideal.span (Set.range P.relation) ≤
      RingHom.ker (w024012 hsurj P).toRingHom := by
    rw [Ideal.span_le]
    intro z hz
    obtain ⟨j, rfl⟩ := hz
    exact w316945 hsurj P j
  have h0 : w024012 hsurj P (P.σ' (x + y) - (P.σ' x + P.σ' y)) = 0 :=
    RingHom.mem_ker.mp (hsub hA)
  rw [map_sub, map_add] at h0
  linear_combination h0

private theorem w704541 (r : R) :
    w024012 hsurj P (P.σ' (algebraMap R B r)) =
      algebraMap R (R ⊗[S] w752423 hsurj P) r := by
  have h1 : (MvPolynomial.aeval P.val) (P.σ' (algebraMap R B r) - MvPolynomial.C r) = 0 := by
    rw [map_sub, P.aeval_val_σ' (algebraMap R B r), MvPolynomial.aeval_C, sub_self]
  have hA : P.σ' (algebraMap R B r) - MvPolynomial.C r ∈
      Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val]
    exact RingHom.mem_ker.mpr h1
  have hsub : Ideal.span (Set.range P.relation) ≤
      RingHom.ker (w024012 hsurj P).toRingHom := by
    rw [Ideal.span_le]
    intro z hz
    obtain ⟨j, rfl⟩ := hz
    exact w316945 hsurj P j
  have h0 : w024012 hsurj P (P.σ' (algebraMap R B r) - MvPolynomial.C r) = 0 :=
    RingHom.mem_ker.mp (hsub hA)
  have hC : w024012 hsurj P (MvPolynomial.C r) =
      algebraMap R (R ⊗[S] w752423 hsurj P) r := by
    have w900903 := (w024012 hsurj P).commutes r
    rwa [MvPolynomial.algebraMap_eq] at w900903
  rw [map_sub, hC] at h0
  linear_combination h0

noncomputable def w859356 : B →ₐ[R] R ⊗[S] w752423 hsurj P where
  toFun b := w024012 hsurj P (P.σ' b)
  map_one' := w048112 hsurj P
  map_mul' := w916440 hsurj P
  map_zero' := w349546 hsurj P
  map_add' := w184036 hsurj P
  commutes' := w704541 hsurj P

theorem w551874 (q : MvPolynomial ι R) :
    w859356 hsurj P (MvPolynomial.aeval P.val q) = w024012 hsurj P q := by
  have w441061 : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B)
      (P.σ' ((MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B) q) - q) = 0 := by
    rw [map_sub, P.aeval_val_σ', sub_self]
  have h := w059596 hsurj P _ w441061
  rw [map_sub] at h
  have hf : w859356 hsurj P ((MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B) q)
      = w024012 hsurj P
          (P.σ' ((MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B) q)) := rfl
  rw [hf]
  linear_combination h

section Tower

variable [Algebra S B] [IsScalarTower S R B]

theorem w247094 (q : MvPolynomial ι S)
    (hq : q ∈ Ideal.span (Set.range (w475541 hsurj P))) :
    (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B) q = 0 := by
  have hsub : Ideal.span (Set.range (w475541 hsurj P)) ≤
      RingHom.ker (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B).toRingHom := by
    rw [Ideal.span_le]
    rintro x ⟨j, rfl⟩
    have hmem : P.relation j ∈ Ideal.span (Set.range P.relation) :=
      Ideal.subset_span ⟨j, rfl⟩
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val] at hmem
    have h0 : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B) (P.relation j) = 0 := by
      simpa only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hmem
    have h1 : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B)
        (MvPolynomial.map (algebraMap S R) (w475541 hsurj P j)) =
          (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B) (w475541 hsurj P j) := by
      rw [MvPolynomial.aeval_map_algebraMap]
    rw [w773973 hsurj P j] at h1
    have h2 : (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B)
        (w475541 hsurj P j) = 0 := by
      rw [← h1]
      exact h0
    simpa only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] using h2
  simpa only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hsub hq

noncomputable def w290417 : w855011 hsurj P →ₐ[S] B :=
  Ideal.Quotient.liftₐ (Ideal.span (Set.range (w475541 hsurj P)))
    (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B)
    (w247094 hsurj P)

@[simp] theorem w849959 (q : MvPolynomial ι S) :
    w290417 hsurj P
        (Ideal.Quotient.mk (Ideal.span (Set.range (w475541 hsurj P))) q) =
      (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B) q := rfl

private theorem w548285 :
    IsUnit ((w290417 hsurj P).toRingHom (w665158 hsurj P).jacobian) := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  have w107972 : (w665158 hsurj P).val =
      fun i : ι => Ideal.Quotient.mk (Ideal.span (Set.range (w475541 hsurj P)))
        (MvPolynomial.X i) := rfl
  have w062960 : ∀ q : MvPolynomial ι S,
      (MvPolynomial.aeval (w665158 hsurj P).val) q =
        Ideal.Quotient.mk (Ideal.span (Set.range (w475541 hsurj P))) q := by
    have h : (MvPolynomial.aeval (w665158 hsurj P).val :
          MvPolynomial ι S →ₐ[S] w855011 hsurj P) =
        Ideal.Quotient.mkₐ S (Ideal.span (Set.range (w475541 hsurj P))) :=
      MvPolynomial.algHom_ext fun i => by simp [w107972]
    exact fun q => DFunLike.congr_fun h q
  have w841431 : ∀ a b : σ,
      MvPolynomial.map (algebraMap S R) ((w665158 hsurj P).jacobiMatrix a b)
        = P.jacobiMatrix a b := by
    intro a b
    rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply,
      Algebra.PreSubmersivePresentation.jacobiMatrix_apply, w081917,
      w445289, ← MvPolynomial.pderiv_map, w773973]
  have h1 : (w665158 hsurj P).jacobiMatrix.map
      (MvPolynomial.map (algebraMap S R)) = P.jacobiMatrix := by
    refine Matrix.ext fun a b => ?_
    rw [Matrix.map_apply]
    exact w841431 a b
  have w557112 : MvPolynomial.map (algebraMap S R)
      ((w665158 hsurj P).jacobiMatrix.det) = P.jacobiMatrix.det := by
    calc MvPolynomial.map (algebraMap S R) ((w665158 hsurj P).jacobiMatrix.det)
        = ((w665158 hsurj P).jacobiMatrix.map
            (MvPolynomial.map (algebraMap S R))).det := RingHom.map_det ..
      _ = P.jacobiMatrix.det := by rw [h1]
  have w839087 : (w665158 hsurj P).jacobian =
      Ideal.Quotient.mk (Ideal.span (Set.range (w475541 hsurj P)))
        ((w665158 hsurj P).jacobiMatrix.det) := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
    exact w062960 _
  have w627974 : P.jacobian =
      (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B) P.jacobiMatrix.det := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,
      Algebra.Generators.algebraMap_apply]
  have h2 : IsUnit (w290417 hsurj P ((w665158 hsurj P).jacobian)) := by
    have w036682 : w290417 hsurj P ((w665158 hsurj P).jacobian) = P.jacobian := by
      rw [w839087, w849959, w627974, ← w557112]
      simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
      rw [← IsScalarTower.algebraMap_eq S R B]
    rw [w036682]
    exact P.jacobian_isUnit
  simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using h2

private theorem w501148 (s : S) :
    ((IsLocalization.Away.lift (w665158 hsurj P).jacobian
        (w548285 hsurj P) : w752423 hsurj P →+* B))
      (algebraMap S (w752423 hsurj P) s) = algebraMap S B s := by
  have h : ∀ x : w855011 hsurj P,
      ((IsLocalization.Away.lift (w665158 hsurj P).jacobian
          (w548285 hsurj P) : w752423 hsurj P →+* B))
        (algebraMap (w855011 hsurj P) (w752423 hsurj P) x) =
        (w290417 hsurj P).toRingHom x := by
    intro x
    exact IsLocalization.lift_eq ..
  rw [IsScalarTower.algebraMap_apply S (w855011 hsurj P) (w752423 hsurj P) s, h]
  exact (w290417 hsurj P).commutes s

noncomputable def w360106 : w752423 hsurj P →ₐ[S] B :=
  { (IsLocalization.Away.lift (w665158 hsurj P).jacobian
      (w548285 hsurj P) : w752423 hsurj P →+* B) with
    commutes' := w501148 hsurj P }

theorem w784799 (x : w855011 hsurj P) :
    w360106 hsurj P (algebraMap (w855011 hsurj P) (w752423 hsurj P) x) =
      w290417 hsurj P x := by
  have h : w360106 hsurj P (algebraMap (w855011 hsurj P) (w752423 hsurj P) x) =
      (IsLocalization.Away.lift (w665158 hsurj P).jacobian
        (w548285 hsurj P) : w752423 hsurj P →+* B)
        (algebraMap (w855011 hsurj P) (w752423 hsurj P) x) := rfl
  rw [h]
  simp only [IsLocalization.Away.lift_eq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

theorem w792211 : Function.Surjective (w360106 hsurj P) := by
  intro b
  obtain ⟨p, hp⟩ := MvPolynomial.map_surjective (algebraMap S R) hsurj (P.σ' b)
  have h1 : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B)
      (MvPolynomial.map (algebraMap S R) p) =
        (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B) p := by
    rw [MvPolynomial.aeval_map_algebraMap]
  refine ⟨algebraMap (w855011 hsurj P) (w752423 hsurj P)
    (Ideal.Quotient.mk (Ideal.span (Set.range (w475541 hsurj P))) p), ?_⟩
  rw [w784799, w849959, ← h1, hp]
  exact P.aeval_val_σ' b

noncomputable def v416033 : (R ⊗[S] w752423 hsurj P) →ₐ[R] B :=
  Algebra.TensorProduct.lift (Algebra.ofId R B) (w360106 hsurj P)
    (fun _ _ => Commute.all _ _)

private theorem w339480 (q : w855011 hsurj P) :
    w859356 hsurj P (w290417 hsurj P q) =
      (1 : R) ⊗ₜ[S] (algebraMap (w855011 hsurj P) (w752423 hsurj P) q) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  have h1 : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B)
      (MvPolynomial.map (algebraMap S R) p) =
        (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B) p := by
    rw [MvPolynomial.aeval_map_algebraMap]
  rw [w849959, ← h1, w551874]
  exact w253328 hsurj P p

private theorem w368100 (x : w752423 hsurj P) :
    w859356 hsurj P (w360106 hsurj P x) = (1 : R) ⊗ₜ[S] x := by
  have key : (w859356 hsurj P).toRingHom.comp (w360106 hsurj P).toRingHom =
      (Algebra.TensorProduct.includeRight :
        w752423 hsurj P →ₐ[S] R ⊗[S] w752423 hsurj P).toRingHom := by
    refine IsLocalization.ringHom_ext
      (Submonoid.powers (w665158 hsurj P).jacobian) ?_
    refine RingHom.ext fun q => ?_
    have h := w339480 hsurj P q
    rw [← w784799 hsurj P q] at h
    exact h
  exact DFunLike.congr_fun key x

theorem w236476 : Function.Bijective (v416033 hsurj P) := by
  constructor
  · have hleft : Function.LeftInverse (w859356 hsurj P) (v416033 hsurj P) := by
      intro t
      refine TensorProduct.induction_on
        (motive := fun t => w859356 hsurj P (v416033 hsurj P t) = t) t ?_ ?_ ?_
      · simp
      · intro r x
        have h1 : v416033 hsurj P (r ⊗ₜ[S] x)
            = algebraMap R B r * w360106 hsurj P x := by
          simp only [v416033, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply]
        have h2 : w859356 hsurj P (algebraMap R B r)
            = r ⊗ₜ[S] (1 : w752423 hsurj P) := (w859356 hsurj P).commutes r
        rw [h1, map_mul, h2, w368100,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      · intro a b ha hb
        rw [map_add, map_add, ha, hb]
    exact hleft.injective
  · intro b
    obtain ⟨x, hx⟩ := w792211 hsurj P b
    refine ⟨(1 : R) ⊗ₜ[S] x, ?_⟩
    rw [← hx]
    simp only [v416033, Algebra.TensorProduct.lift_tmul, map_one, one_mul]

noncomputable def w903003 : (R ⊗[S] w752423 hsurj P) ≃ₐ[R] B :=
  AlgEquiv.ofBijective (v416033 hsurj P) (w236476 hsurj P)

theorem w031099 (b' : w752423 hsurj P) :
    w903003 hsurj P (1 ⊗ₜ[S] b') = w360106 hsurj P b' := by
  have h : w903003 hsurj P (1 ⊗ₜ[S] b')
      = (Algebra.ofId R B) (1 : R) * w360106 hsurj P b' := rfl
  rw [h, map_one, one_mul]

end Tower

end Data

section Statement

variable (S R B : Type u) [CommRing S] [CommRing R] [CommRing B]
  [Algebra S R] [Algebra R B] [Algebra S B] [IsScalarTower S R B]

theorem w069491 [Algebra.IsStandardSmooth R B]
    (hsurj : Function.Surjective (algebraMap S R)) :
    ∃ (B' : Type u) (_ : CommRing B') (_ : Algebra S B') (f : B' →ₐ[S] B),
      Algebra.IsStandardSmooth S B' ∧ Function.Surjective f ∧
        ∃ e : (R ⊗[S] B') ≃ₐ[R] B, ∀ b' : B', e (1 ⊗ₜ[S] b') = f b' := by
  obtain ⟨ι, σ, hι, hσ, ⟨P⟩⟩ := ‹Algebra.IsStandardSmooth R B›
  have : Finite ι := hσ
  have : Finite σ := hι
  exact ⟨w752423 hsurj P, inferInstance, inferInstance, w360106 hsurj P,
    w245234 hsurj P, w792211 hsurj P,
    w903003 hsurj P, w031099 hsurj P⟩

end Statement

end w291920
end w947660
