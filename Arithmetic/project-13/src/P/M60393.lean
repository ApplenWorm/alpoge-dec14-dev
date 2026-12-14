import P.M31493

section

noncomputable section
namespace w439130.v262029.w374723.w838338
open MvPolynomial w439130.V w439130.V.w214750

namespace w283963

theorem w837499 {R L E : Type*} [CommRing R] [CommRing L] [Field E] {M : Submonoid R}
    [Algebra R L]
    [IsLocalization M L] {f : R →+* E} (hf : ∀ s : M, IsUnit (f s)) (a : R) (s : M) :
    IsLocalization.lift hf (IsLocalization.mk' L a s) = f a / f s := by
  rw [IsLocalization.lift_mk', div_eq_mul_inv]
  congr 1
  simp [Units.val_inv_eq_inv_val, IsUnit.coe_liftRight]

variable {K F ι : Type} [Field K] [Field F] (z : v294081 K F) (x : ι → F)
  (q : Ideal (MvPolynomial ι z.A))

def w631281 : MvPolynomial ι z.A →+* FractionRing (MvPolynomial ι z.A ⧸ q) :=
  (algebraMap _ _).comp (Ideal.Quotient.mk q)

theorem w553807 (r : MvPolynomial ι z.A) : w631281 z q r = 0 ↔ r ∈ q := by
  simp [w631281, Ideal.Quotient.eq_zero_iff_mem]

theorem v220271 (hK : Subfield.closure (z.A : Set K) = ⊤) : IsFractionRing z.A K := by
  refine IsFractionRing.of_field z.A K fun k => ?_
  have hk : k ∈ Subfield.closure (z.A : Set K) := hK ▸ Subfield.mem_top k
  obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.mp hk
  rw [Subring.closure_eq] at ha hb
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩

variable {z q} in
theorem w081065 {T : Finset ι}
    (hT : ∀ f : MvPolynomial T z.A, rename Subtype.val f ∈ q → f = 0) :
    Function.Injective ((w631281 z q).comp C) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h := hT (C a) (by rw [rename_C]; exact (w553807 z q _).mp ha)
  exact C_eq_zero.mp h

variable [q.IsPrime]

section Field

variable [IsFractionRing z.A K] (hC : Function.Injective ((w631281 z q).comp C))

def w018269 : K →+* FractionRing (MvPolynomial ι z.A ⧸ q) := IsFractionRing.lift hC

theorem w377290 (a : z.A) : w018269 z q hC a = w631281 z q (C a) :=
  IsFractionRing.lift_algebraMap hC a

theorem w097020 (r : MvPolynomial ι z.A) :
    eval₂ ((w018269 z q hC).comp z.A.subtype) (fun i => w631281 z q (X i)) r = w631281 z q r := by
  rw [← coe_eval₂Hom]
  exact RingHom.congr_fun (ringHom_ext (fun a => by simp [w377290]) fun i => by simp) r

end Field

abbrev w370988 : Ideal (MvPolynomial ι z.A) := RingHom.ker (eval₂Hom z.φ x)

instance : (w370988 z x).IsPrime := RingHom.ker_isPrime _

variable {x q}

theorem w703065 (hq : q ≤ w370988 z x) (s : (w370988 z x).primeCompl) :
    IsUnit (w631281 z q s) :=
  isUnit_iff_ne_zero.mpr fun h => s.2 (hq ((w553807 z q _).mp h))

variable (x) in
theorem w414213 (s : (w370988 z x).primeCompl) : IsUnit (eval₂Hom z.φ x s) :=
  isUnit_iff_ne_zero.mpr fun h => s.2 (RingHom.mem_ker.mpr h)

def w861748 (hq : q ≤ w370988 z x) : Localization.AtPrime (w370988 z x) →+* FractionRing
    (MvPolynomial ι z.A ⧸ q) :=
  IsLocalization.lift (w703065 z hq)

variable (x) in
def w095499 : Localization.AtPrime (w370988 z x) →+* F :=
  IsLocalization.lift (w414213 z x)

theorem w343097 (hq : q ≤ w370988 z x) : RingHom.ker (w861748 z hq) ≤
    RingHom.ker (w095499 z x) := by
  intro l hl
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (w370988 z x).primeCompl l
  rw [RingHom.mem_ker, w861748, w837499, div_eq_zero_iff] at hl
  have ha : eval₂Hom z.φ x a = 0 := by
    rcases hl with h | h
    · exact RingHom.mem_ker.mp (hq ((w553807 z q a).mp h))
    · exact absurd h (w703065 z hq s).ne_zero
  rw [RingHom.mem_ker, w095499, w837499, ha, zero_div]

def w795208 (hq : q ≤ w370988 z x) : v294081 (FractionRing (MvPolynomial ι z.A ⧸ q)) F where
  A := (w861748 z hq).range
  φ := (Ideal.Quotient.lift _ (w095499 z x) fun _ h =>
      RingHom.mem_ker.mp (w343097 z hq h)).comp
    (RingHom.quotientKerEquivRange (w861748 z hq)).symm.toRingHom

theorem w228585 (hq : q ≤ w370988 z x) (l : Localization.AtPrime (w370988 z x)) :
    w861748 z hq l ∈ (w795208 z hq).A :=
  ⟨l, rfl⟩

theorem w729264 (hq : q ≤ w370988 z x) (l : Localization.AtPrime (w370988 z x)) :
    (w795208 z hq).val (w861748 z hq l) = w095499 z x l := by
  simp only [v294081.val, w228585 z hq l, ↓reduceDIte]
  have h : (RingHom.quotientKerEquivRange (w861748 z hq)).symm
      ⟨w861748 z hq l, w228585 z hq l⟩ =
      Ideal.Quotient.mk _ l := by
    rw [RingEquiv.symm_apply_eq]
    rfl
  change Ideal.Quotient.lift _ (w095499 z x)
      (fun _ h => RingHom.mem_ker.mp (w343097 z hq h))
    ((RingHom.quotientKerEquivRange (w861748 z hq)).symm ⟨w861748 z hq l, _⟩) = _
  rw [h]
  exact Ideal.Quotient.lift_mk _ _ _

theorem w457475 (hq : q ≤ w370988 z x) : v547350 (w795208 z hq) := by
  rintro _ ⟨l, rfl⟩ w573381
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (w370988 z x).primeCompl l
  rw [w729264, w095499, w837499, div_ne_zero_iff] at w573381
  have ha : a ∈ (w370988 z x).primeCompl := fun h => w573381.1 (RingHom.mem_ker.mp h)
  refine ⟨IsLocalization.mk' _ (s : MvPolynomial ι z.A) ⟨a, ha⟩, ?_⟩
  simp only [w861748, w837499, inv_div]

end w283963

open w283963 in
theorem w747691 : w283963 := by
  intro K F ι _ _ _ _ _ z T x q hq hK w681560 hT
  have := hq
  have := v220271 z hK
  have hC := w081065 hT
  let _ : Algebra K (FractionRing (MvPolynomial ι z.A ⧸ q)) := (w018269 z q hC).toAlgebra
  have w000881 : ∀ r, eval₂ ((algebraMap K (FractionRing (MvPolynomial ι z.A ⧸ q))).comp z.A.subtype)
      (fun i => w631281 z q (X i)) r = w631281 z q r := w097020 z q hC
  refine ⟨FractionRing (MvPolynomial ι z.A ⧸ q), inferInstance, (w018269 z q hC).toAlgebra,
    fun i => w631281 z q (X i), w795208 z w681560, w457475 z w681560, fun f hf => ?_,
        fun i => ?_,
    fun r hr => by rw [w000881, w553807]; exact hr, ?_, ?_⟩
  · have e : algebraMap K _ f = w861748 z w681560
        (algebraMap (MvPolynomial ι z.A) (Localization.AtPrime (w370988 z x)) (C ⟨f, hf⟩)) := by
      rw [w861748, IsLocalization.lift_eq]
      exact w377290 z q hC ⟨f, hf⟩
    rw [e]
    refine ⟨w228585 z w681560 _, ?_⟩
    rw [w729264, w095499, IsLocalization.lift_eq]
    simp [v294081.val, hf]
  · have e : w631281 z q (X i) = w861748 z w681560
        (algebraMap (MvPolynomial ι z.A) (Localization.AtPrime (w370988 z x)) (X i)) := by
      rw [w861748, IsLocalization.lift_eq]
    change w631281 z q (X i) ∈ (w795208 z w681560).A ∧ (w795208 z w681560).val (w631281 z q (X i)) = x i
    rw [e]
    refine ⟨w228585 z w681560 _, ?_⟩
    rw [w729264, w095499, IsLocalization.lift_eq]
    simp
  · have w719260 : IsScalarTower z.A K (FractionRing (MvPolynomial ι z.A ⧸ q)) :=
      IsScalarTower.of_algebraMap_eq fun a => by
        rw [RingHom.algebraMap_toAlgebra, show algebraMap z.A K a = a from rfl, w377290,
          IsScalarTower.algebraMap_apply z.A (MvPolynomial ι z.A ⧸ q)]
        rfl
    have halg : algebraMap z.A (FractionRing (MvPolynomial ι z.A ⧸ q)) =
        (algebraMap K (FractionRing (MvPolynomial ι z.A ⧸ q))).comp z.A.subtype :=
      IsScalarTower.algebraMap_eq z.A K _
    have : Algebra.IsAlgebraic z.A K :=
      (IsFractionRing.comap_isAlgebraic_iff (A := z.A) (K := K) (C := K)).mpr inferInstance
    refine AlgebraicIndependent.extendScalars (R := z.A) K ?_
    rw [algebraicIndependent_iff]
    intro p hp
    refine hT p ((w553807 z q _).mp ?_)
    rw [← hp, ← w000881, show (fun t : T => w631281 z q (X (t : ι))) =
        (fun i => w631281 z q (X i)) ∘ Subtype.val
      from rfl, ← aeval_rename, aeval_def, halg]
  · have hmem : ∀ r, w631281 z q r ∈ IntermediateField.adjoin K
        (Set.range fun i => w631281 z q (X i)) := by
      intro r
      rw [← w000881]
      induction r using MvPolynomial.induction_on with
      | C a => simp
      | add p p' h h' => rw [eval₂_add]; exact add_mem h h'
      | mul_X p i h =>
        rw [eval₂_mul, eval₂_X]
        exact mul_mem h (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    rw [eq_top_iff]
    intro y _
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial ι z.A ⧸ q) y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact div_mem (hmem a) (hmem b)

end w439130.v262029.w374723.w838338
