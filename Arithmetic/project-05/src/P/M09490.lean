module
public import P.M37905

@[expose] public section

noncomputable section
namespace w439130.v648205.w308999.w859968
open MvPolynomial w439130.V.w052580

variable {K : Type} [Field K] [CharZero K]

def w968610 (a : Fin 4 → K) : MvPolynomial (Fin 4) ℚ →+* MvPolynomial (Fin 1) K :=
  (aeval fun i => C (a i) * X 0 : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 1) K).toRingHom

theorem w804025 (a : Fin 4 → K) (p : MvPolynomial (Fin 4) ℚ) :
    w968610 a p = aeval (fun i => C (a i) * X 0 : Fin 4 → MvPolynomial (Fin 1) K) p := rfl

theorem w162373 (a : Fin 4 → K) {p : MvPolynomial (Fin 4) ℚ} (hp : w968610 a p = 0)
    (d : ℕ) : w968610 a (homogeneousComponent d p) = 0 := by
  have hh : ∀ j, w968610 a (homogeneousComponent j p) ∈ homogeneousSubmodule (Fin 1) K j := fun j => by
    rw [mem_homogeneousSubmodule, w804025]
    simpa using (homogeneousComponent_isHomogeneous j p).aeval _ fun i => isHomogeneous_C_mul_X (a i) 0
  have h := congrArg (homogeneousComponent d) hp
  rw [← sum_homogeneousComponent p, map_sum, map_sum, map_zero] at h
  rw [Finset.sum_eq_single d (fun j _ hj => by simp [homogeneousComponent_of_mem (hh j), Ne.symm hj])
    (fun hd => by
      rw [homogeneousComponent_eq_zero d p (by simp only [Finset.mem_range, not_lt] at hd; omega), map_zero,
        map_zero]), homogeneousComponent_of_mem (hh d)] at h
  simpa using h

def v439092 (a : Fin 4 → K) (h0 : a 0 = 1) : w475708 ℚ where
  M := 3
  ideal := RingHom.ker (w968610 a)
  isPrime := RingHom.ker_isPrime _
  homogeneous p hp d := w162373 a hp d
  relevant := ⟨0, fun h => by
    rw [RingHom.mem_ker, w804025, aeval_X] at h
    rw [h0, C_1, one_mul] at h
    exact X_ne_zero 0 h⟩

def w799053 : K →+* FractionRing (MvPolynomial (Fin 1) K) :=
  (algebraMap (MvPolynomial (Fin 1) K) (FractionRing (MvPolynomial (Fin 1) K))).comp C

omit [CharZero K] in
theorem w278591 : Function.Injective (w799053 (K := K)) :=
  (IsFractionRing.injective (MvPolynomial (Fin 1) K) _).comp (C_injective _ _)

def v842388 (a : Fin 4 → K) (h0 : a 0 = 1) : (v439092 a h0).w045115 →+* FractionRing (MvPolynomial (Fin 1) K) :=
  IsFractionRing.lift (A := MvPolynomial (Fin ((v439092 a h0).M + 1)) ℚ ⧸ (v439092 a h0).ideal)
    (g := (algebraMap (MvPolynomial (Fin 1) K) (FractionRing (MvPolynomial (Fin 1) K))).comp
      (RingHom.kerLift (w968610 a)))
    ((IsFractionRing.injective (MvPolynomial (Fin 1) K) _).comp (RingHom.kerLift_injective _))

theorem w189812 (a : Fin 4 → K) (h0 : a 0 = 1) (i : Fin 4) :
    v842388 a h0 ((v439092 a h0).v724479 i) = w799053 (a i) *
      algebraMap (MvPolynomial (Fin 1) K) (FractionRing (MvPolynomial (Fin 1) K)) (X 0) := by
  unfold v842388 w475708.v724479
  rw [IsFractionRing.lift_algebraMap]
  show algebraMap (MvPolynomial (Fin 1) K) _
    (RingHom.kerLift (w968610 a) (Ideal.Quotient.mk (RingHom.ker (w968610 a)) (X i))) = _
  rw [RingHom.kerLift_mk, w804025, aeval_X, map_mul]
  rfl

theorem w267524 (a : Fin 4 → K) (h0 : a 0 = 1) (i j : Fin 4) :
    v842388 a h0 ((v439092 a h0).v724479 i / (v439092 a h0).v724479 j) = w799053 (a i / a j) := by
  have hX : algebraMap (MvPolynomial (Fin 1) K) (FractionRing (MvPolynomial (Fin 1) K)) (X 0) ≠ 0 :=
    fun h => X_ne_zero (R := K) 0 ((IsFractionRing.injective _ _) (h.trans (map_zero _).symm))
  rw [map_div₀, w189812, w189812, mul_div_mul_right _ _ hX, map_div₀]

theorem w251784 (a : Fin 4 → K) (h0 : a 0 = 1) (z : (v439092 a h0).v777681) : ∃ k, w799053 k = v842388 a h0 z := by
  let F : IntermediateField ℚ (v439092 a h0).w045115 := ((w799053 (K := K)).fieldRange.comap (v842388 a h0)).toIntermediateField
    fun q => ⟨algebraMap ℚ K q, by rw [RingHom.map_rat_algebraMap, RingHom.map_rat_algebraMap]⟩
  have hF : (v439092 a h0).v777681 ≤ F := IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨i, j, -, rfl⟩
    exact ⟨a i / a j, (w267524 a h0 i j).symm⟩)
  exact hF z.2

def w877270 (a : Fin 4 → K) (h0 : a 0 = 1) (z : (v439092 a h0).v777681) : K := (w251784 a h0 z).choose

theorem w185400 (a : Fin 4 → K) (h0 : a 0 = 1) (z : (v439092 a h0).v777681) :
    w799053 (w877270 a h0 z) = v842388 a h0 z := (w251784 a h0 z).choose_spec

def w019792 (a : Fin 4 → K) (h0 : a 0 = 1) : (v439092 a h0).v777681 →+* K where
  toFun := w877270 a h0
  map_one' := w278591 (by
    rw [w185400, RingHom.map_one w799053, OneMemClass.coe_one, RingHom.map_one (v842388 a h0)])
  map_mul' x y := w278591 (by
    rw [w185400, RingHom.map_mul w799053, w185400, w185400, MulMemClass.coe_mul,
      RingHom.map_mul (v842388 a h0)])
  map_zero' := w278591 (by
    rw [w185400, RingHom.map_zero w799053, ZeroMemClass.coe_zero, RingHom.map_zero (v842388 a h0)])
  map_add' x y := w278591 (by
    rw [w185400, RingHom.map_add w799053, w185400, w185400, AddMemClass.coe_add,
      RingHom.map_add (v842388 a h0)])

theorem w306836 (a : Fin 4 → K) (h0 : a 0 = 1) (z : (v439092 a h0).v777681) :
    w799053 (w019792 a h0 z) = v842388 a h0 z := w185400 a h0 z

theorem w740252 (a : Fin 4 → K) (h0 : a 0 = 1) (i j : Fin 4) (h : (v439092 a h0).v724479 i / (v439092 a h0).v724479 j ∈ (v439092 a h0).v777681) :
    w019792 a h0 ⟨(v439092 a h0).v724479 i / (v439092 a h0).v724479 j, h⟩ = a i / a j :=
  w278591 (by rw [w306836, ← w267524])

end w439130.v648205.w308999.w859968
