import Mathlib
import P.M63191

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace w581521.v169275
open Matrix

section w440694
variable {n : ℕ} (L : w148367 n)

theorem w900251 (R : Type) [CommRing R] (i j : Fin n) :
    (L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R) -
      (L.c j).map (Int.cast : ℤ → R) * (L.c i).map (Int.cast : ℤ → R) =
      ∑ k, ((L.c i k j : ℤ) : R) • (L.c k).map (Int.cast : ℤ → R) := by
  have h := congrArg (fun M => (Int.castRingHom R).mapMatrix M) (L.jac i j)
  simp only [map_sub, map_mul, map_sum, map_zsmul, RingHom.mapMatrix_apply, Int.coe_castRingHom] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Int.cast_smul_eq_zsmul R]

theorem w367434 (R : Type) [CommRing R] (x : Fin n → R) :
    ad L R x = ∑ i, x i • (L.c i).map (Int.cast : ℤ → R) := rfl

theorem w958165 (R : Type) [CommRing R] (x y : Fin n → R) : ad L R (x + y) = ad L R x + ad L R y := by
  simp only [w367434, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem w005723 (R : Type) [CommRing R] (c : R) (x : Fin n → R) : ad L R (c • x) = c • ad L R x := by
  simp only [w367434, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem w030127 (R : Type) [CommRing R] (x y : Fin n → R) :
    ad L R (ad L R x *ᵥ y) = ad L R x * ad L R y - ad L R y * ad L R x := by
  have e1 : ad L R x * ad L R y - ad L R y * ad L R x =
      ∑ i, ∑ j, (x i * y j) • ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R) -
        (L.c j).map (Int.cast : ℤ → R) * (L.c i).map (Int.cast : ℤ → R)) := by
    simp only [w367434, Finset.sum_mul_sum, smul_mul_smul_comm, smul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
  rw [e1]
  simp only [w900251, Finset.smul_sum, smul_smul]
  rw [w367434]
  have e2 : ∀ k, (ad L R x *ᵥ y) k = ∑ i, ∑ j, x i * y j * ((L.c i k j : ℤ) : R) := by
    intro k
    simp only [Matrix.mulVec, dotProduct, w367434, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [e2, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

theorem w678953 (K : Type) [Field K] [CharZero K] (x : Fin n → K) : ad L K x *ᵥ x = 0 := by
  funext k
  have e : (ad L K x *ᵥ x) k = ∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K) := by
    simp only [Matrix.mulVec, dotProduct, w367434, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hS : (∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K)) = -∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := congrArg (fun t : ℤ => (t : K)) (L.alt j i k)
    simp only [Int.cast_neg] at h
    simp only [h]
    ring
  rw [e, Pi.zero_apply]
  have h2 : (2 : K) * ∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K) = 0 := by linear_combination hS
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd h two_ne_zero
  · exact h

def w694805 (_L : w148367 n) (K : Type) : Type := Fin n → K

variable (K : Type) [Field K] [CharZero K]

instance w694805.w421672 : AddCommGroup (w694805 L K) := inferInstanceAs (AddCommGroup (Fin n → K))
instance w694805.v857583 : Module K (w694805 L K) := inferInstanceAs (Module K (Fin n → K))
instance w694805.w608120 : FiniteDimensional K (w694805 L K) := inferInstanceAs (FiniteDimensional K (Fin n → K))

def w333388 : (Fin n → K) ≃ₗ[K] w694805 L K := LinearEquiv.refl K _

theorem w312036 (a b c : Fin n → K) : ad L K (a + b) *ᵥ c = ad L K a *ᵥ c + ad L K b *ᵥ c := by
  rw [w958165, Matrix.add_mulVec]

theorem w610729 (a b c : Fin n → K) :
    ad L K a *ᵥ (ad L K b *ᵥ c) = ad L K (ad L K a *ᵥ b) *ᵥ c + ad L K b *ᵥ (ad L K a *ᵥ c) := by
  rw [w030127, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  abel

instance w694805.w194842 : LieRing (w694805 L K) where
  bracket x y := (w333388 L K) (ad L K ((w333388 L K).symm x) *ᵥ (w333388 L K).symm y)
  add_lie x y z := w312036 L K x y z
  lie_add x y z := Matrix.mulVec_add (ad L K x) y z
  lie_self x := w678953 L K x
  leibniz_lie x y z := w610729 L K x y z

instance w694805.w328458 : LieAlgebra K (w694805 L K) where
  lie_smul c x y := Matrix.mulVec_smul (ad L K x) c y

theorem w989524 (x y : w694805 L K) :
    ⁅x, y⁆ = w333388 L K (ad L K ((w333388 L K).symm x) *ᵥ (w333388 L K).symm y) := rfl

end w440694

section w669162
variable {n : ℕ} (L : w148367 n) (K : Type) [Field K] [CharZero K]

theorem w499766 (x y : w694805 L K) :
    killingForm K (w694805 L K) x y =
      Matrix.trace (ad L K ((w333388 L K).symm x) * ad L K ((w333388 L K).symm y)) := by
  rw [killingForm_apply_apply]
  have h : LieAlgebra.ad K (w694805 L K) x ∘ₗ LieAlgebra.ad K (w694805 L K) y =
      (w333388 L K).conj (Matrix.toLin' (ad L K ((w333388 L K).symm x) * ad L K ((w333388 L K).symm y))) := by
    refine LinearMap.ext fun v => ?_
    exact (Matrix.mulVec_mulVec ((w333388 L K).symm v) (ad L K ((w333388 L K).symm x)) (ad L K ((w333388 L K).symm y)))
  rw [h, LinearMap.trace_conj', LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin n)),
    LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']

theorem w046025 (x y : Fin n → K) :
    Matrix.trace (ad L K x * ad L K y) = x ⬝ᵥ (w825663 L K *ᵥ y) := by
  have w592256 : ∀ i j, ((L.c i).map (Int.cast : ℤ → K) * (L.c j).map (Int.cast : ℤ → K)).trace =
      (((L.c i * L.c j).trace : ℤ) : K) := by
    intro i j
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
  rw [w367434, w367434, Finset.sum_mul_sum, Matrix.trace_sum]
  simp only [smul_mul_smul_comm, Matrix.trace_sum, Matrix.trace_smul, w592256, smul_eq_mul, dotProduct, Matrix.mulVec,
    w825663, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem w383405 (x y : w694805 L K) :
    killingForm K (w694805 L K) x y = ((w333388 L K).symm x) ⬝ᵥ (w825663 L K *ᵥ (w333388 L K).symm y) := by
  rw [w499766]; exact w046025 L K _ _

theorem w950311 (R : Type) [CommRing R] : w825663 L R = (Int.castRingHom R).mapMatrix (w825663 L ℤ) := by
  ext i j; simp [w825663]

theorem w064903 {J : Fin n → ℝ} (w513829 : J ∈ w715738 L) : (w825663 L ℤ).det ≠ 0 := by
  intro h0
  have hp := w513829.2.det_pos
  rw [Matrix.det_neg, Matrix.det_mul, w950311, ← RingHom.map_det, h0] at hp
  simp at hp

theorem w873765 {J : Fin n → ℝ} (w513829 : J ∈ w715738 L) : (w825663 L K).det ≠ 0 := by
  rw [w950311, ← RingHom.map_det]
  exact (Int.cast_ne_zero).mpr (w064903 L w513829)

theorem w966663 {J : Fin n → ℝ} (w513829 : J ∈ w715738 L) : LieAlgebra.IsKilling K (w694805 L K) := by
  have w557112 := w873765 L K w513829
  refine ⟨?_⟩
  rw [eq_bot_iff]
  intro x hx
  rw [LieIdeal.mem_killingCompl] at hx
  have h1 : w825663 L K *ᵥ ((w333388 L K).symm x) = 0 := by
    funext i
    have := hx (w333388 L K (Pi.single i 1)) (LieSubmodule.mem_top _)
    rw [w383405, LinearEquiv.symm_apply_apply, single_dotProduct, one_mul] at this
    exact this
  have h2 := Matrix.eq_zero_of_mulVec_eq_zero w557112 h1
  rw [LieSubmodule.mem_bot]
  simpa using h2

end w669162


section w224799
open Polynomial

theorem w000555 {m : ℕ} {R : Type} [CommRing R] (M : Matrix (Fin m) (Fin m) R) (a b : Fin m → R) :
    (M *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (Mᵀ *ᵥ b) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

theorem w121307 {m : ℕ} (P A : Matrix (Fin m) (Fin m) ℝ) (hA : Aᵀ * P = -(P * A)) (k : ℕ) :
    Aᵀ ^ k * P = P * (-A) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, ih, ← mul_assoc, hA, pow_succ', ← mul_assoc, mul_neg]

theorem w282604 {m : ℕ} (P A : Matrix (Fin m) (Fin m) ℝ) (hA : Aᵀ * P = -(P * A)) (q : ℝ[X]) :
    (aeval A q)ᵀ * P = P * aeval (-A) q := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Matrix.transpose_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.transpose_smul, Matrix.transpose_pow, smul_mul_assoc, w121307 P A hA, mul_smul_comm]

theorem w537010 {m : ℕ} (P A : Matrix (Fin m) (Fin m) ℝ) (hP : P.PosDef) (hA : Aᵀ * P = -(P * A))
    (q : ℝ[X]) (x : Fin m → ℝ) (hx : aeval A q *ᵥ (aeval A q *ᵥ x) = 0) : aeval A q *ᵥ x = 0 := by
  have hA' : (-A)ᵀ * P = -(P * -A) := by
    rw [Matrix.transpose_neg, neg_mul, hA, mul_neg]
  have h1 : (aeval A q)ᵀ * P = P * aeval (-A) q := w282604 P A hA q
  have h2 : (aeval (-A) q)ᵀ * P = P * aeval A q := by
    have := w282604 P (-A) hA' q
    rwa [neg_neg] at this
  have hc : aeval A q * aeval (-A) q = aeval (-A) q * aeval A q := by
    have e : aeval (-A) q = aeval A (q.comp (-X)) := by
      rw [aeval_comp, map_neg, aeval_X]
    rw [e, ← map_mul, ← map_mul, mul_comm]
  have key : ∀ w : Fin m → ℝ, w ⬝ᵥ (P *ᵥ w) = 0 → w = 0 := by
    intro w hw
    by_contra w713276
    have := hP.dotProduct_mulVec_pos w713276
    simp only [star_trivial] at this
    linarith
  generalize aeval A q = T at h1 h2 hc hx ⊢
  generalize aeval (-A) q = T' at h1 h2 hc
  generalize hu : T *ᵥ x = u at hx ⊢
  have w573381 : T' *ᵥ u = 0 := by
    apply key
    have e1 : (T' *ᵥ u) ⬝ᵥ (P *ᵥ (T' *ᵥ u)) = u ⬝ᵥ ((T'ᵀ * P * T') *ᵥ u) := by
      rw [w000555, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc]
    rw [e1, h2, mul_assoc, hc, ← mul_assoc, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero, dotProduct_zero]
  apply key
  calc u ⬝ᵥ (P *ᵥ u) = (T *ᵥ x) ⬝ᵥ (P *ᵥ u) := by rw [hu]
    _ = x ⬝ᵥ ((Tᵀ * P) *ᵥ u) := by rw [w000555,    Matrix.mulVec_mulVec]
    _ = 0 := by rw [h1, ← Matrix.mulVec_mulVec, w573381, Matrix.mulVec_zero, dotProduct_zero]

theorem w941160 {m : ℕ} (K : Type) [Field K] [CharZero K] (A : Matrix (Fin m) (Fin m) ℚ) (p : ℚ[X]) :
    (aeval A p).map (algebraMap ℚ K) = aeval (A.map (algebraMap ℚ K)) (p.map (algebraMap ℚ K)) := by
  rw [aeval_map_algebraMap]
  exact (aeval_algHom_apply ((Algebra.ofId ℚ K).mapMatrix) A p).symm

theorem w315322 {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (P : Matrix (Fin m) (Fin m) ℝ) (hP : P.PosDef)
    (hA : (A.map (algebraMap ℚ ℝ))ᵀ * P = -(P * A.map (algebraMap ℚ ℝ))) : Squarefree (minpoly ℚ A) := by
  have hint : IsIntegral ℚ A := Algebra.IsIntegral.isIntegral A
  intro q hq
  obtain ⟨r, hr⟩ := hq
  by_contra w396826
  have hμ : minpoly ℚ A ≠ 0 := minpoly.ne_zero hint
  have w190203 : q ≠ 0 := by rintro rfl; apply hμ; rw [hr]; ring
  have hr0 : r ≠ 0 := by rintro rfl; apply hμ; rw [hr]; ring
  have hT : aeval A (q * r) = 0 := by
    have w414016 : aeval A (q * r) * aeval A (q * r) = 0 := by
      rw [← map_mul, show q * r * (q * r) = (q * q * r) * r by ring, ← hr, map_mul, minpoly.aeval, zero_mul]
    have hR : ∀ x : Fin m → ℝ, (aeval A (q * r)).map (algebraMap ℚ ℝ) *ᵥ x = 0 := by
      intro x
      rw [w941160]
      apply w537010 P _ hP hA
      rw [← w941160, Matrix.mulVec_mulVec, ← Matrix.map_mul, w414016, Matrix.map_zero _ (map_zero _),
        Matrix.zero_mulVec]
    have h0 : (aeval A (q * r)).map (algebraMap ℚ ℝ) = 0 := by
      have : Matrix.toLin' ((aeval A (q * r)).map (algebraMap ℚ ℝ)) = 0 := LinearMap.ext fun x => by
        rw [Matrix.toLin'_apply]; exact hR x
      exact Matrix.toLin'.map_eq_zero_iff.mp this
    exact Matrix.map_injective (algebraMap ℚ ℝ).injective (h0.trans (Matrix.map_zero _ (map_zero _)).symm)
  have hd := minpoly.dvd ℚ A hT
  have hle := Polynomial.natDegree_le_of_dvd hd (mul_ne_zero w190203 hr0)
  rw [hr, Polynomial.natDegree_mul (mul_ne_zero w190203 w190203) hr0, Polynomial.natDegree_mul w190203 w190203,
    Polynomial.natDegree_mul w190203 hr0] at hle
  apply w396826
  have w094685 : q.natDegree = 0 := by omega
  rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree w190203, w094685]
  rfl

theorem w429550 {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (h : Squarefree (minpoly ℚ A)) (K : Type) [Field K]
    [CharZero K] : Module.End.IsSemisimple (Matrix.toLinAlgEquiv' (A.map (algebraMap ℚ K))) := by
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    ((PerfectField.separable_iff_squarefree.mpr h).map (f := algebraMap ℚ K)).squarefree
  rw [aeval_algHom_apply, ← w941160, minpoly.aeval, Matrix.map_zero _ (map_zero _), map_zero]

theorem w122442 {m : ℕ} (K : Type) [Field K] (M : Matrix (Fin m) (Fin m) K)
    (hM : Module.End.IsSemisimple (Matrix.toLinAlgEquiv' M)) (k : ℕ) (v : Fin m → K) (w573381 : (M ^ k) *ᵥ v = 0) :
    M *ᵥ v = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp at w573381; simp [w573381]
  have hmem : v ∈ Module.End.genEigenspace (Matrix.toLinAlgEquiv' M) 0 k := by
    rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker, zero_smul, sub_zero, ← map_pow,
      Matrix.toLinAlgEquiv'_apply]
    exact w573381
  rw [(Module.End.isFinitelySemisimple_iff_isSemisimple.mpr hM).genEigenspace_eq_eigenspace 0
    (by exact_mod_cast hk), Module.End.mem_eigenspace_iff, zero_smul, Matrix.toLinAlgEquiv'_apply] at hmem
  exact hmem

end w224799


section w137593
variable {n : ℕ} (L : w148367 n) (K : Type) [Field K] [CharZero K]

def w269209 {ι : Type} (x : ι → ℚ) : ι → K := fun i => algebraMap ℚ K (x i)

theorem w685056 {ι : Type} : w269209 K (0 : ι → ℚ) = 0 := by funext i; simp [w269209]

theorem w122889 (x : Fin n → ℚ) : ad L K (w269209 K x) = (ad L ℚ x).map (algebraMap ℚ K) := by
  ext a b
  simp [w367434, w269209, Matrix.sum_apply, Matrix.map_apply, map_sum, map_mul]

theorem w691955 (x y : Fin n → ℚ) :
    ad L K (w269209 K x) *ᵥ w269209 K y = w269209 K (ad L ℚ x *ᵥ y) := by
  rw [w122889]; funext i
  simp [w269209, Matrix.mulVec, dotProduct, map_sum, map_mul]

def w016879 (R : Type) [CommRing R] : (Fin n → R) →ₗ[R] Matrix (Fin n) (Fin n) R where
  toFun := ad L R
  map_add' := w958165 L R
  map_smul' := w005723 L R

theorem w030408 {ι : Type} (s : Finset ι) (f : ι → Fin n → K) :
    ad L K (∑ i ∈ s, f i) = ∑ i ∈ s, ad L K (f i) :=
  map_sum (w016879 L K) f s

theorem w569761 (x y : Fin n → K) : ad L K x *ᵥ y = -(ad L K y *ᵥ x) := by
  have h := w678953 L K (x + y)
  rw [w958165, Matrix.mulVec_add, Matrix.add_mulVec, Matrix.add_mulVec, w678953, w678953] at h
  linear_combination h

theorem w456479 {ι : Type} [Fintype ι] (x : ι → K) : ∃ (d : ℕ) (l : Fin d → K) (v : Fin d → ι → ℚ),
    LinearIndependent ℚ l ∧ x = ∑ k, l k • w269209 K (v k) := by
  let W := Submodule.span ℚ (Set.range x)
  haveI : FiniteDimensional ℚ W := FiniteDimensional.span_of_finite ℚ (Set.finite_range x)
  let b := Module.finBasis ℚ W
  have hx : ∀ i, x i ∈ W := fun i => Submodule.subset_span ⟨i, rfl⟩
  refine ⟨Module.finrank ℚ W, fun k => (b k : K), fun k i => b.repr ⟨x i, hx i⟩ k, ?_, ?_⟩
  · exact b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  · funext i
    simp only [Finset.sum_apply, Pi.smul_apply, w269209, smul_eq_mul]
    have h2 := congrArg Subtype.val (b.sum_repr ⟨x i, hx i⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    refine h2.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [Algebra.smul_def, mul_comm]

theorem w137835 {ι : Type} {d : ℕ} (l : Fin d → K) (hl : LinearIndependent ℚ l) (w : Fin d → ι → ℚ)
    (h : ∑ k, l k • w269209 K (w k) = 0) : ∀ k, w k = 0 := by
  intro k; funext i
  have hi := congrFun h i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, w269209] at hi
  have := (Fintype.linearIndependent_iff.mp hl) (fun k => w k i) (by
    rw [← hi]; refine Finset.sum_congr rfl fun k _ => ?_; rw [Algebra.smul_def, mul_comm])
  exact this k

theorem w069629 {m : ℕ} (b : Fin m → Fin n → ℚ) (hb : LinearIndependent ℚ b) :
    LinearIndependent K (fun j => w269209 K (b j)) := by
  rw [Fintype.linearIndependent_iff]
  intro μ hμ
  obtain ⟨d, l, v, hl, rfl⟩ := w456479 K μ
  have h1 : ∑ k, l k • w269209 K (∑ j, v k j • b j) = 0 := by
    rw [← hμ]
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w269209, map_sum, map_mul, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h2 := w137835 K l hl _ h1
  have h3 : ∀ k j, v k j = 0 := fun k => (Fintype.linearIndependent_iff.mp hb) (v k) (h2 k)
  intro j
  simp [w269209, h3]

variable (𝔱 : Submodule ℚ (Fin n → ℚ))

theorem w010353 (hc : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0)
    (x : Fin n → K) (hx : ∀ b ∈ 𝔱, ad L K x *ᵥ w269209 K b = 0) :
    x ∈ Submodule.span K (w269209 K '' (𝔱 : Set (Fin n → ℚ))) := by
  obtain ⟨d, l, v, hl, rfl⟩ := w456479 K x
  have w573381 : ∀ k, v k ∈ 𝔱 := by
    intro k
    rw [hc]
    intro b hb
    have h' : ∑ k, l k • w269209 K (ad L ℚ (v k) *ᵥ b) = 0 := by
      rw [← hx b hb, w030408, Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [w005723, Matrix.smul_mulVec, w691955]
    exact w137835 K l hl (fun k => ad L ℚ (v k) *ᵥ b) h' k
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨v k, w573381 k, rfl⟩)

def w497675 (x : Fin n → ℚ) : w694805 L K := w333388 L K (w269209 K x)

def w222949 : Submodule K (w694805 L K) := Submodule.span K (w497675 L K '' (𝔱 : Set (Fin n → ℚ)))

theorem w183393 (x y : Fin n → ℚ) : ⁅w497675 L K x, w497675 L K y⁆ = w497675 L K (ad L ℚ x *ᵥ y) :=
  w691955 L K x y

theorem w268691 : w497675 L K (0 : Fin n → ℚ) = 0 := by
  show w333388 L K (w269209 K 0) = 0
  rw [w685056, map_zero]


theorem w755190 (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) (x y : w694805 L K) (hx : x ∈ w222949 L K 𝔱) (hy : y ∈ w222949 L K 𝔱) :
    ⁅x, y⁆ = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      rw [w183393, hab a ha b hb, w268691]
    | zero => exact lie_zero _
    | add y z _ _ h1 h2 => rw [lie_add, h1, h2, add_zero]
    | smul c y _ h => rw [lie_smul, h, smul_zero]
  | zero => exact zero_lie _
  | add x z _ _ h1 h2 => rw [add_lie, h1, h2, add_zero]
  | smul c x _ h => rw [smul_lie, h, smul_zero]

def w481258 (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) : LieSubalgebra K (w694805 L K) :=
  { w222949 L K 𝔱 with
    lie_mem' := fun {x y} hx hy => by rw [w755190 L K 𝔱 hab x y hx hy]; exact (w222949 L K 𝔱).zero_mem }

theorem w707822 (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) : IsLieAbelian (w481258 L K 𝔱 hab) :=
  ⟨fun x y => by
    ext
    rw [LieSubalgebra.coe_bracket]
    exact w755190 L K 𝔱 hab x y x.2 y.2⟩

theorem w417140 (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) (b : Fin n → ℚ) (hb : w497675 L K b ∈ w481258 L K 𝔱 hab) (j : ℕ) (v : w694805 L K) :
    ((LieModule.toEnd K (w481258 L K 𝔱 hab) (w694805 L K) ⟨w497675 L K b, hb⟩) ^ j) v =
      w333388 L K (((ad L ℚ b).map (algebraMap ℚ K)) ^ j *ᵥ (w333388 L K).symm v) := by
  induction j generalizing v with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    show w333388 L K (ad L K (w269209 K b) *ᵥ (((ad L ℚ b).map (algebraMap ℚ K)) ^ j *ᵥ (w333388 L K).symm v)) = _
    rw [w122889, Matrix.mulVec_mulVec, ← pow_succ']

theorem w787208 (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) (hc : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0)
    (hss : ∀ b ∈ 𝔱, Module.End.IsSemisimple (Matrix.toLinAlgEquiv' ((ad L ℚ b).map (algebraMap ℚ K)))) :
    (w481258 L K 𝔱 hab).IsCartanSubalgebra := by
  have := w707822 L K 𝔱 hab
  apply LieAlgebra.is_cartan_of_zeroRootSubalgebra_eq
  refine le_antisymm ?_ (LieAlgebra.le_zeroRootSubalgebra K (w694805 L K) (w481258 L K 𝔱 hab))
  intro x hx
  rw [LieAlgebra.mem_zeroRootSubalgebra] at hx
  have w951016 : ∀ b ∈ 𝔱, ad L K ((w333388 L K).symm x) *ᵥ w269209 K b = 0 := by
    intro b hb
    have w657158 : w497675 L K b ∈ w481258 L K 𝔱 hab := Submodule.subset_span ⟨b, hb, rfl⟩
    obtain ⟨k, hk⟩ := hx ⟨w497675 L K b, w657158⟩
    rw [w417140 L K 𝔱 hab b w657158] at hk
    have hk' := (LinearEquiv.map_eq_zero_iff (w333388 L K)).mp hk
    have h1 := w122442 K _ (hss b hb) k _ hk'
    rw [← w122889] at h1
    rw [w569761, h1, neg_zero]
  have hx' := w010353 L K 𝔱 hc _ w951016
  have h2 := Submodule.apply_mem_span_image_of_mem_span (w333388 L K).toLinearMap hx'
  simp only [LinearEquiv.coe_coe, Set.image_image, LinearEquiv.apply_symm_apply] at h2
  exact h2

end w137593


section w743035
variable {n : ℕ} (L : w148367 n)

theorem w569235 (R : Type) [CommRing R] (i : Fin n) :
    ad L R (Pi.single i 1) = (L.c i).map (Int.cast : ℤ → R) := by
  rw [w367434]
  simp [Pi.single_apply]

theorem w444370 (R : Type) [CommRing R] (x : Fin n → R) :
    (ad L R x)ᵀ * w825663 L R = -(w825663 L R * ad L R x) := by
  have hC : ∀ i, ∑ k, (ad L R x) k i • (L.c k).map (Int.cast : ℤ → R) =
      ad L R x * (L.c i).map (Int.cast : ℤ → R) - (L.c i).map (Int.cast : ℤ → R) * ad L R x := by
    intro i
    rw [← w569235 L R i, ← w030127, w367434]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_single_one]
    rfl
  have hk : ∀ i j, w825663 L R i j =
      ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)).trace := by
    intro i j
    simp only [w825663, Matrix.of_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply, Int.cast_sum,
      Int.cast_mul]
  ext i j
  rw [Matrix.neg_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, hk]
  have e1 : ∑ k, (ad L R x) k i * ((L.c k).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)).trace =
      ((ad L R x * (L.c i).map (Int.cast : ℤ → R) - (L.c i).map (Int.cast : ℤ → R) * ad L R x) *
        (L.c j).map (Int.cast : ℤ → R)).trace := by
    rw [← hC i, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have e2 : ∑ k, ((L.c i).map (Int.cast : ℤ → R) * (L.c k).map (Int.cast : ℤ → R)).trace * (ad L R x) k j =
      ((L.c i).map (Int.cast : ℤ → R) * (ad L R x * (L.c j).map (Int.cast : ℤ → R) -
        (L.c j).map (Int.cast : ℤ → R) * ad L R x)).trace := by
    rw [← hC j, Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_comm]
  rw [e1, e2]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
  have hcyc : (ad L R x * ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R))).trace =
      ((L.c i).map (Int.cast : ℤ → R) * ((L.c j).map (Int.cast : ℤ → R) * ad L R x)).trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  linear_combination hcyc

theorem w019189 (J : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (hk : Aᵀ * w825663 L ℝ = -(w825663 L ℝ * A))
    (hcomm : A * ad L ℝ J = ad L ℝ J * A) :
    Aᵀ * (-(w825663 L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))) = -((-(w825663 L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))) * A) := by
  have hc : Commute A (ad L ℝ J) := hcomm
  have w009678 : Commute A (1 + (2 : ℝ) • ad L ℝ J ^ 2) :=
    (Commute.one_right A).add_right ((hc.pow_right 2).smul_right 2)
  rw [Matrix.mul_neg, ← Matrix.mul_assoc, hk, Matrix.neg_mul, Matrix.neg_mul, neg_neg, neg_neg, Matrix.mul_assoc,
    Matrix.mul_assoc, w009678.eq]

theorem w388788 (J : Fin n → ℝ) (w513829 : J ∈ w715738 L) (𝔱 : Submodule ℚ (Fin n → ℚ))
    (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0)
    (hJt : J ∈ Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' (𝔱 : Set (Fin n → ℚ))))
    (K : Type) [Field K] [CharZero K] (b : Fin n → ℚ) (hb : b ∈ 𝔱) :
    Module.End.IsSemisimple (Matrix.toLinAlgEquiv' ((ad L ℚ b).map (algebraMap ℚ K))) := by
  apply w429550 _ _ K
  apply w315322 _ _ w513829.2
  have hz : ad L ℝ (w269209 ℝ b) *ᵥ J = 0 := by
    clear w513829
    induction hJt using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      have e : (fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) a = w269209 ℝ a := by funext i; simp [w269209]
      rw [e, w691955, hab b hb a ha, w685056]
    | zero => exact Matrix.mulVec_zero _
    | add x y _ _ h1 h2 => rw [Matrix.mulVec_add, h1, h2, add_zero]
    | smul c x _ h => rw [Matrix.mulVec_smul, h, smul_zero]
  have hcomm : ad L ℝ (w269209 ℝ b) * ad L ℝ J = ad L ℝ J * ad L ℝ (w269209 ℝ b) := by
    have := w030127 L ℝ (w269209 ℝ b) J
    rw [hz] at this
    have h0 : ad L ℝ (0 : Fin n → ℝ) = 0 := by simp [w367434]
    rw [h0] at this
    exact (sub_eq_zero.mp this.symm)
  have := w019189 L J _ (w444370 L ℝ _) hcomm
  rwa [w122889] at this

end w743035


section w884623
open LieModule LieAlgebra Module

variable {K : Type} [Field K] [CharZero K] {w169090 : Type} [LieRing w169090] [LieAlgebra K w169090] [LieAlgebra.IsKilling K w169090]
  [FiniteDimensional K w169090] (H : LieSubalgebra K w169090) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H w169090]

theorem w305474 :
    finrank K w169090 = ∑ χ : Weight K H w169090, finrank K ((genWeightSpace w169090 χ : LieSubmodule K H w169090) : Submodule K w169090) := by
  classical
  have hint : DirectSum.IsInternal
      (fun χ : Weight K H w169090 => ((genWeightSpace w169090 χ : LieSubmodule K H w169090) : Submodule K w169090)) := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace' K H w169090), ?_⟩
    rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top', LieSubmodule.top_toSubmodule]
  let b := hint.collectedBasis
    (fun χ => Module.finBasis K ((genWeightSpace w169090 χ : LieSubmodule K H w169090) : Submodule K w169090))
  rw [Module.finrank_eq_card_basis b, Fintype.card_sigma]
  simp only [Fintype.card_fin]

theorem w884623 [Nontrivial H] :
    finrank K w169090 = finrank K H.toSubmodule + (Finset.univ.filter (fun χ : Weight K H w169090 => χ.IsNonZero)).card := by
  classical
  have h0 : genWeightSpace w169090 (0 : H → K) = H.toLieSubmodule := rootSpace_zero_eq K w169090 H
  haveI : Nontrivial (genWeightSpace w169090 (0 : H → K)) := by
    rw [h0]
    exact (inferInstance : Nontrivial H)
  rw [w305474 H, Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ (0 : Weight K H w169090))]
  congr 1
  · show finrank K ((genWeightSpace w169090 (0 : H → K) : LieSubmodule K H w169090) : Submodule K w169090) = _
    rw [h0]
    rfl
  · have hs : (Finset.univ \ {(0 : Weight K H w169090)}) = Finset.univ.filter (fun χ : Weight K H w169090 => χ.IsNonZero) := by
      ext χ
      simp [Weight.isNonZero_iff_ne_zero]
    rw [hs, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun χ hχ => ?_
    have := LieAlgebra.IsKilling.finrank_rootSpace_eq_one χ (Finset.mem_filter.mp hχ).2
    exact this

end w884623


section w232062
open LieModule LieAlgebra Module LieAlgebra.IsKilling

variable {K : Type} [Field K] [CharZero K] {w169090 : Type} [LieRing w169090] [LieAlgebra K w169090] [LieAlgebra.IsKilling K w169090]
  [FiniteDimensional K w169090] (H : LieSubalgebra K w169090) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H w169090]

def w213840 : Finset (Weight K H w169090) :=
  Finset.univ.filter (fun χ => χ.IsNonZero ∧
    Fintype.equivFin (Weight K H w169090) χ < Fintype.equivFin (Weight K H w169090) (-χ))

theorem w647244 (χ : Weight K H w169090) (h : χ.IsNonZero) : -χ ≠ χ := by
  intro e
  apply h
  have e2 := congrArg (fun w : Weight K H w169090 => (w : H → K)) e
  simp only [Weight.coe_neg] at e2
  show (χ : H → K) = 0
  funext x
  have hx := congrFun e2 x
  simp only [Pi.neg_apply] at hx
  have h2 : (2 : K) * χ x = 0 := by linear_combination -hx
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 two_ne_zero
  · exact h3

theorem w037523 (χ : Weight K H w169090) (h : χ ∈ w213840 H) : χ.IsNonZero := by
  simp only [w213840, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h.1

theorem w577071 (χ : Weight K H w169090) (h : χ.IsNonZero) : χ ∈ w213840 H ∨ -χ ∈ w213840 H := by
  have w713276 := w647244 H χ h
  rcases lt_or_gt_of_ne (fun e => w713276 ((Fintype.equivFin _).injective e).symm) with hl | hl
  · left
    simp only [w213840, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨h, hl⟩
  · right
    simp only [w213840, Finset.mem_filter, Finset.mem_univ, true_and, neg_neg]
    exact ⟨h.neg, hl⟩

theorem w229528 (χ : Weight K H w169090) (h1 : χ ∈ w213840 H) (h2 : -χ ∈ w213840 H) : False := by
  simp only [w213840, Finset.mem_filter, Finset.mem_univ, true_and, neg_neg] at h1 h2
  exact absurd (h1.2.trans h2.2) (lt_irrefl _)

theorem w179348 :
    (Finset.univ.filter (fun χ : Weight K H w169090 => χ.IsNonZero)).card = 2 * (w213840 H).card := by
  classical
  have hu : Finset.univ.filter (fun χ : Weight K H w169090 => χ.IsNonZero) =
      w213840 H ∪ (w213840 H).image (fun χ => -χ) := by
    ext χ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
    constructor
    · intro h
      rcases w577071 H χ h with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨-χ, h', neg_neg χ⟩
    · rintro (h' | ⟨ψ, hψ, rfl⟩)
      · exact w037523 H χ h'
      · exact (w037523 H ψ hψ).neg
  have hd : Disjoint (w213840 H) ((w213840 H).image (fun χ => -χ)) := by
    rw [Finset.disjoint_left]
    intro χ h1 h2
    obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp h2
    exact w229528 H ψ hψ h1
  rw [hu, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ neg_injective, two_mul]

theorem w465818 [Nontrivial H] (hn : finrank K w169090 = 3 * finrank K H.toSubmodule) :
    (w213840 H).card = finrank K H.toSubmodule := by
  have := w884623 H
  rw [w179348] at this
  omega

theorem w873210 :
    ⊤ ≤ Submodule.span K (Set.range (fun σ : w213840 H => Weight.toLinear K H w169090 (σ : Weight K H w169090))) := by
  rw [← LieAlgebra.IsKilling.span_weight_isNonZero_eq_top (K := K) (L := w169090) (H := H)]
  apply Submodule.span_le.mpr
  rintro _ ⟨χ, hχ, rfl⟩
  rcases w577071 H χ hχ with h | h
  · exact Submodule.subset_span ⟨⟨χ, h⟩, rfl⟩
  · have e : Weight.toLinear K H w169090 χ = -(Weight.toLinear K H w169090 (-χ)) := by
      ext x; simp
    rw [e]
    exact Submodule.neg_mem _ (Submodule.subset_span ⟨⟨-χ, h⟩, rfl⟩)

theorem w758727 [Nontrivial H] (hn : finrank K w169090 = 3 * finrank K H.toSubmodule) :
    LinearIndependent K (fun σ : w213840 H => Weight.toLinear K H w169090 (σ : Weight K H w169090)) := by
  apply linearIndependent_of_top_le_span_of_card_eq_finrank (w873210 H)
  rw [Fintype.card_coe, w465818 H hn, Subspace.dual_finrank_eq]
  rfl

theorem w501727 [Nontrivial H] (hn : finrank K w169090 = 3 * finrank K H.toSubmodule) (σ τ : Weight K H w169090)
    (hσ : σ ∈ w213840 H) (hτ : τ ∈ w213840 H) (w713276 : σ ≠ τ) (ε : K) (hε : ε = 1 ∨ ε = -1)
    (γ : Weight K H w169090) : (γ : H → K) ≠ ε • (σ : H → K) + τ := by
  classical
  intro hγ
  have hcard : Fintype.card (w213840 H) = finrank K (Module.Dual K H) := by
    rw [Fintype.card_coe, w465818 H hn, Subspace.dual_finrank_eq]
    rfl
  have : Nonempty (w213840 H) := ⟨⟨σ, hσ⟩⟩
  let b := basisOfLinearIndependentOfCardEqFinrank (w758727 H hn) hcard
  have hb : ∀ κ, b κ = Weight.toLinear K H w169090 (κ : Weight K H w169090) := fun κ => by
    simp [b]
  have hστ : (⟨σ, hσ⟩ : w213840 H) ≠ ⟨τ, hτ⟩ := fun e => w713276 (congrArg Subtype.val e)
  have key : ∀ (ρ : w213840 H) (δ : K), (γ : H → K) = δ • ((ρ : Weight K H w169090) : H → K) → False := by
    intro ρ δ hρ
    have hrel : δ • b ρ = ε • b ⟨σ, hσ⟩ + b ⟨τ, hτ⟩ := by
      rw [hb, hb, hb]
      ext x
      have := congrFun (hρ.symm.trans hγ) x
      simpa using this
    have h1 := congrArg (fun y => b.repr y ⟨τ, hτ⟩) hrel
    have h2 := congrArg (fun y => b.repr y ⟨σ, hσ⟩) hrel
    simp only [map_add, map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.add_apply, Finsupp.single_apply,
      smul_eq_mul] at h1 h2
    by_cases w928899 : ρ = ⟨τ, hτ⟩
    · subst w928899
      simp only [hστ, Ne.symm hστ, if_true, if_false, mul_zero, mul_one, add_zero] at h2
      rcases hε with rfl | rfl
      · exact one_ne_zero h2.symm
      · exact neg_ne_zero.mpr one_ne_zero h2.symm
    · simp only [w928899, hστ, if_true, if_false, mul_zero, zero_add] at h1
      exact one_ne_zero h1.symm
  by_cases hz : γ.IsNonZero
  · rcases w577071 H γ hz with h | h
    · exact key ⟨γ, h⟩ 1 (by simp)
    · exact key ⟨-γ, h⟩ (-1) (by ext x; simp)
  · have h0 : ε • (σ : H → K) + τ = 0 := by rw [← hγ]; exact not_not.mp hz
    rcases hε with rfl | rfl
    · apply w229528 H σ hσ
      have e : τ = -σ := Weight.ext fun x => by
        have := congrFun h0 x
        simp only [Pi.add_apply, Pi.smul_apply, one_smul, Pi.zero_apply] at this
        simp only [Weight.coe_neg, Pi.neg_apply]
        linear_combination this
      rw [← e]
      exact hτ
    · apply w713276
      exact Weight.ext fun x => by
        have := congrFun h0 x
        simp only [Pi.add_apply, Pi.smul_apply, neg_smul, one_smul, Pi.neg_apply, Pi.zero_apply] at this
        linear_combination -this

theorem w093571 [Nontrivial H] (hn : finrank K w169090 = 3 * finrank K H.toSubmodule) (σ τ : Weight K H w169090)
    (hσ : σ ∈ w213840 H) (hτ : τ ∈ w213840 H) (w713276 : σ ≠ τ) : τ (coroot σ) = 0 := by
  classical
  have w732630 : (σ : H → K) ≠ 0 := w037523 H σ hσ
  have w084550 : (-(σ : H → K)) ≠ 0 := neg_ne_zero.mpr w732630
  have htop : chainTopCoeff (σ : H → K) τ = 0 := by
    have h1 := chainTopCoeff_add_one (σ : H → K) τ w732630
    have h2 : genWeightSpace w169090 ((1 : ℕ) • (σ : H → K) + (τ : H → K)) = ⊥ := by
      by_contra hne'
      exact w501727 H hn σ τ hσ hτ w713276 1 (Or.inl rfl) ⟨_, hne'⟩ (by ext x; simp)
    have h3 : Nat.find (eventually_genWeightSpace_smul_add_eq_bot w169090 (σ : H → K) τ w732630).exists ≤ 1 :=
      Nat.find_le h2
    omega
  have hbot : chainBotCoeff (σ : H → K) τ = 0 := by
    have h1 := chainTopCoeff_add_one (-(σ : H → K)) τ w084550
    have h2 : genWeightSpace w169090 ((1 : ℕ) • (-(σ : H → K)) + (τ : H → K)) = ⊥ := by
      by_contra hne'
      exact w501727 H hn σ τ hσ hτ w713276 (-1) (Or.inr rfl) ⟨_, hne'⟩ (by ext x; simp)
    have h3 : Nat.find (eventually_genWeightSpace_smul_add_eq_bot w169090 (-(σ : H → K)) τ w084550).exists ≤ 1 :=
      Nat.find_le h2
    show chainTopCoeff (-(σ : H → K)) τ = 0
    omega
  have hlen := chainTopCoeff_add_chainBotCoeff σ τ
  rw [htop, hbot] at hlen
  rw [apply_coroot_eq_cast', ← hlen, htop]
  simp

end w232062


section w136268
open LieModule LieAlgebra Module LieAlgebra.IsKilling

theorem w677515 {K w169090 : Type} [Field K] [CharZero K] [LieRing w169090] [LieAlgebra K w169090] {r : ℕ}
    (e : Fin r × Fin 3 → w169090)
    (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = (if σ = i.1 then 1 - ((i.2 : ℕ) : K) else 0) • e i)
    (h0 : ∀ σ, e (σ, 0) ≠ 0) (h2 : ∀ σ, e (σ, 2) ≠ 0) : LinearIndependent K e := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : ∀ (τ : Fin r) (v : Fin r × Fin 3 → K), ⁅e (τ, 1), ∑ i, v i • e i⁆ =
      ∑ i, (v i * (if τ = i.1 then 1 - ((i.2 : ℕ) : K) else 0)) • e i := by
    intro τ v
    rw [lie_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lie_smul, ht, smul_smul]
  have hA : ∀ (τ : Fin r) (v : Fin r × Fin 3 → K), ⁅e (τ, 1), ∑ i, v i • e i⁆ =
      v (τ, 0) • e (τ, 0) - v (τ, 2) • e (τ, 2) := by
    intro τ v
    rw [hsum, Fintype.sum_prod_type, Finset.sum_eq_single τ]
    · simp only [Fin.sum_univ_three, if_true]
      simp
      module
    · intro σ _ hσ
      simp [Ne.symm hσ]
    · simp
  have e1 : ∀ τ, c (τ, 0) • e (τ, 0) - c (τ, 2) • e (τ, 2) = 0 := fun τ => by rw [← hA, hc, lie_zero]
  have e2 : ∀ τ, c (τ, 0) • e (τ, 0) + c (τ, 2) • e (τ, 2) = 0 := by
    intro τ
    have h := hA τ (fun i => c i * (if τ = i.1 then 1 - ((i.2 : ℕ) : K) else 0))
    rw [← hsum, hc, lie_zero, lie_zero] at h
    simp at h
    calc c (τ, 0) • e (τ, 0) + c (τ, 2) • e (τ, 2) =
        c (τ, 0) • e (τ, 0) - (c (τ, 2) * (1 - 2)) • e (τ, 2) := by module
      _ = 0 := h.symm
  have hc0 : ∀ τ, c (τ, 0) = 0 := by
    intro τ
    have h3 : (2 : K) • (c (τ, 0) • e (τ, 0)) = 0 := by
      rw [two_smul]
      calc c (τ, 0) • e (τ, 0) + c (τ, 0) • e (τ, 0) =
          (c (τ, 0) • e (τ, 0) - c (τ, 2) • e (τ, 2)) + (c (τ, 0) • e (τ, 0) + c (τ, 2) • e (τ, 2)) := by abel
        _ = 0 := by rw [e1, e2, add_zero]
    rcases smul_eq_zero.mp h3 with h | h
    · exact absurd h two_ne_zero
    · exact (smul_eq_zero.mp h).resolve_right (h0 τ)
  have w009678 : ∀ τ, c (τ, 2) = 0 := by
    intro τ
    have h := e1 τ
    rw [hc0 τ, zero_smul, zero_sub, neg_eq_zero] at h
    exact (smul_eq_zero.mp h).resolve_right (h2 τ)
  have hc1 : ∀ τ, c (τ, 1) = 0 := by
    intro τ
    have h := congrArg (fun y => ⁅y, e (τ, 0)⁆) hc
    simp only [sum_lie, zero_lie, smul_lie] at h
    rw [Fintype.sum_prod_type, Finset.sum_eq_single τ] at h
    · simp only [Fin.sum_univ_three, hc0, w009678, zero_smul, zero_add, add_zero] at h
      rw [ht] at h
      simp at h
      exact h.resolve_right (h0 τ)
    · intro σ _ hσ
      simp only [Fin.sum_univ_three, hc0, w009678, zero_smul, zero_add, add_zero]
      rw [ht]
      simp [hσ]
    · simp
  intro i
  obtain ⟨τ, k⟩ := i
  fin_cases k
  · exact hc0 τ
  · exact hc1 τ
  · exact w009678 τ

variable {K : Type} [Field K] [CharZero K] {w169090 : Type} [LieRing w169090] [LieAlgebra K w169090] [LieAlgebra.IsKilling K w169090]
  [FiniteDimensional K w169090] (H : LieSubalgebra K w169090) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H w169090]

theorem w279410 [Nontrivial H] (hn : finrank K w169090 = 3 * finrank K H.toSubmodule)
    (hab : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0) :
    ∃ (e : Module.Basis (Fin (finrank K H.toSubmodule) × Fin 3) K w169090) (α : Fin (finrank K H.toSubmodule) → H → K),
      (∀ σ, e (σ, 1) ∈ H) ∧
      (∀ σ i, ⁅e (σ, 1), e i⁆ = (if σ = i.1 then 1 - ((i.2 : ℕ) : K) else 0) • e i) ∧
      (∀ σ (h : H), ⁅(h : w169090), e (σ, 0)⁆ = α σ h • e (σ, 0) ∧ ⁅(h : w169090), e (σ, 2)⁆ = -(α σ h) • e (σ, 2)) ∧
      (∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1)) := by
  classical
  have hcard := w465818 H hn
  let eqv : Fin (finrank K H.toSubmodule) ≃ w213840 H :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  let α : Fin (finrank K H.toSubmodule) → Weight K H w169090 := fun σ => (eqv σ : Weight K H w169090)
  have w041679 : ∀ σ, α σ ∈ w213840 H := fun σ => (eqv σ).2
  have w731204 : Function.Injective α := fun a b h => eqv.injective (Subtype.ext h)
  choose hT x0 w838305 w721173 w195673 w986196 using fun σ => exists_isSl2Triple_of_weight_isNonZero (w037523 H _ (w041679 σ))
  have hx0 : ∀ σ, x0 σ ∈ rootSpace H (α σ) ∧ x0 σ ≠ 0 := fun σ => ⟨w195673 σ, (w721173 σ).e_ne_zero⟩
  have hx2 : ∀ σ, w838305 σ ∈ rootSpace H (-(α σ)) ∧ w838305 σ ≠ 0 := fun σ => ⟨w986196 σ, (w721173 σ).f_ne_zero⟩
  let hh : Fin (finrank K H.toSubmodule) → w169090 := fun σ => (2⁻¹ : K) • ((coroot (α σ) : H) : w169090)
  have w386711 : ∀ σ, hh σ ∈ H := fun σ => H.smul_mem _ (coroot (α σ)).2
  have w286148 : ∀ σ τ, (α τ) (coroot (α σ)) = if σ = τ then 2 else 0 := by
    intro σ τ
    split_ifs with h
    · subst h
      exact root_apply_coroot (w037523 H _ (w041679 σ))
    · exact w093571 H hn _ _ (w041679 σ) (w041679 τ) (fun e => h (w731204 e))
  have hact : ∀ σ (x : w169090) (χ : H → K), x ∈ rootSpace H χ → ⁅hh σ, x⁆ = ((2⁻¹ : K) * χ (coroot (α σ))) • x := by
    intro σ x χ hx
    have := lie_eq_smul_of_mem_rootSpace hx (coroot (α σ))
    rw [LieSubalgebra.coe_bracket_of_module] at this
    show ⁅(2⁻¹ : K) • ((coroot (α σ) : H) : w169090), x⁆ = _
    rw [smul_lie, this, smul_smul]
  let e : Fin (finrank K H.toSubmodule) × Fin 3 → w169090 := fun i => ![x0 i.1, hh i.1, w838305 i.1] i.2
  have ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = (if σ = i.1 then 1 - ((i.2 : ℕ) : K) else 0) • e i := by
    intro σ i
    obtain ⟨τ, k⟩ := i
    fin_cases k
    · show ⁅hh σ, x0 τ⁆ = _
      rw [hact σ _ _ (hx0 τ).1, w286148]
      by_cases h : σ = τ <;> simp [h, e]
    · show ⁅hh σ, hh τ⁆ = _
      rw [hab _ (w386711 σ) _ (w386711 τ)]
      simp
    · show ⁅hh σ, w838305 τ⁆ = _
      rw [hact σ _ _ (hx2 τ).1, Pi.neg_apply, w286148]
      by_cases h : σ = τ
      · simp [h, e]
        norm_num
      · simp [h, e]
  have hli : LinearIndependent K e := w677515 e ht (fun σ => (hx0 σ).2) (fun σ => (hx2 σ).2)
  have hc : Fintype.card (Fin (finrank K H.toSubmodule) × Fin 3) = finrank K w169090 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hn, mul_comm]
  have : Nonempty (Fin (finrank K H.toSubmodule) × Fin 3) := ⟨(⟨0, Module.finrank_pos⟩, 0)⟩
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli hc, fun σ => α σ, ?_, ?_, ?_, ?_⟩
  · intro σ
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    exact w386711 σ
  · intro σ i
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    exact ht σ i
  · intro σ h
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    refine ⟨?_, ?_⟩
    · have := lie_eq_smul_of_mem_rootSpace (hx0 σ).1 h
      rw [LieSubalgebra.coe_bracket_of_module] at this
      exact this
    · have := lie_eq_smul_of_mem_rootSpace (hx2 σ).1 h
      rw [LieSubalgebra.coe_bracket_of_module, Pi.neg_apply] at this
      exact this
  · intro σ
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    show ⁅x0 σ, w838305 σ⁆ = (2 : K) • hh σ
    rw [(w721173 σ).lie_e_f, (w721173 σ).h_eq_coroot (w037523 H _ (w041679 σ)) (w195673 σ) (w986196 σ)]
    simp only [hh, smul_smul]
    norm_num

end w136268


section w610898
open LieModule LieAlgebra Module

theorem w611055 : IsAlgClosed (algebraicClosure ℚ ℂ) := IsAlgClosure.isAlgClosed ℚ

variable {n : ℕ} (L : w148367 n) (K : Type) [Field K] [CharZero K]

theorem w504301 {ι : Type} (s : Finset ι) (c : ι → ℚ) (v : ι → Fin n → ℚ) :
    w269209 K (∑ j ∈ s, c j • v j) = ∑ j ∈ s, algebraMap ℚ K (c j) • w269209 K (v j) := by
  funext i
  simp [w269209, map_sum, map_mul, Finset.sum_apply]

theorem w337906 (𝔱 : Submodule ℚ (Fin n → ℚ)) (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) :
    finrank K (w481258 L K 𝔱 hab).toSubmodule = finrank ℚ 𝔱 := by
  let b := Module.finBasis ℚ 𝔱
  have hli : LinearIndependent K (fun j => w497675 L K (b j : Fin n → ℚ)) := by
    have h1 := w069629 K (fun j => (b j : Fin n → ℚ))
      (b.linearIndependent.map' 𝔱.subtype (Submodule.ker_subtype _))
    exact h1.map' (w333388 L K).toLinearMap (LinearEquiv.ker _)
  have w477261 : Submodule.span K (Set.range fun j => w497675 L K (b j : Fin n → ℚ)) = w222949 L K 𝔱 := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨b j, (b j).2, rfl⟩
    · rw [w222949, Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      have hs := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at hs
      have e : w497675 L K x = ∑ j, algebraMap ℚ K (b.repr ⟨x, hx⟩ j) • w497675 L K (b j : Fin n → ℚ) := by
        show w333388 L K (w269209 K x) = _
        conv_lhs => rw [← hs]
        rw [w504301, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul]
        rfl
      rw [e]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  show finrank K (w222949 L K 𝔱) = _
  rw [← w477261, finrank_span_eq_card hli, Fintype.card_fin]

theorem w755106 (D : w063846) (𝔱 : w508236 D.n) (h : One D 𝔱) (hpos : 0 < finrank ℚ 𝔱) :
    ∃ (r : ℕ) (e : Module.Basis (Fin r × Fin 3) (algebraicClosure ℚ ℂ) (w694805 D.L (algebraicClosure ℚ ℂ)))
      (α : Fin r → w694805 D.L (algebraicClosure ℚ ℂ) → algebraicClosure ℚ ℂ), r = finrank ℚ 𝔱 ∧
      (∀ σ, e (σ, 1) ∈ w222949 D.L (algebraicClosure ℚ ℂ) 𝔱) ∧
      (∀ σ i, ⁅e (σ, 1), e i⁆ = (if σ = i.1 then 1 - ((i.2 : ℕ) : algebraicClosure ℚ ℂ) else 0) • e i) ∧
      (∀ σ (x : w694805 D.L (algebraicClosure ℚ ℂ)), x ∈ w222949 D.L (algebraicClosure ℚ ℂ) 𝔱 →
        ⁅x, e (σ, 0)⁆ = α σ x • e (σ, 0) ∧ ⁅x, e (σ, 2)⁆ = -(α σ x) • e (σ, 2)) ∧
      (∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : algebraicClosure ℚ ℂ) • e (σ, 1)) := by
  classical
  have hc : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := h.1.2.1
  have hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := fun a ha => (hc a).mp ha
  have hJt : D.y₀ ∈ Submodule.span ℝ ((fun (x : Fin D.n → ℚ) (i : Fin D.n) => (x i : ℝ)) '' (𝔱 : Set (Fin D.n → ℚ))) :=
    h.1.1.2.2
  have := w611055
  have := w966663 D.L (algebraicClosure ℚ ℂ) D.mem
  have := w787208 D.L (algebraicClosure ℚ ℂ) 𝔱 hab hc
    (fun b hb => w388788 D.L D.y₀ D.mem 𝔱 hab hJt (algebraicClosure ℚ ℂ) b hb)
  have hfH := w337906 D.L (algebraicClosure ℚ ℂ) 𝔱 hab
  have hnt : Nontrivial (w481258 D.L (algebraicClosure ℚ ℂ) 𝔱 hab) :=
    Module.nontrivial_of_finrank_pos (R := algebraicClosure ℚ ℂ) (by
      show 0 < finrank (algebraicClosure ℚ ℂ) (w481258 D.L (algebraicClosure ℚ ℂ) 𝔱 hab).toSubmodule
      rw [hfH]; exact hpos)
  have hn3 : D.n = 3 * finrank ℚ 𝔱 := by
    have h3 := h.2.2.2.1
    rw [finrank_top, Module.finrank_fin_fun, top_inf_eq] at h3
    exact h3
  have hn : finrank (algebraicClosure ℚ ℂ) (w694805 D.L (algebraicClosure ℚ ℂ)) =
      3 * finrank (algebraicClosure ℚ ℂ) (w481258 D.L (algebraicClosure ℚ ℂ) 𝔱 hab).toSubmodule := by
    rw [hfH, ← hn3]
    exact Module.finrank_fin_fun (algebraicClosure ℚ ℂ)
  obtain ⟨e, α, h1, h2, h3, h4⟩ := w279410 (w481258 D.L (algebraicClosure ℚ ℂ) 𝔱 hab) hn
    (fun x hx y hy => w755190 D.L (algebraicClosure ℚ ℂ) 𝔱 hab x y hx hy)
  refine ⟨_, e, fun σ x => if hx : x ∈ w481258 D.L (algebraicClosure ℚ ℂ) 𝔱 hab then α σ ⟨x, hx⟩ else 0,
    hfH, h1, h2, ?_, h4⟩
  intro σ x hx
  have hxH : x ∈ w481258 D.L (algebraicClosure ℚ ℂ) 𝔱 hab := hx
  simp only [dif_pos hxH]
  exact h3 σ ⟨x, hxH⟩

end w610898

section w001638
open Module
variable {K : Type} [Field K] [CharZero K] {w169090 : Type} [LieRing w169090] [LieAlgebra K w169090] {r : ℕ}

abbrev w790252 (K : Type) [Field K] {r : ℕ} (σ : Fin r) (i : Fin r × Fin 3) : K :=
  if σ = i.1 then 1 - ((i.2 : ℕ) : K) else 0

theorem w104706 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide

theorem w968972 : ((2 : Fin 3) : ℕ) = 2 := rfl

theorem w059888 {σ : Fin r} {i : Fin r × Fin 3} (h : w790252 K σ i ≠ 0) : σ = i.1 := by
  unfold w790252 at h
  split_ifs at h with h'
  · exact h'
  · exact absurd rfl h

theorem w595843 (a : Fin 3) (ha : a ≠ 1) : (1 : K) - ((a : ℕ) : K) ≠ 0 := by
  rcases w104706 a with rfl | rfl | rfl
  · simp
  · exact absurd rfl ha
  · rw [w968972]; norm_num

theorem w304392 (s : Fin r) (i : Fin r × Fin 3) (h : w790252 K s i = 1) : i = (s, 0) := by
  obtain ⟨t, k⟩ := i
  unfold w790252 at h
  split_ifs at h with hst
  · subst hst
    rcases w104706 k with rfl | rfl | rfl
    · rfl
    · simp at h
    · rw [w968972] at h; norm_num at h
  · norm_num at h

theorem w897892 (s : Fin r) (i : Fin r × Fin 3) (h : w790252 K s i = -1) : i = (s, 2) := by
  obtain ⟨t, k⟩ := i
  unfold w790252 at h
  split_ifs at h with hst
  · subst hst
    rcases w104706 k with rfl | rfl | rfl
    · simp at h; norm_num at h
    · simp at h
    · rfl
  · norm_num at h

theorem w025937 (e : Basis (Fin r × Fin 3) K w169090) (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = w790252 K σ i • e i)
    (v : w169090) (l : Fin r → K) (w573381 : ∀ σ, ⁅e (σ, 1), v⁆ = l σ • v) (i : Fin r × Fin 3) (hi : e.repr v i ≠ 0)
    (σ : Fin r) : w790252 K σ i = l σ := by
  have h1 : ⁅e (σ, 1), v⁆ = ∑ j, (e.repr v j * w790252 K σ j) • e j := by
    conv_lhs => rw [← e.sum_repr v]
    rw [lie_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lie_smul, ht, smul_smul]
  have h2 := congrArg (fun w => e.repr w i) (w573381 σ)
  simp only [h1, Basis.repr_sum_self, map_smul, Finsupp.smul_apply, smul_eq_mul] at h2
  have h3 : (w790252 K σ i - l σ) * e.repr v i = 0 := by linear_combination h2
  rcases mul_eq_zero.mp h3 with h | h
  · linear_combination h
  · exact absurd h hi

theorem w343599 (e : Basis (Fin r × Fin 3) K w169090) (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = w790252 K σ i • e i)
    (w574193 : ∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1))
    (w : w169090 →ₗ[K] w169090) (hw : ∀ x y : w169090, w ⁅x, y⁆ = ⁅x, w y⁆) (s : Fin r) :
    ∀ k, w (e (s, k)) = e.repr (w (e (s, 0))) (s, 0) • e (s, k) := by
  have w313712 : ∀ (k : Fin 3) (c : K), w790252 K s (s, k) = c → (∀ i, w790252 K s i = c → i = (s, k)) →
      w (e (s, k)) = e.repr (w (e (s, k))) (s, k) • e (s, k) := by
    intro k c hc huniq
    have w573381 : ∀ σ, ⁅e (σ, 1), w (e (s, k))⁆ = w790252 K σ (s, k) • w (e (s, k)) := by
      intro σ; rw [← hw, ht, map_smul]
    have hz : ∀ i, i ≠ (s, k) → e.repr (w (e (s, k))) i = 0 := by
      intro i hi
      by_contra w713276
      exact hi (huniq i ((w025937 e ht _ _ w573381 i w713276 s).trans hc))
    conv_lhs => rw [← e.sum_repr (w (e (s, k)))]
    rw [Finset.sum_eq_single (s, k) (fun i _ hi => by rw [hz i hi, zero_smul])
      (fun h => absurd (Finset.mem_univ _) h)]
  have h0 := w313712 0 1 (by simp [w790252]) (fun i hi => w304392 s i hi)
  have h2 := w313712 2 (-1) (by simp only [w790252]; rw [w968972]; norm_num)
    (fun i hi => w897892 s i hi)
  set a := e.repr (w (e (s, 0))) (s, 0)
  set b := e.repr (w (e (s, 2))) (s, 2)
  have w713276 : e (s, 1) ≠ 0 := e.ne_zero _
  have hb : w (e (s, 1)) = b • e (s, 1) := by
    have h5 := hw (e (s, 0)) (e (s, 2))
    rw [w574193, h2, lie_smul, w574193, map_smul, smul_comm b (2 : K)] at h5
    exact smul_right_injective w169090 (two_ne_zero) h5
  have hab : a = b := by
    have h1 := hw (e (s, 2)) (e (s, 0))
    have hl : ⁅e (s, 2), e (s, 0)⁆ = -((2 : K) • e (s, 1)) := by rw [← lie_skew, w574193]
    rw [hl, h0, lie_smul, hl, map_neg, map_smul, hb, smul_neg, smul_smul, smul_smul, neg_inj] at h1
    have w911673 := smul_left_injective K w713276 h1
    linear_combination (-(1 : K) / 2) * w911673
  intro k
  rcases w104706 k with rfl | rfl | rfl
  · exact h0
  · rw [hb, hab]
  · rw [h2, hab]

theorem w859273 (e : Basis (Fin r × Fin 3) K w169090) (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = w790252 K σ i • e i)
    (w574193 : ∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1)) (s : Fin r) (a b : Fin 3) :
    ∃ (c : K) (m : Fin 3), ⁅e (s, a), e (s, b)⁆ = c • e (s, m) := by
  rcases w104706 a with rfl | rfl | rfl <;> rcases w104706 b with rfl | rfl | rfl
  · exact ⟨0, 0, by simp⟩
  · exact ⟨-1, 0, by rw [← lie_skew, ht]; simp [w790252]⟩
  · exact ⟨2, 1, w574193 s⟩
  · exact ⟨1, 0, by rw [ht]; simp [w790252]⟩
  · exact ⟨0, 1, by simp⟩
  · exact ⟨-1, 2, by rw [ht]; simp only [w790252]; rw [w968972]; norm_num⟩
  · exact ⟨-2, 1, by rw [← lie_skew, w574193, neg_smul]⟩
  · exact ⟨1, 2, by rw [← lie_skew, ht]; simp only [w790252]; rw [w968972]; norm_num⟩
  · exact ⟨0, 2, by simp⟩

theorem w819401 (e : Basis (Fin r × Fin 3) K w169090) (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = w790252 K σ i • e i)
    (s t : Fin r) (hst : s ≠ t) (a b : Fin 3) : ⁅e (s, a), e (t, b)⁆ = 0 := by
  by_cases ha : a = 1
  · subst ha; rw [ht]; simp [w790252, hst]
  by_cases hb : b = 1
  · subst hb; rw [← lie_skew, ht]; simp [w790252, Ne.symm hst]
  have w573381 : ∀ σ, ⁅e (σ, 1), ⁅e (s, a), e (t, b)⁆⁆ =
      (w790252 K σ (s, a) + w790252 K σ (t, b)) • ⁅e (s, a), e (t, b)⁆ := by
    intro σ
    rw [leibniz_lie, ht, ht, smul_lie, lie_smul, add_smul]
  apply e.repr.injective
  ext i
  simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  by_contra hi
  have j := w025937 e ht _ _ w573381 i hi
  have h1 : w790252 K s i ≠ 0 := by
    rw [j s]; simp only [w790252, if_neg hst, add_zero]; exact w595843 a ha
  have h2 : w790252 K t i ≠ 0 := by
    rw [j t]; simp only [w790252, if_neg (Ne.symm hst), zero_add]; exact w595843 b hb
  exact hst ((w059888 h1).trans (w059888 h2).symm)

def w165313 (e : Basis (Fin r × Fin 3) K w169090) (s : Fin r) : w169090 →ₗ[K] w169090 :=
  e.constr K (fun i => if i.1 = s then e i else 0)

theorem w410037 (e : Basis (Fin r × Fin 3) K w169090) (s : Fin r) (i : Fin r × Fin 3) :
    w165313 e s (e i) = if i.1 = s then e i else 0 := by
  rw [w165313, Basis.constr_basis]

theorem w508990 (e : Basis (Fin r × Fin 3) K w169090) (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = w790252 K σ i • e i)
    (w574193 : ∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1)) (s : Fin r) (x y : w169090) :
    w165313 e s ⁅x, y⁆ = ⁅x, w165313 e s y⁆ := by
  have hb : ∀ i j, w165313 e s ⁅e i, e j⁆ = ⁅e i, w165313 e s (e j)⁆ := by
    rintro ⟨t, a⟩ ⟨t', b⟩
    rw [w410037]
    by_cases w654578 : t = t'
    · subst w654578
      obtain ⟨c, m, w672386⟩ := w859273 e ht w574193 t a b
      rw [w672386, map_smul, w410037]
      by_cases w082701 : t = s
      · subst w082701; simp [w672386]
      · simp [w082701]
    · rw [w819401 e ht t t' w654578 a b, map_zero]
      split_ifs <;> simp [w819401 e ht t t' w654578 a b]
  rw [← e.sum_repr x, ← e.sum_repr y]
  simp only [sum_lie, lie_sum, smul_lie, lie_smul, map_sum, map_smul, hb]

end w001638

section w909191
open Module
variable {n : ℕ} (L : w148367 n) (K : Type) [Field K] [CharZero K]

theorem w463033 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : Fin n → R) :
    (ad L R x).map f = ad L S (fun i => f (x i)) := by
  ext a b
  simp [w367434, Matrix.sum_apply, Matrix.map_apply, map_sum, map_mul]

def w469729 : Submodule ℚ (Matrix (Fin n) (Fin n) ℚ) where
  carrier := {W | ∀ i, W * (L.c i).map (Int.cast : ℤ → ℚ) = (L.c i).map (Int.cast : ℤ → ℚ) * W}
  add_mem' {a b} ha hb i := by
    simp only [Set.mem_setOf_eq] at ha hb
    rw [add_mul, mul_add, ha i, hb i]
  zero_mem' i := by simp
  smul_mem' c W hW i := by
    simp only [Set.mem_setOf_eq] at hW
    rw [smul_mul_assoc, mul_smul_comm, hW i]

theorem w738446 (W : Matrix (Fin n) (Fin n) ℚ) :
    W ∈ w469729 L ↔ ∀ i, W * (L.c i).map (Int.cast : ℤ → ℚ) = (L.c i).map (Int.cast : ℤ → ℚ) * W := Iff.rfl

theorem w892149 {R : Type} [CommRing R] (P : Matrix (Fin n) (Fin n) R)
    (hP : ∀ i, P * (L.c i).map (Int.cast : ℤ → R) = (L.c i).map (Int.cast : ℤ → R) * P) (x : Fin n → R) :
    P * ad L R x = ad L R x * P := by
  rw [w367434, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, hP i]

theorem w369861 (i : Fin n) :
    (L.c i).map (Int.cast : ℤ → K) = ((L.c i).map (Int.cast : ℤ → ℚ)).map (algebraMap ℚ K) := by
  ext a b; simp

theorem w065686 (W : Matrix (Fin n) (Fin n) ℚ) (hW : W ∈ w469729 L) (i : Fin n) :
    W.map (algebraMap ℚ K) * (L.c i).map (Int.cast : ℤ → K) =
      (L.c i).map (Int.cast : ℤ → K) * W.map (algebraMap ℚ K) := by
  rw [w369861 L K, ← Matrix.map_mul, ← Matrix.map_mul, (w738446 L W).mp hW i]

def w317839 (P : Matrix (Fin n) (Fin n) K) : w694805 L K →ₗ[K] w694805 L K :=
  (w333388 L K).toLinearMap ∘ₗ P.mulVecLin ∘ₗ (w333388 L K).symm.toLinearMap

theorem w002849 (P : Matrix (Fin n) (Fin n) K) (v : w694805 L K) :
    w317839 L K P v = w333388 L K (P *ᵥ (w333388 L K).symm v) := rfl

theorem w690368 (c : K) (P : Matrix (Fin n) (Fin n) K) (v : w694805 L K) :
    w317839 L K (c • P) v = c • w317839 L K P v := by
  rw [w002849, w002849, Matrix.smul_mulVec, map_smul]

def w240604 (v : w694805 L K) : Matrix (Fin n) (Fin n) K →ₗ[K] w694805 L K where
  toFun P := w317839 L K P v
  map_add' P Q := by rw [w002849, w002849, w002849, Matrix.add_mulVec, map_add]
  map_smul' c P := by rw [w690368, RingHom.id_apply]

theorem w481154 (P : Matrix (Fin n) (Fin n) K)
    (hP : ∀ i, P * (L.c i).map (Int.cast : ℤ → K) = (L.c i).map (Int.cast : ℤ → K) * P) (x y : w694805 L K) :
    w317839 L K P ⁅x, y⁆ = ⁅x, w317839 L K P y⁆ := by
  rw [w002849, w002849, w989524, w989524, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, w892149 L P hP]

theorem w548896 (f : w694805 L K →ₗ[K] w694805 L K) (hf : ∀ x y : w694805 L K, f ⁅x, y⁆ = ⁅x, f y⁆) :
    ∃ P : Matrix (Fin n) (Fin n) K, w317839 L K P = f ∧
      ∀ i, P * (L.c i).map (Int.cast : ℤ → K) = (L.c i).map (Int.cast : ℤ → K) * P := by
  refine ⟨LinearMap.toMatrix' ((w333388 L K).symm.toLinearMap ∘ₗ f ∘ₗ (w333388 L K).toLinearMap), ?_, ?_⟩
  · apply LinearMap.ext; intro v
    rw [w002849, LinearMap.toMatrix'_mulVec]
    rfl
  · intro i
    apply Matrix.toLin'.injective
    apply LinearMap.ext; intro y
    simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    have h := hf (w333388 L K (Pi.single i 1)) (w333388 L K y)
    simp only [w989524, LinearEquiv.symm_apply_apply, w569235] at h
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [h, LinearEquiv.symm_apply_apply]

theorem w243016 (P : Matrix (Fin n) (Fin n) K)
    (hP : ∀ i, P * (L.c i).map (Int.cast : ℤ → K) = (L.c i).map (Int.cast : ℤ → K) * P) :
    ∃ (d : ℕ) (l : Fin d → K) (V : Fin d → Matrix (Fin n) (Fin n) ℚ), (∀ k, V k ∈ w469729 L) ∧
      P = ∑ k, l k • (V k).map (algebraMap ℚ K) := by
  obtain ⟨d, l, v, hl, w573381⟩ := w456479 K (fun p : Fin n × Fin n => P p.1 p.2)
  let V : Fin d → Matrix (Fin n) (Fin n) ℚ := fun k => Matrix.of fun a b => v k (a, b)
  have w161318 : P = ∑ k, l k • (V k).map (algebraMap ℚ K) := by
    ext a b
    have h1 := congrFun w573381 (a, b)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w269209] at h1
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul, V]
    exact h1
  refine ⟨d, l, V, fun k => ?_, w161318⟩
  rw [w738446]
  intro i
  have hC := w369861 L K i
  set C := (L.c i).map (Int.cast : ℤ → ℚ)
  have hsum : ∑ k, l k • (V k * C - C * V k).map (algebraMap ℚ K) = 0 := by
    have e1 : ∀ k, (V k * C - C * V k).map (algebraMap ℚ K) = (V k).map (algebraMap ℚ K) * C.map (algebraMap ℚ K) -
        C.map (algebraMap ℚ K) * (V k).map (algebraMap ℚ K) := fun k => by
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul]
    have e2 : ∑ k, l k • (V k * C - C * V k).map (algebraMap ℚ K) = P * C.map (algebraMap ℚ K) - C.map (algebraMap ℚ K) * P := by
      rw [w161318, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [e1, smul_sub, smul_mul_assoc, mul_smul_comm]
    rw [e2, ← hC, hP i, sub_self]
  have hw := w137835 K l hl (fun k (p : Fin n × Fin n) => (V k * C - C * V k) p.1 p.2) (by
    funext p
    have h2 := congrArg (fun M : Matrix (Fin n) (Fin n) K => M p.1 p.2) hsum
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.zero_apply, smul_eq_mul] at h2
    simp only [Finset.sum_apply, Pi.smul_apply, w269209, Pi.zero_apply, smul_eq_mul]
    exact h2) k
  exact sub_eq_zero.mp (Matrix.ext fun a b => congrFun hw (a, b))

theorem w147987 (W : Matrix (Fin n) (Fin n) ℚ) :
    ∃ (N : ℕ) (ω : Matrix (Fin n) (Fin n) ℤ), 0 < N ∧ ω.map (Int.cast : ℤ → ℚ) = (N : ℚ) • W := by
  classical
  refine ⟨∏ i, ∏ j, (W i j).den, Matrix.of fun i j => (W i j).num * (((∏ i, ∏ j, (W i j).den) / (W i j).den : ℕ) : ℤ),
    Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (W i j).den_pos, ?_⟩
  ext i j
  have hd : (W i j).den ∣ ∏ i, ∏ j, (W i j).den :=
    (Finset.dvd_prod_of_mem (fun j => (W i j).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ j, (W i j).den) (Finset.mem_univ i))
  obtain ⟨k, hk⟩ := hd
  simp only [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hk, Nat.mul_div_cancel_left _ (W i j).den_pos]
  push_cast
  have h1 := Rat.mul_den_eq_num (W i j)
  linear_combination (-(k : ℚ)) * h1

variable {L K}
variable {r : ℕ} (e : Basis (Fin r × Fin 3) K (w694805 L K))

def w570722 (s : Fin r) : Matrix (Fin n) (Fin n) ℚ →ₗ[ℚ] K where
  toFun W := e.repr (w317839 L K (W.map (algebraMap ℚ K)) (e (s, 0))) (s, 0)
  map_add' W W' := by
    rw [Matrix.map_add _ (map_add _), w002849, w002849, w002849, Matrix.add_mulVec, map_add, map_add,
      Finsupp.add_apply]
  map_smul' c W := by
    have h : (c • W).map (algebraMap ℚ K) = (algebraMap ℚ K c) • W.map (algebraMap ℚ K) := by
      ext a b; simp [Matrix.smul_apply, map_mul]
    rw [h, w690368, map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, Algebra.smul_def]

theorem w111879 (s : Fin r) (W : Matrix (Fin n) (Fin n) ℚ) :
    w570722 e s W = e.repr (w317839 L K (W.map (algebraMap ℚ K)) (e (s, 0))) (s, 0) := rfl

theorem w901419 (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = w790252 K σ i • e i)
    (w574193 : ∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1)) (s t : Fin r) (hst : s ≠ t) :
    ∃ W ∈ w469729 L, w570722 e s W ≠ w570722 e t W := by
  obtain ⟨P, hPf, hPc⟩ := w548896 L K (w165313 e s) (w508990 e ht w574193 s)
  obtain ⟨d, l, V, hV, w161318⟩ := w243016 L K P hPc
  by_contra w264725
  push Not at w264725
  have key : ∀ u : Fin r, w165313 e s (e (u, 0)) = (∑ k, l k * w570722 e u (V k)) • e (u, 0) := by
    intro u
    rw [← hPf, w161318]
    have h1 := map_sum (w240604 L K (e (u, 0))) (fun k => l k • (V k).map (algebraMap ℚ K)) Finset.univ
    simp only [w240604, LinearMap.coe_mk, AddHom.coe_mk] at h1
    rw [h1, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [w690368, w343599 e ht w574193 _ (w481154 L K _ (w065686 L K _ (hV k))) u 0,
      smul_smul]
    rfl
  have hs := key s
  have w654578 := key t
  rw [w410037, if_pos rfl] at hs
  rw [w410037, if_neg (Ne.symm hst)] at w654578
  have c1 := congrArg (fun v => e.repr v (s, 0)) hs
  simp only [Basis.repr_self, map_smul, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at c1
  have c2 : (∑ k, l k * w570722 e t (V k)) = 0 := by
    rcases smul_eq_zero.mp w654578.symm with h | h
    · exact h
    · exact absurd h (e.ne_zero _)
  have w915672 : (∑ k, l k * w570722 e s (V k)) = ∑ k, l k * w570722 e t (V k) :=
    Finset.sum_congr rfl fun k _ => by rw [w264725 (V k) (hV k)]
  rw [w915672, c2] at c1
  exact one_ne_zero c1

theorem w913193 (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = w790252 K σ i • e i)
    (w574193 : ∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1)) :
    ∃ W ∈ w469729 L, ∀ s t : Fin r, s ≠ t → w570722 e s W ≠ w570722 e t W := by
  classical
  let p : {q : Fin r × Fin r // q.1 ≠ q.2} → Submodule ℚ (w469729 L) := fun q =>
    LinearMap.ker ((w570722 e q.1.1 - w570722 e q.1.2).comp (w469729 L).subtype)
  have hp : ∀ q, p q ≠ ⊤ := by
    intro q hq
    obtain ⟨W, hW, w713276⟩ := w901419 e ht w574193 q.1.1 q.1.2 q.2
    have h1 : (⟨W, hW⟩ : w469729 L) ∈ p q := by rw [hq]; exact Submodule.mem_top
    simp only [p, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.sub_apply,
      sub_eq_zero] at h1
    exact w713276 h1
  obtain ⟨W, hW⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  refine ⟨W.1, W.2, fun s t hst h => hW ⟨(s, t), hst⟩ ?_⟩
  simp only [p, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.sub_apply, sub_eq_zero]
  exact h

theorem w464395 (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = w790252 K σ i • e i)
    (w574193 : ∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1)) :
    ∃ (ω : Matrix (Fin n) (Fin n) ℤ) (a : Fin r → K), Function.Injective a ∧
      (∀ x, ω * ad L ℤ x = ad L ℤ x * ω) ∧
      ∀ i, w317839 L K (ω.map (Int.cast : ℤ → K)) (e i) = a i.1 • e i := by
  obtain ⟨W, hW, hd⟩ := w913193 e ht w574193
  obtain ⟨N, ω, hN, hω⟩ := w147987 W
  have w076243 : (N : K) ≠ 0 := by exact_mod_cast hN.ne'
  have w651674 : ω.map (Int.cast : ℤ → K) = (N : K) • W.map (algebraMap ℚ K) := by
    have h1 : ω.map (Int.cast : ℤ → K) = (ω.map (Int.cast : ℤ → ℚ)).map (algebraMap ℚ K) := by
      ext a b; simp
    rw [h1, hω]
    ext a b; simp [Matrix.smul_apply, map_mul]
  have hm : ∀ A B : Matrix (Fin n) (Fin n) ℤ, (A * B).map (Int.cast : ℤ → ℚ) = A.map Int.cast * B.map Int.cast :=
    fun A B => by simpa using Matrix.map_mul (f := Int.castRingHom ℚ) (L := A) (M := B)
  refine ⟨ω, fun s => (N : K) * w570722 e s W, ?_, ?_, ?_⟩
  · intro s t h
    by_contra hst
    exact hd s t hst (mul_left_cancel₀ w076243 h)
  · intro x
    have w673740 := w892149 L W ((w738446 L W).mp hW) (fun i => ((x i : ℤ) : ℚ))
    have w859001 : (ad L ℤ x).map (Int.cast : ℤ → ℚ) = ad L ℚ (fun i => ((x i : ℤ) : ℚ)) := by
      simpa using w463033 L (Int.castRingHom ℚ) x
    refine Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective ?_
    show (ω * ad L ℤ x).map (Int.cast : ℤ → ℚ) = (ad L ℤ x * ω).map (Int.cast : ℤ → ℚ)
    rw [hm, hm, hω, w859001, smul_mul_assoc, mul_smul_comm, w673740]
  · rintro ⟨s, k⟩
    have hs := w343599 e ht w574193 (w317839 L K (W.map (algebraMap ℚ K)))
      (w481154 L K _ (w065686 L K W hW)) s k
    rw [w651674, w690368, hs, smul_smul]
    rfl

end w909191

section w609125
variable {F K : Type} [Field F] [Field K] [Algebra F K]

def w160321 {ι : Type} (x : ι → F) : ι → K := fun i => algebraMap F K (x i)

theorem w186115 {ι : Type} [Fintype ι] (x : ι → K) : ∃ (d : ℕ) (l : Fin d → K) (v : Fin d → ι → F),
    LinearIndependent F l ∧ x = ∑ k, l k • w160321 (K := K) (v k) := by
  let W := Submodule.span F (Set.range x)
  haveI : FiniteDimensional F W := FiniteDimensional.span_of_finite F (Set.finite_range x)
  let b := Module.finBasis F W
  have hx : ∀ i, x i ∈ W := fun i => Submodule.subset_span ⟨i, rfl⟩
  refine ⟨Module.finrank F W, fun k => (b k : K), fun k i => b.repr ⟨x i, hx i⟩ k, ?_, ?_⟩
  · exact b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  · funext i
    simp only [Finset.sum_apply, Pi.smul_apply, w160321, smul_eq_mul]
    have h2 := congrArg Subtype.val (b.sum_repr ⟨x i, hx i⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    refine h2.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [Algebra.smul_def, mul_comm]

theorem w187831 {ι : Type} {d : ℕ} (l : Fin d → K) (hl : LinearIndependent F l) (w : Fin d → ι → F)
    (h : ∑ k, l k • w160321 (K := K) (w k) = 0) : ∀ k, w k = 0 := by
  intro k; funext i
  have hi := congrFun h i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, w160321] at hi
  have := (Fintype.linearIndependent_iff.mp hl) (fun k => w k i) (by
    rw [← hi]; refine Finset.sum_congr rfl fun k _ => ?_; rw [Algebra.smul_def, mul_comm])
  exact this k

theorem w671699 {ι' m : Type} [Fintype ι'] [Fintype m] (b : ι' → m → F) (hb : LinearIndependent F b) :
    LinearIndependent K (fun j => w160321 (K := K) (b j)) := by
  rw [Fintype.linearIndependent_iff]
  intro μ hμ
  obtain ⟨d, l, v, hl, rfl⟩ := w186115 (F := F) μ
  have h1 : ∑ k, l k • w160321 (K := K) (∑ j, v k j • b j) = 0 := by
    rw [← hμ]
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w160321, map_sum, map_mul, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h2 := w187831 l hl _ h1
  have h3 : ∀ k j, v k j = 0 := fun k => (Fintype.linearIndependent_iff.mp hb) (v k) (h2 k)
  intro j
  simp [w160321, h3]

theorem w500161 {m : Type} [Fintype m] (A : Matrix m m F) (v : m → F) :
    A.map (algebraMap F K) *ᵥ w160321 (K := K) v = w160321 (K := K) (A *ᵥ v) := by
  funext i
  simp [w160321, Matrix.mulVec, dotProduct, map_sum, map_mul]

theorem w763477 {m : Type} (c : F) (v : m → F) : w160321 (K := K) (c • v) = algebraMap F K c • w160321 (K := K) v := by
  funext i; simp [w160321]

theorem w197700 {m : Type} (v w : m → F) : w160321 (K := K) (v + w) = w160321 (K := K) v + w160321 (K := K) w := by
  funext i; simp [w160321]

theorem w535056 {m : Type} (v : m → F) : w160321 (K := K) (-v) = -w160321 (K := K) v := by
  funext i; simp [w160321]

theorem w400062 {m : Type} : w160321 (K := K) (0 : m → F) = 0 := by
  funext i; simp [w160321]

theorem w790683 {m : Type} [Fintype m] [DecidableEq m] (A : Matrix m m F) : (A.map (algebraMap F K)).rank = A.rank := by
  classical
  let R := LinearMap.range A.mulVecLin
  let b := Module.finBasis F R
  have hli : LinearIndependent K (fun j => w160321 (K := K) (b j : m → F)) :=
    w671699 (K := K) (fun j => (b j : m → F)) (b.linearIndependent.map' R.subtype (Submodule.ker_subtype R))
  have w217862 : Submodule.span K (Set.range fun j => w160321 (K := K) (b j : m → F)) =
      LinearMap.range (A.map (algebraMap F K)).mulVecLin := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      obtain ⟨v, w573381⟩ := (b j).2
      refine ⟨w160321 (K := K) v, ?_⟩
      simp only [Matrix.mulVecLin_apply]
      rw [w500161]
      rw [show A *ᵥ v = (b j : m → F) from w573381]
    · rintro _ ⟨w, rfl⟩
      simp only [Matrix.mulVecLin_apply]
      have w523213 : ∀ i, (Pi.single i (1 : K) : m → K) = w160321 (K := K) (Pi.single i (1 : F)) := by
        intro i; funext j; by_cases h : j = i
        · subst h; simp [w160321]
        · simp [w160321, Pi.single_apply, h]
      have w215376 : w = ∑ i, w i • (Pi.single i (1 : K) : m → K) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply, mul_ite]
      have hw : A.map (algebraMap F K) *ᵥ w = ∑ i, w i • w160321 (K := K) (A *ᵥ Pi.single i 1) := by
        conv_lhs => rw [w215376]
        rw [Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mulVec_smul, w523213, w500161]
      rw [hw]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      have hmem : A *ᵥ Pi.single i 1 ∈ R := ⟨Pi.single i 1, rfl⟩
      have hr' : A *ᵥ Pi.single i 1 = ∑ j, b.repr ⟨_, hmem⟩ j • (b j : m → F) := by
        have hs0 := congrArg Subtype.val (b.sum_repr ⟨_, hmem⟩)
        simp only [Submodule.coe_sum, Submodule.coe_smul] at hs0
        exact hs0.symm
      rw [hr']
      have hs : w160321 (K := K) (∑ j, b.repr ⟨_, hmem⟩ j • (b j : m → F)) =
          ∑ j, algebraMap F K (b.repr ⟨_, hmem⟩ j) • w160321 (K := K) (b j : m → F) := by
        funext t; simp [w160321, Finset.sum_apply, map_sum, map_mul, Algebra.smul_def]
      rw [hs]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  unfold Matrix.rank
  rw [← w217862, finrank_span_eq_card hli, Fintype.card_fin]

end w609125

section w983691
open Module
local notation "𝕜" => algebraicClosure ℚ ℂ

theorem w083138 {n : ℕ} (L : w148367 n) (x : Fin n → 𝕜) :
    ad L ℂ (w160321 (K := ℂ) x) = (ad L 𝕜 x).map (algebraMap 𝕜 ℂ) :=
  (w463033 L (algebraMap 𝕜 ℂ) x).symm

theorem w431241 {n : ℕ} (L : w148367 n) (y : Fin n → ℚ) :
    v337716 (w729349 y) = w160321 (K := ℂ) ((w333388 L 𝕜).symm (w497675 L 𝕜 y)) := by
  funext j
  simp only [w497675, LinearEquiv.symm_apply_apply, w160321, w269209, v337716, w729349]
  rw [← IsScalarTower.algebraMap_apply ℚ 𝕜 ℂ, eq_ratCast (algebraMap ℚ ℂ)]
  simp

theorem w398972 {n : ℕ} (L : w148367 n) (𝔱 : Submodule ℚ (Fin n → ℚ)) (v : w694805 L 𝕜)
    (w573381 : v ∈ w222949 L 𝕜 𝔱) : w160321 (K := ℂ) ((w333388 L 𝕜).symm v) ∈ v015092 𝔱 := by
  induction w573381 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    apply Submodule.subset_span
    exact ⟨y, hy, w431241 L y⟩
  | zero => rw [map_zero, w400062]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add, w197700]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul, w763477]; exact Submodule.smul_mem _ _ hx

theorem w582294 {n : ℕ} (L : w148367 n) (𝔱 : Submodule ℚ (Fin n → ℚ))
    (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) {r : ℕ} (hr : r = finrank ℚ 𝔱)
    (e : Module.Basis (Fin r × Fin 3) 𝕜 (w694805 L 𝕜)) (he : ∀ σ, e (σ, 1) ∈ w222949 L 𝕜 𝔱) :
    w222949 L 𝕜 𝔱 = Submodule.span 𝕜 (Set.range fun σ => e (σ, 1)) := by
  have hli : LinearIndependent 𝕜 (fun σ => e (σ, 1)) :=
    e.linearIndependent.comp (fun σ => (σ, 1)) (fun a b h => (Prod.mk.inj h).1)
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]; rintro _ ⟨σ, rfl⟩; exact he σ
  · rw [finrank_span_eq_card hli, Fintype.card_fin, hr]
    exact (w337906 L 𝕜 𝔱 hab).symm

theorem w577760 (D : w063846) (𝔱 : w508236 D.n) (h : One D 𝔱) (hpos : 0 < finrank ℚ 𝔱) :
    ∃ (r : ℕ) (e : Module.Basis (Fin r × Fin 3) ℂ (w295602 D.n ℂ)) (ω : w427199 D.n ℤ) (a : Fin r → ℂ),
      (∀ i j, IsAlgebraic ℚ (e i j)) ∧ (∀ σ, e (σ, 1) ∈ v015092 𝔱) ∧
      (∀ σ i, ad D.L ℂ (e (σ, 1)) *ᵥ e i = (if σ = i.1 then 1 - (i.2.1 : ℂ) else 0) • e i) ∧
      (Function.Injective a ∧ (∀ x, ω * ad D.L ℤ x = ad D.L ℤ x * ω) ∧
        ∀ i, ω.map (Int.cast : ℤ → ℂ) *ᵥ e i = a i.1 • e i) ∧
      ∀ v ∈ v015092 𝔱, v ∈ Submodule.span ℂ (Set.range fun σ => e (σ, 1)) := by
  classical
  obtain ⟨r, e₀, α, hr, h1, h2, h3, h4⟩ := w755106 D 𝔱 h hpos
  obtain ⟨ω, a₀, hinj, hcomm, w022294⟩ := w464395 e₀ h2 h4
  have hc : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := h.1.2.1
  have hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := fun a ha => (hc a).mp ha
  have hli : LinearIndependent ℂ (fun i => w160321 (K := ℂ) ((w333388 D.L 𝕜).symm (e₀ i))) :=
    w671699 (K := ℂ) (fun i => (w333388 D.L 𝕜).symm (e₀ i))
      (e₀.linearIndependent.map' (w333388 D.L 𝕜).symm.toLinearMap (LinearEquiv.ker _))
  have hn3 : D.n = 3 * finrank ℚ 𝔱 := by
    have w977972 := h.2.2.2.1
    rw [finrank_top, Module.finrank_fin_fun, top_inf_eq] at w977972
    exact w977972
  have hcard : Fintype.card (Fin r × Fin 3) = finrank ℂ (w295602 D.n ℂ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Module.finrank_fin_fun, hn3, hr, mul_comm]
  haveI : Nonempty (Fin r × Fin 3) := ⟨(⟨0, hr ▸ hpos⟩, 0)⟩
  have he : ∀ i, (basisOfLinearIndependentOfCardEqFinrank hli hcard) i =
      w160321 (K := ℂ) ((w333388 D.L 𝕜).symm (e₀ i)) := fun i =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli hcard) i
  have w477261 := w582294 D.L 𝔱 hab hr e₀ h1
  refine ⟨r, basisOfLinearIndependentOfCardEqFinrank hli hcard, ω, fun s => algebraMap 𝕜 ℂ (a₀ s),
    ?_, ?_, ?_, ⟨?_, hcomm, ?_⟩, ?_⟩
  · intro i j
    rw [he]
    exact mem_algebraicClosure_iff.mp (((w333388 D.L 𝕜).symm (e₀ i)) j).2
  · intro σ; rw [he]; exact w398972 D.L 𝔱 _ (h1 σ)
  · intro σ i
    rw [he, he, w083138, w500161]
    have ht := h2 σ i
    rw [w989524] at ht
    have ht' : ad D.L 𝕜 ((w333388 D.L 𝕜).symm (e₀ (σ, 1))) *ᵥ (w333388 D.L 𝕜).symm (e₀ i) =
        (if σ = i.1 then 1 - ((i.2 : ℕ) : 𝕜) else 0) • (w333388 D.L 𝕜).symm (e₀ i) := by
      have h5 := congrArg (w333388 D.L 𝕜).symm ht
      rw [LinearEquiv.symm_apply_apply, map_smul] at h5
      exact h5
    rw [ht', w763477]
    congr 1
    split_ifs <;> simp
  · exact (algebraMap 𝕜 ℂ).injective.comp hinj
  · intro i
    rw [he]
    have hm : ω.map (Int.cast : ℤ → ℂ) = (ω.map (Int.cast : ℤ → 𝕜)).map (algebraMap 𝕜 ℂ) := by
      ext a b; simp
    rw [hm, w500161]
    have hi := w022294 i
    rw [w002849] at hi
    have hi' : ω.map (Int.cast : ℤ → 𝕜) *ᵥ (w333388 D.L 𝕜).symm (e₀ i) = a₀ i.1 • (w333388 D.L 𝕜).symm (e₀ i) := by
      have h5 := congrArg (w333388 D.L 𝕜).symm hi
      rw [LinearEquiv.symm_apply_apply, map_smul] at h5
      exact h5
    rw [hi', w763477]
  · intro v w573381
    refine (Submodule.span_le.mpr ?_) w573381
    rintro _ ⟨y, hy, rfl⟩
    show v337716 (w729349 y) ∈ _
    have w157985 : w497675 D.L 𝕜 y ∈ w222949 D.L 𝕜 𝔱 := Submodule.subset_span ⟨y, hy, rfl⟩
    rw [w477261] at w157985
    obtain ⟨c, hc'⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp w157985
    rw [w431241 D.L y, ← hc', map_sum]
    have hsum : ∀ (w : Fin r → Fin D.n → 𝕜), w160321 (K := ℂ) (∑ σ, w σ) = ∑ σ, w160321 (K := ℂ) (w σ) := by
      intro w; funext j; simp [w160321, Finset.sum_apply, map_sum]
    rw [hsum]
    refine Submodule.sum_mem _ fun σ _ => ?_
    rw [map_smul, w763477, ← he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, rfl⟩)

end w983691

section w919421
open Module

def w599012 {n : ℕ} (L : w148367 n) (K : Type) [Field K] (v : Fin n → K) : (Fin n → K) →ₗ[K] (Fin n → K) where
  toFun x := ad L K x *ᵥ v
  map_add' x y := by rw [w958165, Matrix.add_mulVec]
  map_smul' c x := by rw [w005723, Matrix.smul_mulVec, RingHom.id_apply]

theorem w608290 {n : ℕ} (U : Submodule ℚ (Fin n → ℚ)) (y : Fin n → ℝ) (hy : y ∈ w398963 U) : v337716 y ∈ v015092 U := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z, hz, rfl⟩ := hx
    exact Submodule.subset_span ⟨z, hz, rfl⟩
  | zero =>
    have h0 : v337716 (0 : Fin n → ℝ) = 0 := by funext j; simp [v337716]
    rw [h0]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have h0 : v337716 (x + y) = v337716 x + v337716 y := by funext j; simp [v337716]
    rw [h0]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    have h0 : v337716 (c • x) = (c : ℂ) • v337716 x := by funext j; simp [v337716]
    rw [h0]; exact Submodule.smul_mem _ _ hx

theorem w477781 {K : Type} [Field K] {m ι : Type} [Fintype m] [DecidableEq m] [Fintype ι]
    (e : Module.Basis ι K (m → K)) (B : Matrix m m K) (l : ι → K) (T : Finset ι) (hT : ∀ i, i ∈ T ↔ l i ≠ 0)
    (hB : ∀ i, B *ᵥ e i = l i • e i) : B.rank = T.card := by
  have hli : LinearIndependent K (e ∘ (Subtype.val : T → ι)) := e.linearIndependent.comp _ Subtype.val_injective
  have w217862 : Submodule.span K (Set.range (e ∘ (Subtype.val : T → ι))) = LinearMap.range B.mulVecLin := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      have ht : l t.1 ≠ 0 := (hT t.1).mp t.2
      refine ⟨(l t.1)⁻¹ • e t.1, ?_⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_smul, hB, smul_smul, inv_mul_cancel₀ ht, one_smul,
        Function.comp_apply]
    · rintro _ ⟨w, rfl⟩
      simp only [Matrix.mulVecLin_apply]
      rw [← e.sum_repr w, Matrix.mulVec_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [Matrix.mulVec_smul, hB, smul_smul]
      by_cases hi : l i = 0
      · rw [hi, mul_zero, zero_smul]; exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, (hT i).mpr hi⟩, rfl⟩)
  unfold Matrix.rank
  rw [← w217862, finrank_span_eq_card hli, Fintype.card_coe]

theorem w277745 {r : ℕ} (c : Fin r → ℂ) (T : Finset (Fin r × Fin 3)) (S : Finset (Fin r))
    (hT : ∀ i, i ∈ T ↔ c i.1 * (1 - ((i.2 : ℕ) : ℂ)) ≠ 0) (hS : ∀ s, s ∈ S ↔ c s ≠ 0) : T.card = 2 * S.card := by
  have h : T = S ×ˢ ({0, 2} : Finset (Fin 3)) := by
    ext ⟨s, k⟩
    rw [hT, Finset.mem_product, hS]
    rcases w104706 k with rfl | rfl | rfl
    · simp
    · simp
    · simp only [w968972]; norm_num
  rw [h, Finset.card_product, show ({0, 2} : Finset (Fin 3)).card = 2 by decide, mul_comm]

theorem w580132 (c : ℂ) (h : c ^ 3 = -c) : c = 0 ∨ c = Complex.I ∨ c = -Complex.I := by
  have h1 : c * ((c - Complex.I) * (c + Complex.I)) = 0 := by
    linear_combination h - c * Complex.I_sq
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact Or.inl h2
  · rcases mul_eq_zero.mp h2 with h3 | h3
    · exact Or.inr (Or.inl (sub_eq_zero.mp h3))
    · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h3))

theorem w038197 {K m : Type} [Field K] [Fintype m] [DecidableEq m] (B : Matrix m m K) (v : m → K) (μ : K)
    (h : B *ᵥ v = μ • v) : ∀ k : ℕ, (B ^ k) *ᵥ v = μ ^ k • v := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul]
    congr 1
    ring

def w643552 : Fin 3 → Fin 3 := ![2, 1, 0]

theorem w584782 : ∀ k, w643552 (w643552 k) = k := by decide

theorem w955564 : -Complex.I ≠ Complex.I := by
  intro h
  have h2 : (2 : ℂ) * Complex.I = 0 := by linear_combination -h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · norm_num at h3
  · exact Complex.I_ne_zero h3

theorem w893489 (D : w063846) (𝔱 : w508236 D.n) (h : One D 𝔱) {r : ℕ} (e : Module.Basis (Fin r × Fin 3) ℂ (w295602 D.n ℂ))
    (ω : w427199 D.n ℤ) (a : Fin r → ℂ) (halg : ∀ i j, IsAlgebraic ℚ (e i j)) (w796801 : ∀ σ, e (σ, 1) ∈ v015092 𝔱)
    (hwt : ∀ σ i, ad D.L ℂ (e (σ, 1)) *ᵥ e i = (if σ = i.1 then 1 - (i.2.1 : ℂ) else 0) • e i)
    (w362383 : Function.Injective a ∧ (∀ x, ω * ad D.L ℤ x = ad D.L ℤ x * ω) ∧
      ∀ i, ω.map (Int.cast : ℤ → ℂ) *ᵥ e i = a i.1 • e i)
    (w217862 : ∀ v ∈ v015092 𝔱, v ∈ Submodule.span ℂ (Set.range fun σ => e (σ, 1))) : Nonempty (w816339 D 𝔱) := by
  classical
  have hy : v337716 D.y₀ ∈ v015092 𝔱 := w608290 𝔱 D.y₀ h.1.1.2.2
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (w217862 _ hy)
  have hB : ∀ i, ad D.L ℂ (v337716 D.y₀) *ᵥ e i = (c i.1 * (1 - ((i.2 : ℕ) : ℂ))) • e i := by
    intro i
    rw [← hc]
    have h1 := map_sum (w599012 D.L ℂ (e i)) (fun σ => c σ • e (σ, 1)) Finset.univ
    simp only [w599012, LinearMap.coe_mk, AddHom.coe_mk] at h1
    rw [h1]
    simp only [w005723, Matrix.smul_mulVec, hwt, smul_smul]
    rw [Finset.sum_eq_single i.1 (fun σ _ hσ => by rw [if_neg hσ, mul_zero, zero_smul])
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
  have hm : ad D.L ℂ (v337716 D.y₀) = (ad D.L ℝ D.y₀).map Complex.ofRealHom :=
    (w463033 D.L Complex.ofRealHom D.y₀).symm
  have w789047 : ad D.L ℂ (v337716 D.y₀) ^ 3 = -ad D.L ℂ (v337716 D.y₀) := by
    rw [hm, ← Matrix.map_pow, D.mem.1]
    ext a b; simp
  have w570746 : ∀ s, c s = 0 ∨ c s = Complex.I ∨ c s = -Complex.I := by
    intro s
    apply w580132
    have h0 := hB (s, 0)
    simp only [Fin.val_zero, Nat.cast_zero, sub_zero, mul_one] at h0
    have w573381 := w038197 _ _ _ h0 3
    rw [w789047, Matrix.neg_mulVec, h0, ← neg_smul] at w573381
    exact (smul_left_injective ℂ (e.ne_zero (s, 0)) w573381).symm
  let π : Fin r × Fin 3 → Fin r × Fin 3 := fun i => if c i.1 = Complex.I then (i.1, w643552 i.2) else i
  have hπ : Function.Involutive π := by
    intro i
    by_cases hi : c i.1 = Complex.I
    · simp [π, hi, w584782]
    · simp [π, hi]
  have w237831 : ∀ i, (π i).1 = i.1 := by
    intro i; by_cases hi : c i.1 = Complex.I
    · simp [π, hi]
    · simp [π, hi]
  let u : Fin r × Fin 3 → ℂˣ := fun i => if c i.1 = Complex.I ∧ i.2 = 1 then -1 else 1
  let e' := (e.reindex (hπ.toPerm π)).unitsSMul u
  have w681963 : ∀ i, e' i = ((u i : ℂˣ) : ℂ) • e (π i) := by
    intro i
    simp only [e', Basis.unitsSMul_apply, Basis.reindex_apply, Function.Involutive.toPerm_symm,
      Function.Involutive.coe_toPerm, Units.smul_def]
  have hσ1 : ∀ σ, e' (σ, 1) = (if c σ = Complex.I then -1 else 1 : ℂ) • e (σ, 1) := by
    intro σ
    rw [w681963]
    by_cases hf : c σ = Complex.I
    · simp [u, π, hf, w643552]
    · simp [u, π, hf]
  let S := Finset.univ.filter fun s => c s ≠ 0
  have hS : ∀ s, s ∈ S ↔ c s ≠ 0 := fun s => by simp [S]
  let T := Finset.univ.filter fun i : Fin r × Fin 3 => c i.1 * (1 - ((i.2 : ℕ) : ℂ)) ≠ 0
  have hT : ∀ i, i ∈ T ↔ c i.1 * (1 - ((i.2 : ℕ) : ℂ)) ≠ 0 := fun i => by simp [T]
  have w304552 : (ad D.L ℝ D.y₀).map (algebraMap ℝ ℂ) = ad D.L ℂ (v337716 D.y₀) := by
    rw [hm]; rfl
  have hdm : w293545 D.L D.y₀ = S.card := by
    show (ad D.L ℝ D.y₀).rank / 2 = S.card
    rw [← w790683 (F := ℝ) (K := ℂ), w304552, w477781 e _ _ T hT hB, w277745 c T S hT hS]
    omega
  let E : Fin (w293545 D.L D.y₀) ≃ S := (finCongr hdm).trans S.equivFin.symm
  refine ⟨⟨r, e', ?_, ?_, ?_, ω, a, ⟨w362383.1, w362383.2.1, ?_⟩,
    ⟨fun j => (E j).1, fun x y hxy => E.injective (Subtype.ext hxy)⟩, ?_⟩⟩
  · intro i j
    rw [w681963]
    by_cases hu : c i.1 = Complex.I ∧ i.2 = 1
    · simp only [u, if_pos hu, Units.val_neg, Units.val_one, neg_smul, one_smul, Pi.neg_apply]
      exact (halg _ j).neg
    · simp only [u, if_neg hu, Units.val_one, one_smul]
      exact halg _ j
  · intro σ
    rw [hσ1]
    exact Submodule.smul_mem _ _ (w796801 σ)
  · rintro σ ⟨s, k⟩
    rw [hσ1, w681963, w005723, Matrix.smul_mulVec, Matrix.mulVec_smul, hwt, smul_smul, smul_smul, smul_smul]
    congr 1
    by_cases hs : σ = s
    · subst hs
      by_cases hf : c σ = Complex.I
      · rcases w104706 k with rfl | rfl | rfl <;> simp [π, u, hf, w643552, w968972] <;> norm_num
      · simp [π, u, hf]
    · have h1 : σ ≠ (π (s, k)).1 := by rw [w237831]; exact hs
      simp [h1, hs]
  · rintro ⟨s, k⟩
    rw [w681963, Matrix.mulVec_smul, w362383.2.2, w237831, smul_comm]
  · have hfin : ∑ j, e' ((E j).1, 1) = ∑ σ ∈ S, e' (σ, 1) := by
      rw [← Finset.sum_coe_sort S]; exact Equiv.sum_comp E (fun x : S => e' (x.1, 1))
    show Complex.I • v337716 D.y₀ = ∑ j, e' ((E j).1, 1)
    rw [hfin, ← hc, Finset.smul_sum]
    simp only [S, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [smul_smul, hσ1]
    rcases w570746 σ with h0 | h0 | h0
    · simp [h0]
    · simp [h0]
    · simp [h0, w955564]

theorem w919685 : w057177 := by
  intro D 𝔱 h
  by_cases hpos : 0 < finrank ℚ 𝔱
  · obtain ⟨r, e, ω, a, halg, w796801, hwt, w362383, w217862⟩ := w577760 D 𝔱 h hpos
    exact w893489 D 𝔱 h e ω a halg w796801 hwt w362383 w217862
  · have h0 : finrank ℚ 𝔱 = 0 := by omega
    have hn : D.n = 0 := by
      have w977972 := h.2.2.2.1
      rw [finrank_top, Module.finrank_fin_fun, top_inf_eq, h0] at w977972
      simpa using w977972
    haveI : IsEmpty (Fin D.n) := by rw [hn]; infer_instance
    have hdm : w293545 D.L D.y₀ = 0 := by
      show (ad D.L ℝ D.y₀).rank / 2 = 0
      have h1 := Matrix.rank_le_card_width (ad D.L ℝ D.y₀)
      rw [Fintype.card_fin] at h1
      omega
    exact ⟨⟨0, Module.Basis.empty _, fun i => isEmptyElim i, fun σ => σ.elim0, fun σ => σ.elim0, 0,
      fun σ => σ.elim0, ⟨fun x y _ => Subsingleton.elim x y, fun x => by simp, fun i => isEmptyElim i⟩,
      ⟨fun j => (Fin.cast hdm j).elim0, fun x => (Fin.cast hdm x).elim0⟩, Subsingleton.elim _ _⟩⟩

end w919421

end w581521.v169275
