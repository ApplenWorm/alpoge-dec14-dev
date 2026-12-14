import P.M28987

noncomputable section
namespace w439130.w906888
open NumberField Module
open scoped nonZeroDivisors

section Dual
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] [DecidableEq ι]
  (ω : Basis ι ℤ (𝓞 F))

private def w160365 : Basis ι ℚ F :=
  Basis.localizationLocalization ℚ ℤ⁰ F ω

private def w954022 : Basis ι ℚ F :=
  (Algebra.traceForm ℚ F).dualBasis (traceForm_nondegenerate ℚ F) (w160365 ω)

private theorem w292252 (j : ι) : w160365 ω j = ((ω j : 𝓞 F) : F) :=
  Basis.localizationLocalization_apply ℚ ℤ⁰ F ω j

private theorem w580206 (k j : ι) :
    Algebra.trace ℚ F (w954022 ω k * w160365 ω j) = if j = k then 1 else 0 := by
  rw [← Algebra.traceForm_apply]
  exact LinearMap.BilinForm.apply_dualBasis_left _ _ _ _

private theorem w921908 (k : ι) (z : F) :
    Algebra.trace ℚ F (w954022 ω k * z) = (w160365 ω).repr z k := by
  have h : (Algebra.traceForm ℚ F) (w954022 ω k) = (w160365 ω).coord k := by
    refine (w160365 ω).ext fun i => ?_
    rw [Algebra.traceForm_apply, w580206, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_apply]
  have h' := LinearMap.congr_fun h z
  rwa [Algebra.traceForm_apply, Basis.coord_apply] at h'

private theorem w300558 (k : ι) (a : 𝓞 F) :
    Algebra.trace ℚ F (w954022 ω k * (a : F)) = (ω.repr a k : ℚ) := by
  rw [w921908]
  simp [w160365]

private theorem w595393 (y : F) :
    y = ∑ j, Algebra.trace ℚ F (y * w160365 ω j) • w954022 ω j := by
  conv_lhs => rw [← (w954022 ω).sum_repr y]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [w954022, LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply]

private theorem w224416 : ∑ j, ((ω j : 𝓞 F) : F) * w954022 ω j = 1 := by
  rw [(w954022 ω).ext_elem_iff]
  intro i
  rw [w954022, LinearMap.BilinForm.dualBasis_repr_apply, LinearMap.BilinForm.dualBasis_repr_apply,
    Algebra.traceForm_apply, Algebra.traceForm_apply, one_mul, Finset.sum_mul, map_sum,
    Algebra.trace_eq_matrix_trace (w160365 ω), Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, ← w921908]
  simp only [w292252, w954022]
  congr 1
  ring

private theorem w825890 (x : 𝓞 F) (k : ι) :
    (x : F) * w954022 ω k = ∑ j, ((ω.repr (x * ω j) k : ℤ) : F) * w954022 ω j := by
  conv_lhs => rw [w595393 ω ((x : F) * w954022 ω k)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : Algebra.trace ℚ F ((x : F) * w954022 ω k * w160365 ω j) =
      (ω.repr (x * ω j) k : ℚ) := by
    rw [← w300558, w292252]
    congr 1
    push_cast
    ring
  rw [h, Rat.smul_def, Rat.cast_intCast]

private theorem w402652 (k : ι) :
    w954022 ω k ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [FractionalIdeal.mem_dual one_ne_zero]
  intro z hz
  obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp hz
  refine ⟨ω.repr a k, ?_⟩
  rw [Algebra.traceForm_apply]
  have h := w300558 ω k a
  simpa using h.symm

private theorem w621367 (δ : 𝓞 F) (hδ : δ ∈ differentIdeal ℤ (𝓞 F)) (k : ι) :
    ∃ z : 𝓞 F, (z : F) = (δ : F) * w954022 ω k := by
  have h1 : ((δ : 𝓞 F) : F) ∈
      ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) :=
    (FractionalIdeal.mem_coeIdeal _).mpr ⟨δ, hδ, rfl⟩
  rw [coeIdeal_differentIdeal ℤ ℚ F (𝓞 F)] at h1
  have h2 := FractionalIdeal.mul_mem_mul h1 (w402652 ω k)
  rw [inv_mul_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)] at h2
  exact (FractionalIdeal.mem_one_iff _).mp h2

private theorem w377962 (δ : 𝓞 F) (hδ : δ ∈ differentIdeal ℤ (𝓞 F)) :
    ∃ z : ι → 𝓞 F, ∑ k, ω k * z k = δ ∧
      ∀ x : 𝓞 F, ∀ k, x * z k = ∑ j, ω.repr (x * ω j) k • z j := by
  choose z hz using w621367 ω δ hδ
  have hz' : ∀ k, algebraMap (𝓞 F) F (z k) = algebraMap (𝓞 F) F δ * w954022 ω k := hz
  refine ⟨z, ?_, fun x k => ?_⟩
  · apply RingOfIntegers.coe_injective
    have h : ∑ j, algebraMap (𝓞 F) F δ * (algebraMap (𝓞 F) F (ω j) * w954022 ω j) =
        algebraMap (𝓞 F) F δ := by
      rw [← Finset.mul_sum]
      exact (congrArg (fun y : F => (δ : F) * y) (w224416 ω)).trans (mul_one _)
    rw [map_sum, ← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, hz']
    ring
  · apply RingOfIntegers.coe_injective
    have h : algebraMap (𝓞 F) F δ * (algebraMap (𝓞 F) F x * w954022 ω k) =
        ∑ j, algebraMap (𝓞 F) F δ * (((ω.repr (x * ω j) k : ℤ) : F) * w954022 ω j) := by
      rw [← Finset.mul_sum]
      exact congrArg (fun y : F => (δ : F) * y) (w825890 ω x k)
    rw [map_sum, map_mul, hz', mul_left_comm, h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, hz', zsmul_eq_mul]
    ring

end Dual

theorem w957090 : w437652 := by
  intro F _ _ δ x hδ
  classical
  set ω := RingOfIntegers.basis F
  obtain ⟨z, hsum, hmul⟩ := w377962 ω δ hδ
  have hA : ∑ k, ω k • KaehlerDifferential.D ℤ (𝓞 F) (x * z k) =
      x • ∑ k, ω k • KaehlerDifferential.D ℤ (𝓞 F) (z k) + δ • KaehlerDifferential.D ℤ (𝓞 F) x := by
    rw [Finset.smul_sum, ← hsum, Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Derivation.leibniz]
    simp only [smul_add, smul_smul]
    rw [mul_comm (ω k) x]
  have hB : ∑ k, ω k • KaehlerDifferential.D ℤ (𝓞 F) (x * z k) =
      x • ∑ k, ω k • KaehlerDifferential.D ℤ (𝓞 F) (z k) := by
    simp only [hmul, map_sum, map_zsmul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : ∀ k, ω k • (ω.repr (x * ω j) k • KaehlerDifferential.D ℤ (𝓞 F) (z j)) =
        (ω.repr (x * ω j) k • ω k) • KaehlerDifferential.D ℤ (𝓞 F) (z j) := fun k => by
      rw [smul_assoc, smul_comm]
    rw [Finset.sum_congr rfl fun k _ => e k, ← Finset.sum_smul, ω.sum_repr, smul_smul]
  have h := hA.symm.trans hB
  simpa using h

end w439130.w906888
