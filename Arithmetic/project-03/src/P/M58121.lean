module
public import P.M15964

public section

noncomputable section

universe u

namespace w439130.w611278.v100749

open MvPolynomial TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem w216889 {σ R : Type*} [CommRing R]
    {p : MvPolynomial σ R} {n : ℕ} (hp : p.IsHomogeneous n) (q : MvPolynomial σ R) (m : ℕ) :
    homogeneousComponent m (p * q) = if n ≤ m then p * homogeneousComponent (m - n) q else 0 := by
  classical
  have h := DirectSum.coe_decompose_mul_of_left_mem (𝒜 := homogeneousSubmodule σ R) (b := q) m
    ((mem_homogeneousSubmodule n p).2 hp)
  rwa [← decomposition.decompose'_apply, ← decomposition.decompose'_apply]

namespace w768258

variable {ι R : Type*} [CommRing R] (C : w768258 ι R)

private def w860592 (j : ℕ) (d : ℤ) (v : Fin (C.rank j) → MvPolynomial ι R) :
    Fin (C.rank j) → MvPolynomial ι R :=
  fun l => if 0 ≤ d - C.twist j l then homogeneousComponent (d - C.twist j l).toNat (v l) else 0

private theorem w649296 (j : ℕ) (d : ℤ) (v : Fin (C.rank j) → MvPolynomial ι R) :
    C.w860592 j d v ∈ C.w189907 j d := by
  refine Submodule.mem_pi.2 fun l _ => ?_
  by_cases h : 0 ≤ d - C.twist j l <;>
    simp only [w860592, h, ↓reduceIte, homogeneousComponent_mem, Submodule.zero_mem]

private theorem w526525 {j : ℕ} {d : ℤ} {v : Fin (C.rank j) → MvPolynomial ι R}
    (w573381 : v ∈ C.w189907 j d) : C.w860592 j d v = v := by
  funext l
  have hl := Submodule.mem_pi.1 w573381 l (Set.mem_univ l)
  by_cases h : 0 ≤ d - C.twist j l
  · simp only [h, ↓reduceIte] at hl
    simp only [w860592, h, ↓reduceIte,
      homogeneousComponent_eq_self ((mem_homogeneousSubmodule _ _).1 hl)]
  · simp only [h, ↓reduceIte, Submodule.mem_bot] at hl
    simp only [w860592, h, ↓reduceIte, hl]

private theorem w479471 (j : ℕ) (d : ℤ) (u : Fin (C.rank (j + 1)) → MvPolynomial ι R) :
    (C.diff j).mulVec (C.w860592 (j + 1) d u) = C.w860592 j d ((C.diff j).mulVec u) := by
  funext k
  simp only [Matrix.mulVec, dotProduct, w860592]
  by_cases hk : 0 ≤ d - C.twist j k
  · simp only [hk, ↓reduceIte, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hD : C.diff j k l = 0
    · simp [hD]
    obtain ⟨n, hn, hh⟩ := C.homogeneous j k l hD
    rw [w216889 hh]
    by_cases hl : 0 ≤ d - C.twist (j + 1) l
    · simp only [hl, ↓reduceIte, show n ≤ (d - C.twist j k).toNat by omega,
        show (d - C.twist (j + 1) l).toNat = (d - C.twist j k).toNat - n by omega]
    · simp only [hl, ↓reduceIte, show ¬n ≤ (d - C.twist j k).toNat by omega, mul_zero]
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hD : C.diff j k l = 0
    · simp [hD]
    obtain ⟨n, hn, -⟩ := C.homogeneous j k l hD
    simp only [show ¬0 ≤ d - C.twist (j + 1) l by omega, ↓reduceIte, mul_zero]

private theorem w046390 {j : ℕ} {d : ℤ} {v : Fin (C.rank (j + 1)) → MvPolynomial ι R}
    (w573381 : v ∈ C.w189907 (j + 1) d) : (C.diff j).mulVec v ∈ C.w189907 j d := by
  rw [← C.w526525 w573381, w479471]
  exact C.w649296 j d _

private def w898722 (d : ℤ) : C.w189907 1 d →ₗ[R] C.w189907 0 d :=
  LinearMap.codRestrict _
    ((Matrix.mulVecLin (C.diff 0)).restrictScalars R ∘ₗ (C.w189907 1 d).subtype)
    fun v => C.w046390 v.2

private abbrev w548498 (d : ℤ) : Submodule R (C.w189907 0 d) :=
  (LinearMap.range ((Matrix.mulVecLin (C.diff 0)).restrictScalars R)).comap (C.w189907 0 d).subtype

private theorem w305033 (d : ℤ) : LinearMap.range (C.w898722 d) = C.w548498 d := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v.1, rfl⟩
  · rintro ⟨u, hu⟩
    refine ⟨⟨C.w860592 1 d u, C.w649296 1 d u⟩, Subtype.ext ?_⟩
    change (C.diff 0).mulVec (C.w860592 1 d u) = x.1
    rw [w479471, show (C.diff 0).mulVec u = x.1 from hu, C.w526525 x.2]

end w768258

open w768258

theorem w501352 : w963555.{u} := by
  intro hbase _ ι B B' _ _ _ C d
  set C' := C.v288993 (algebraMap B B')
  obtain ⟨e, he⟩ := hbase ι B B' C 0 d
  obtain ⟨e₁, he₁⟩ := hbase ι B B' C 1 d
  have hcomm : e.toLinearMap ∘ₗ (C.w898722 d).baseChange B' =
      C'.w898722 d ∘ₗ e₁.toLinearMap := by
    refine TensorProduct.AlgebraTensorModule.ext fun a v => ?_
    have h1 : e (1 ⊗ₜ C.w898722 d v) = C'.w898722 d (e₁ (1 ⊗ₜ v)) := by
      refine Subtype.ext (funext fun k => (he _ k).trans ?_)
      change MvPolynomial.map (algebraMap B B') ((C.diff 0).mulVec v.1 k) =
        ((C.diff 0).map (MvPolynomial.map (algebraMap B B'))).mulVec (e₁ (1 ⊗ₜ v)).1 k
      exact (RingHom.map_mulVec (MvPolynomial.map (algebraMap B B')) (C.diff 0) v.1 k).trans
        (congrArg (fun w => Matrix.mulVec _ w k) (funext fun l => (he₁ v l).symm))
    have ha : ∀ {M : Type u} [AddCommGroup M] [Module B M] (m : M),
        a ⊗ₜ[B] m = a • (1 ⊗ₜ[B] m : B' ⊗[B] M) := fun m => by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_coe]
    rw [ha, ha, map_smul, map_smul, map_smul, h1]
  have hc : ∀ s, e ((C.w898722 d).baseChange B' s) = C'.w898722 d (e₁ s) :=
    fun s => LinearMap.congr_fun hcomm s
  have hex : Function.Exact ((C.w898722 d).baseChange B')
      ((C.w548498 d).mkQ.baseChange B') := by
    rw [LinearMap.baseChange_eq_ltensor, LinearMap.baseChange_eq_ltensor]
    exact lTensor_exact B' (LinearMap.exact_iff.2 (by rw [Submodule.ker_mkQ, w305033]))
      (Submodule.mkQ_surjective _)
  let ψ := (C.w548498 d).mkQ.baseChange B' ∘ₗ e.symm.toLinearMap
  have hψ : Function.Surjective ψ := by
    have h0 : Function.Surjective ((C.w548498 d).mkQ.baseChange B') := by
      rw [LinearMap.baseChange_eq_ltensor]
      exact LinearMap.lTensor_surjective B' (Submodule.mkQ_surjective _)
    exact h0.comp e.symm.surjective
  have w441061 : LinearMap.ker ψ = C'.w548498 d := by
    ext x
    rw [LinearMap.mem_ker, ← C'.w305033 d]
    refine (hex (e.symm x)).trans ⟨fun ⟨s, hs⟩ => ⟨e₁ s, ?_⟩, fun ⟨t, ht⟩ => ⟨e₁.symm t, ?_⟩⟩
    · rw [← hc, hs, LinearEquiv.apply_symm_apply]
    · apply e.injective
      rw [LinearEquiv.apply_symm_apply, hc, LinearEquiv.apply_symm_apply, ht]
  exact ⟨(Submodule.quotEquivOfEq _ _ w441061.symm).trans (ψ.quotKerEquivOfSurjective hψ)⟩

end w439130.w611278.v100749
