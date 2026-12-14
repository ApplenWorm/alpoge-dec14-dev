module
public import P.M15964

@[expose] public section

noncomputable section

namespace w439130.w611278.v100749

open MvPolynomial TensorProduct w768258

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable {ι B : Type u} [CommRing B]

private theorem w318750 (p : MvPolynomial ι B) (n : ℕ) :
    (DirectSum.decompose (homogeneousSubmodule ι B) p n : MvPolynomial ι B) =
      homogeneousComponent n p :=
  decomposition.decompose'_apply p n

private theorem w216889 {p : MvPolynomial ι B} {n : ℕ}
    (hp : p.IsHomogeneous n) (q : MvPolynomial ι B) (m : ℕ) :
    homogeneousComponent m (p * q) = if n ≤ m then p * homogeneousComponent (m - n) q else 0 := by
  have h := DirectSum.coe_decompose_mul_of_left_mem (homogeneousSubmodule ι B) (b := q) m
    ((mem_homogeneousSubmodule n p).2 hp)
  simpa only [w318750] using h

private def w860592 {κ : Type*} (t : κ → ℤ) (d : ℤ) (u : κ → MvPolynomial ι B) :
    κ → MvPolynomial ι B :=
  fun l => if 0 ≤ d - t l then homogeneousComponent (d - t l).toNat (u l) else 0

namespace w768258

variable (C : w768258 ι B)

private theorem w069060 (j : ℕ) (d : ℤ)
    (u : Fin (C.rank j) → MvPolynomial ι B) :
    w860592 (C.twist j) d u ∈ C.w189907 j d := by
  refine Submodule.mem_pi.2 fun l _ => ?_
  simp only [w860592]
  split_ifs
  · exact homogeneousComponent_mem _ _
  · exact Submodule.zero_mem _

private theorem w479471 {j : ℕ} {d : ℤ} {v : Fin (C.rank j) → MvPolynomial ι B}
    (w573381 : v ∈ C.w189907 j d) (u : Fin (C.rank (j + 1)) → MvPolynomial ι B)
    (hu : (C.diff j).mulVec u = v) : (C.diff j).mulVec (w860592 (C.twist (j + 1)) d u) = v := by
  ext k : 1
  have w182117 := Submodule.mem_pi.1 w573381 k (Set.mem_univ _)
  subst hu
  by_cases hk : 0 ≤ d - C.twist j k
  · simp only [hk, ↓reduceIte, mem_homogeneousSubmodule] at w182117
    rw [← homogeneousComponent_eq_self w182117]
    simp only [Matrix.mulVec, dotProduct, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hD : C.diff j k l = 0
    · simp [hD]
    obtain ⟨n, hn, hh⟩ := C.homogeneous j k l hD
    rw [w216889 hh, w860592]
    split_ifs with hl hnm hnm
    · rw [show (d - C.twist (j + 1) l).toNat = (d - C.twist j k).toNat - n by omega]
    · omega
    · omega
    · rw [mul_zero]
  · simp only [hk, ↓reduceIte, Submodule.mem_bot] at w182117
    rw [w182117]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hD : C.diff j k l = 0
    · simp [hD]
    obtain ⟨n, hn, -⟩ := C.homogeneous j k l hD
    simp only [w860592, show ¬0 ≤ d - C.twist (j + 1) l by omega, ↓reduceIte, mul_zero]

variable [Fintype ι]

private def w898722 (h : w452573.{u}) (j : ℕ) (d : ℤ) :
    C.w189907 (j + 1) d →ₗ[B] C.w189907 j d :=
  LinearMap.codRestrict _
    ((Matrix.mulVecLin (C.diff j)).restrictScalars B ∘ₗ (C.w189907 (j + 1) d).subtype)
    fun v => (h ι B C j).1 d v v.2

private theorem w543403 (h : w452573.{u}) (j : ℕ) (d : ℤ) (v : C.w189907 (j + 1) d) :
    (C.w898722 h j d v : Fin (C.rank j) → MvPolynomial ι B) = (C.diff j).mulVec v :=
  rfl

private theorem w305033 (h : w452573.{u}) {j : ℕ} {d₀ d : ℤ}
    (hC : C.w219418 j d₀) (hd : d₀ ≤ d) : LinearMap.range (C.w898722 h (j + 1) d) =
      LinearMap.ker (C.w898722 h j d) := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    refine Subtype.ext ?_
    simp [w543403, Matrix.mulVec_mulVec, C.diff_mul_diff]
  · intro w573381
    have w961853 : (C.diff j).mulVec v = 0 := congrArg Subtype.val w573381
    obtain ⟨w, hw, hwv⟩ := ((h ι B C j).2 d₀).1 hC d hd v v.2 w961853
    exact ⟨⟨w, hw⟩, Subtype.ext hwv⟩

private theorem w808345 (h : w452573.{u}) (d : ℤ) :
    LinearMap.range (C.w898722 h 0 d) =
      (LinearMap.range ((Matrix.mulVecLin (C.diff 0)).restrictScalars B)).comap
        (C.w189907 0 d).subtype := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w, rfl⟩
  · rintro ⟨w, hw⟩
    exact ⟨⟨_, C.w069060 1 d w⟩, Subtype.ext (C.w479471 v.2 w hw)⟩

end w768258

theorem w747496 : w968203.{u} := by
  intro w559697 hbc hmul w424931 ι B B' _ _ _ _ C d₀ k w886878 w947021 j hj d hd v w573381 w961853
  choose e he using fun i => hbc ι B B' C i d
  have hfl : ∀ i, Module.Flat B (C.w189907 i d) := fun i =>
    have := (w559697 ι B C i d).1
    inferInstance
  have hex : ∀ i < k, LinearMap.range (C.w898722 hmul (i + 1) d) =
      LinearMap.ker (C.w898722 hmul i d) := fun i hi => C.w305033 hmul (w886878 i hi) hd
  have w974735 : ∀ i < k, Module.Flat B (C.w189907 i d ⧸ LinearMap.range (C.w898722 hmul i d)) →
      Module.Flat B (C.w189907 (i + 1) d ⧸ LinearMap.range (C.w898722 hmul (i + 1) d)) ∧
        LinearMap.range ((C.w898722 hmul (i + 1) d).baseChange B') =
          LinearMap.ker ((C.w898722 hmul i d).baseChange B') := fun i hi hM =>
    have := hfl (i + 1)
    have := hfl i
    have h := w424931 B _ _ _ _ _ (hex i hi) inferInstance inferInstance hM
    ⟨h.1, h.2 B'⟩
  have w331115 : ∀ i ≤ k,
      Module.Flat B (C.w189907 i d ⧸ LinearMap.range (C.w898722 hmul i d)) := by
    intro i hi
    induction i with
    | zero =>
      have := w947021 d hd
      exact Module.Flat.of_linearEquiv (Submodule.quotEquivOfEq _ _ (C.w808345 hmul d))
    | succ i ih => exact (w974735 i (by omega) (ih (by omega))).1
  have hcomm : ∀ i, (e i).toLinearMap ∘ₗ (C.w898722 hmul i d).baseChange B' =
      (C.v288993 (algebraMap B B')).w898722 hmul i d ∘ₗ (e (i + 1)).toLinearMap := by
    intro i
    refine TensorProduct.AlgebraTensorModule.ext fun a x => ?_
    rw [← mul_one a, ← smul_eq_mul, ← smul_tmul', map_smul, map_smul]
    refine congrArg _ (Subtype.ext (funext fun (l : Fin (C.rank i)) => ?_))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.baseChange_tmul]
    rw [he, w768258.w543403, w768258.w543403, RingHom.map_mulVec]
    congr 1
    exact funext fun l => (he (i + 1) x l).symm
  have ht :
      (e (j + 1)).symm ⟨v, w573381⟩ ∈ LinearMap.ker ((C.w898722 hmul j d).baseChange B') := by
    rw [LinearMap.mem_ker, ← (e j).map_eq_zero_iff]
    have := LinearMap.congr_fun (hcomm j) ((e (j + 1)).symm ⟨v, w573381⟩)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this
    rw [this, LinearEquiv.apply_symm_apply]
    exact Subtype.ext w961853
  rw [← (w974735 j hj (w331115 j hj.le)).2] at ht
  obtain ⟨s, hs⟩ := ht
  refine ⟨(e (j + 2) s).1, ?_⟩
  have := congrArg Subtype.val (LinearMap.congr_fun (hcomm (j + 1)) s)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hs, LinearEquiv.apply_symm_apply,
    w768258.w543403] at this
  exact this.symm

end w439130.w611278.v100749
