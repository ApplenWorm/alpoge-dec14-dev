import P.M20233

noncomputable section

namespace w403962.w897473

open Polynomial w357961 w439130 w439130.D

section
variable {K : Type} [Field K]

def w702063 (m j : K) : w387038 K →ₐ[K] w387038 K :=
  MvPolynomial.aeval ![MvPolynomial.C m * (MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1),
    MvPolynomial.C m * MvPolynomial.X 1]

def w407851 (m j : K) : w387038 K →ₐ[K] w387038 K :=
  MvPolynomial.aeval
    ![MvPolynomial.C m⁻¹ * (MvPolynomial.X 0 + MvPolynomial.C j * MvPolynomial.X 1),
      MvPolynomial.C m⁻¹ * MvPolynomial.X 1]

@[simp] theorem w755025 (m j : K) :
    w702063 m j (MvPolynomial.X 0) =
      MvPolynomial.C m * (MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1) := by
  simp [w702063]

@[simp] theorem w308712 (m j : K) :
    w702063 m j (MvPolynomial.X 1) = MvPolynomial.C m * MvPolynomial.X 1 := by
  simp [w702063]

@[simp] theorem w618988 (m j c : K) :
    w702063 m j (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [w702063]

def w768383 {m : K} (hm : m ≠ 0) (j : K) : w387038 K ≃ₐ[K] w387038 K :=
  AlgEquiv.ofAlgHom (w702063 m j) (w407851 m j)
    (by
      have h : MvPolynomial.C m * MvPolynomial.C m⁻¹ = (1 : w387038 K) := by
        rw [← map_mul, mul_inv_cancel₀ hm, map_one]
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp only [w407851, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
          AlgHom.coe_id, id_eq]
        simp only [Fin.zero_eta, Matrix.cons_val_zero, map_mul, map_add, w618988,
          w755025, w308712]
        linear_combination (MvPolynomial.X 0 : w387038 K) * h
      · simp only [w407851, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
          AlgHom.coe_id, id_eq]
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, w618988,
          w308712]
        linear_combination (MvPolynomial.X 1 : w387038 K) * h)
    (by
      have h : MvPolynomial.C m⁻¹ * MvPolynomial.C m = (1 : w387038 K) := by
        rw [← map_mul, inv_mul_cancel₀ hm, map_one]
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp only [AlgHom.coe_comp, Function.comp_apply, Fin.zero_eta, w755025,
          AlgHom.coe_id, id_eq]
        simp only [w407851, map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination (MvPolynomial.X 0 : w387038 K) * h
      · simp only [AlgHom.coe_comp, Function.comp_apply, Fin.mk_one, w308712,
          AlgHom.coe_id, id_eq]
        simp only [w407851, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_one, Matrix.cons_val_zero]
        linear_combination (MvPolynomial.X 1 : w387038 K) * h)

private theorem w507350 {m : K} (hm : m ≠ 0) (j : K) (p : w387038 K) :
    w768383 hm j p = w702063 m j p := rfl

private theorem w128048 (m j : K) (i : Fin 2) :
    (w702063 m j (MvPolynomial.X i)).IsHomogeneous 1 := by
  have hX : ∀ i : Fin 2, (MvPolynomial.X i : w387038 K).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X K
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, w755025, w308712]
  · exact ((hX 0).sub ((hX 1).C_mul j)).C_mul m
  · exact (hX 1).C_mul m

private theorem w272608 (m j : K) {p : w387038 K} {n : ℕ} (hp : p.IsHomogeneous n) :
    (w702063 m j p).IsHomogeneous n := by
  have h := hp.aeval _ fun i => by simpa [w702063] using w128048 m j i
  rwa [one_mul] at h

private theorem w993714 (m j : K) (p : w387038 K) :
    (w702063 m j p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [← p.sum_homogeneousComponent, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  exact (w272608 m j
    (MvPolynomial.homogeneousComponent_isHomogeneous i p)).totalDegree_le.trans
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

private theorem w168467 {L : Type} [Field L] (φ : K →+* L) (m j : K) :
    (MvPolynomial.map φ).comp (w702063 m j : w387038 K →+* w387038 K) =
      (w702063 (φ m) (φ j) : w387038 L →+* w387038 L).comp (MvPolynomial.map φ) := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
  · simp
  · fin_cases i <;> simp

private theorem w765799 (m j : K) (p : w387038 K) :
    MvPolynomial.pderiv 0 (w702063 m j p) =
        MvPolynomial.C m * w702063 m j (MvPolynomial.pderiv 0 p) ∧
      MvPolynomial.pderiv 1 (w702063 m j p) =
        MvPolynomial.C m * w702063 m j (MvPolynomial.pderiv 1 p) -
          MvPolynomial.C (m * j) * w702063 m j (MvPolynomial.pderiv 0 p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp.1, hp.2, hq.1, hq.2]
    constructor <;> ring
  | mul_X p i ih =>
    fin_cases i <;>
    · simp [Derivation.leibniz, ih.1, ih.2]
      constructor <;> ring

private theorem w654837 (G : (w387038 K)[X]) (α β m j : K) (lam : w387038 K) :
    w900527 (G.map (w702063 m j : w387038 K →+* w387038 K)) (m * (α + j * β)) (m * β)
             (MvPolynomial.C (m ^ 2) * w702063 m j lam) =
      C (MvPolynomial.C (m ^ 2)) * (w900527 G α β lam).map (w702063 m j : w387038 K →+* w387038 K) := by
  ext1 n
  simp only [w900527, coeff_add, coeff_C_mul, w315522, coeff_map, coeff_derivative, RingHom.coe_coe,
    (w765799 m j _).1, (w765799 m j _).2]
  simp only [map_mul, map_add, map_pow, w618988, map_natCast, map_one]
  ring

private theorem w723359 {R : Type} [CommRing R] {G H : R[X]} {u : R} (hu : IsUnit u)
    (h : R) :
    h ∣ Algebra.norm R (AdjoinRoot.mk G (C u * H)) ↔ h ∣ Algebra.norm R (AdjoinRoot.mk G H) := by
  rw [map_mul, AdjoinRoot.mk_C, map_mul]
  exact ((hu.map (AdjoinRoot.of G)).map (Algebra.norm R)).dvd_mul_left

theorem w393570 (m j : K) (x z : K) (p : w387038 K) :
    MvPolynomial.eval ![x, z] (w702063 m j p) =
      MvPolynomial.eval ![m * (x - j * z), m * z] p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i ih => fin_cases i <;> simp [ih]

theorem w160341 {G : (w387038 K)[X]} (hG : G.Monic) (m j : K) :
    v163401 (G.map (w702063 m j : w387038 K →+* w387038 K))
            (derivative (G.map (w702063 m j : w387038 K →+* w387038 K))) =
      w702063 m j (v163401 G (derivative G)) := by
  rw [derivative_map, v163401, v163401]
  exact (w403962.w662468 (w702063 m j : w387038 K →+* w387038 K) hG (derivative G)).symm

theorem w761238 {a N : ℕ} {G : (w387038 K)[X]} {α β : K} {lam : w387038 K}
    (hD : v999155 a N G α β lam) {m : K} (hm : m ≠ 0) (j : K) :
    v999155 a N (G.map (w702063 m j : w387038 K →+* w387038 K)) (m * (α + j * β)) (m * β)
      (MvPolynomial.C (m ^ 2) * w702063 m j lam) where
  a1 := hD.a1
  N2 := hD.N2
  form := ⟨hD.form.monic.map _, by rw [hD.form.monic.natDegree_map, hD.form.deg], fun i hi => by
    rw [coeff_map]
    exact w272608 m j (hD.form.hom i hi)⟩
  w605702 := (w272608 m j hD.w605702).C_mul _
  w403806 := by
    let ι := algebraMap K (AlgebraicClosure K)
    rw [Polynomial.map_map, w168467, ← Polynomial.map_map]
    exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv
      (w768383 ((map_ne_zero ι).2 hm) (ι j)).toRingEquiv).toMulEquiv).2 hD.w403806
  R := by
    intro h h1 h2
    let e := w768383 hm j
    have hu : IsUnit (MvPolynomial.C (m ^ 2) : w387038 K) := (pow_ne_zero 2 hm).isUnit.map _
    rw [w160341 hD.form.monic] at h1
    rw [w654837, v163401, w723359 hu,
      ← w403962.w662468 (w702063 m j : w387038 K →+* w387038 K) hD.form.monic] at h2
    have w456038 : e.symm h ∣ v163401 G (derivative G) := by
      have := map_dvd e.symm h1
      rwa [← w507350 hm j, AlgEquiv.symm_apply_apply] at this
    have w475049 : e.symm h ∣ v163401 G (w900527 G α β lam) := by
      have := map_dvd e.symm h2
      rwa [RingHom.coe_coe, ← w507350 hm j, AlgEquiv.symm_apply_apply] at this
    have w795580 : h.totalDegree ≤ (e.symm h).totalDegree := by
      simpa [e, ← w507350 hm j] using w993714 m j (e.symm h)
    have := hD.R _ w456038 w475049
    omega

theorem w233419 {a N : ℕ} {G : (w387038 K)[X]} (hG : w042895 a N G) (m j s t : K)
    (w268762 : 1 + j * t ≠ 0) :
    (G.map (w702063 m j : w387038 K →+* w387038 K)).eval₂ (MvPolynomial.eval ![1, t / (1 + j * t)])
        ((m / (1 + j * t)) ^ a * s) =
      (m / (1 + j * t)) ^ (a * N) * G.eval₂ (MvPolynomial.eval ![1, t]) s := by
  have hf : (MvPolynomial.eval ![1, t / (1 + j * t)]).comp (w702063 m j : w387038 K →+* w387038 K) =
      MvPolynomial.eval ![m / (1 + j * t) * 1, m / (1 + j * t) * t] := by
    refine RingHom.ext fun p => ?_
    rw [RingHom.comp_apply, RingHom.coe_coe, w393570]
    congr 2
    ext i
    fin_cases i
    · simp
      field_simp
      ring
    · simp
      field_simp
  rw [eval₂_map, hf, w112984 hG]

end

end w403962.w897473
