module
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

@[expose] public section

open MvPolynomial

namespace w729997

private theorem w669193 {P L B C : Type*} [CommRing P] [CommRing L]
    [CommRing B] [Ring C] {g : P →+* L} (hg : g.FormallyUnramified) {w652736 ψ₁ : L →+* B}
    (h : w652736.comp g = ψ₁.comp g) (f : B →+* C) (hf : IsNilpotent (RingHom.ker f))
    (H : f.comp w652736 = f.comp ψ₁) : w652736 = ψ₁ := by
  let := g.toAlgebra
  let := (w652736.comp g).toAlgebra
  have : Algebra.FormallyUnramified P L := hg
  let φ₀ : L →ₐ[P] B := { w652736 with commutes' := fun _ ↦ rfl }
  let φ₁ : L →ₐ[P] B := { ψ₁ with commutes' := fun p ↦ (RingHom.congr_fun h p).symm }
  have e := Algebra.FormallyUnramified.ext' f hf φ₀ φ₁ fun x ↦ RingHom.congr_fun H x
  exact RingHom.ext fun x ↦ AlgHom.congr_fun e x

private theorem w545151 (K : Type*) [CommRing K] :
    IsNilpotent (RingHom.ker (TrivSqZeroExt.fstHom K K K).toRingHom) := by
  refine ⟨2, ?_⟩
  rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff]
  refine Ideal.mul_le.mpr fun x hx y hy ↦ ?_
  rw [RingHom.mem_ker] at hx hy
  rw [Ideal.mem_bot]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, TrivSqZeroExt.fstHom_apply] at hx hy
  ext <;> simp [TrivSqZeroExt.snd_mul, hx, hy]

variable {A V : Type*} [CommRing A] [Fintype V] [DecidableEq V]

omit [Fintype V] in
private theorem w402731 (I : Ideal (MvPolynomial V A))
    (s : Set (MvPolynomial V A)) (hs : Ideal.span s = I) (b : Finset V) (t : MvPolynomial V A)
    (h : (aeval (fun v : {v // v ∉ b} ↦
      algebraMap (MvPolynomial V A ⧸ I) (Localization.Away (Ideal.Quotient.mk I t))
        (Ideal.Quotient.mk I (X v))) :
      MvPolynomial {v // v ∉ b} A →ₐ[A] Localization.Away (Ideal.Quotient.mk I t)).toRingHom.FormallyUnramified)
    (q : Ideal (MvPolynomial V A)) [q.IsPrime] (hq : I ≤ q) (ht : t ∉ q)
    (v : b → q.ResidueField)
    (w573381 : ∀ G ∈ s, ∑ j : b, v j * algebraMap _ q.ResidueField (pderiv (j : V) G) = 0) :
    v = 0 := by
  set π := algebraMap (MvPolynomial V A) q.ResidueField
  let w : V → q.ResidueField := fun x ↦ ∑ j : b, v j * π (pderiv (j : V) (X x))
  have hw : ∀ x, w x = if hx : x ∈ b then v ⟨x, hx⟩ else 0 := by
    intro x
    simp only [w]
    split_ifs with hx
    · rw [Finset.sum_eq_single ⟨x, hx⟩]
      · simp
      · intro j _ hj
        rw [pderiv_X_of_ne fun e ↦ hj (Subtype.ext e.symm), map_zero, mul_zero]
      · simp
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [pderiv_X_of_ne fun e ↦ hx (by rw [e]; exact j.2), map_zero, mul_zero]
  let χ : MvPolynomial V A →+* DualNumber q.ResidueField :=
    eval₂Hom ((TrivSqZeroExt.inlHom q.ResidueField q.ResidueField).comp (π.comp C))
      fun x ↦ TrivSqZeroExt.inl (π (X x)) + TrivSqZeroExt.inr (w x)
  have hχ : ∀ G, χ G = TrivSqZeroExt.inl (π G) +
      TrivSqZeroExt.inr (∑ j : b, v j * π (pderiv (j : V) G)) := by
    intro G
    induction G using MvPolynomial.induction_on with
    | C a => simp [χ]
    | add p r hp hr =>
      rw [map_add, hp, hr]
      ext <;> simp [Finset.sum_add_distrib, mul_add]
    | mul_X p x hp =>
      rw [map_mul, hp]
      simp only [χ, eval₂Hom_X']
      ext
      · simp
      · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
          TrivSqZeroExt.snd_inr, Derivation.leibniz, smul_eq_mul, map_add, map_mul, w,
          MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, add_zero, zero_add]
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hπ : ∀ G ∈ I, π G = 0 := fun G hG ↦ Ideal.algebraMap_residueField_eq_zero.mpr (hq hG)
  have w277272 : ∀ G ∈ I, χ G = 0 := by
    intro G hG
    have hle : Ideal.span s ≤ RingHom.ker χ := Ideal.span_le.mpr fun G hG ↦ by
      have w669937 : G ∈ I := by rw [← hs]; exact Ideal.subset_span hG
      rw [SetLike.mem_coe, RingHom.mem_ker, hχ, w573381 G hG, hπ G w669937]
      simp
    exact hle (hs ▸ hG)
  let χ₀ : MvPolynomial V A →+* DualNumber q.ResidueField := (TrivSqZeroExt.inlHom q.ResidueField q.ResidueField).comp π
  have w192595 : ∀ G ∈ I, χ₀ G = 0 := fun G hG ↦ by simp [χ₀, hπ G hG]
  have w628411 : π t ≠ 0 := fun e ↦ ht (Ideal.algebraMap_residueField_eq_zero.mp e)
  have hu : IsUnit (Ideal.Quotient.lift I χ w277272 (Ideal.Quotient.mk I t)) := by
    rw [Ideal.Quotient.lift_mk, TrivSqZeroExt.isUnit_iff_isUnit_fst, hχ]
    simpa using w628411
  have w407711 : IsUnit (Ideal.Quotient.lift I χ₀ w192595 (Ideal.Quotient.mk I t)) := by
    rw [Ideal.Quotient.lift_mk, TrivSqZeroExt.isUnit_iff_isUnit_fst]
    simpa [χ₀] using w628411
  let L := Localization.Away (Ideal.Quotient.mk I t)
  let ψ : L →+* DualNumber q.ResidueField := IsLocalization.Away.lift (Ideal.Quotient.mk I t) hu
  let w652736 : L →+* DualNumber q.ResidueField := IsLocalization.Away.lift (Ideal.Quotient.mk I t) w407711
  have hψ : ∀ G, ψ (algebraMap _ L (Ideal.Quotient.mk I G)) = χ G := fun G ↦ by
    simp [ψ, IsLocalization.Away.lift_eq]
  have w807459 : ∀ G, w652736 (algebraMap _ L (Ideal.Quotient.mk I G)) = χ₀ G := fun G ↦ by
    simp [w652736, IsLocalization.Away.lift_eq]
  have e := w669193 h (w652736 := w652736) (ψ₁ := ψ) ?_
    (TrivSqZeroExt.fstHom q.ResidueField q.ResidueField q.ResidueField).toRingHom (w545151 _) ?_
  · funext j
    have := congrArg TrivSqZeroExt.snd
      ((w807459 (X (j : V))).symm.trans ((RingHom.congr_fun e _).trans (hψ (X (j : V)))))
    have w192477 := hw j
    simp only [j.2, ↓reduceDIte] at w192477
    simp only [χ, χ₀, eval₂Hom_X', RingHom.comp_apply, TrivSqZeroExt.inlHom_apply,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inr, zero_add, w192477] at this
    simpa using this.symm
  · refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun i ↦ ?_)
    · have hr : algebraMap A L r = algebraMap _ L (Ideal.Quotient.mk I (C r)) := by
        rw [IsScalarTower.algebraMap_apply A (MvPolynomial V A ⧸ I) L,
          ← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq]
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
      rw [hr, hψ, w807459, hχ]
      simp [χ₀]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
      rw [hψ, w807459]
      have hwi := hw i
      simp only [i.2, ↓reduceDIte] at hwi
      simp only [χ, χ₀, eval₂Hom_X', RingHom.comp_apply, TrivSqZeroExt.inlHom_apply, hwi,
        TrivSqZeroExt.inr_zero, add_zero]
  · refine IsLocalization.ringHom_ext (Submonoid.powers (Ideal.Quotient.mk I t)) ?_
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun G ↦ ?_)
    simp only [RingHom.comp_apply]
    rw [hψ, w807459, hχ]
    simp [χ₀]

theorem w764354 (I : Ideal (MvPolynomial V A)) (s : Set (MvPolynomial V A))
    (hs : Ideal.span s = I) (b : Finset V) (t : MvPolynomial V A)
    (h : (aeval (fun v : {v // v ∉ b} ↦
      algebraMap (MvPolynomial V A ⧸ I) (Localization.Away (Ideal.Quotient.mk I t))
        (Ideal.Quotient.mk I (X v))) :
      MvPolynomial {v // v ∉ b} A →ₐ[A] Localization.Away (Ideal.Quotient.mk I t)).toRingHom.FormallyUnramified)
    (q : Ideal (MvPolynomial V A)) [q.IsPrime] (hq : I ≤ q) (ht : t ∉ q) :
    ∃ eqn : b → MvPolynomial V A, (∀ i, eqn i ∈ s) ∧
      (Matrix.of fun i j : b ↦ pderiv (j : V) (eqn i)).det ∉ q := by
  set π := algebraMap (MvPolynomial V A) q.ResidueField
  let u : MvPolynomial V A → b → q.ResidueField := fun G j ↦ π (pderiv (j : V) G)
  have w477261 : Submodule.span q.ResidueField (u '' s) = ⊤ := by
    by_contra w713276
    obtain ⟨f, hf, hf'⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr w713276) inferInstance
    apply hf
    have w573381 := w402731 I s hs b t h q hq ht
      (fun j ↦ f (fun k ↦ if j = k then 1 else 0)) fun G hG ↦ by
        have hmem : f (u G) ∈ (Submodule.span q.ResidueField (u '' s)).map f :=
          Submodule.mem_map_of_mem (Submodule.subset_span ⟨G, hG, rfl⟩)
        rw [hf', Submodule.mem_bot, LinearMap.pi_apply_eq_sum_univ] at hmem
        simpa [u, smul_eq_mul, mul_comm] using hmem
    refine (Pi.basisFun q.ResidueField b).ext fun j ↦ ?_
    have hj := congr_fun w573381 j
    simp only [Pi.zero_apply] at hj
    rw [Pi.basisFun_apply, LinearMap.zero_apply, ← hj]
    congr 1
    ext k
    simp [Pi.single_apply, eq_comm]
  obtain ⟨T, hTs, w286841, w634191⟩ := exists_linearIndependent q.ResidueField (u '' s)
  let B := Module.Basis.mk w634191 (by rw [Subtype.range_coe, w286841, w477261])
  let e := (Pi.basisFun q.ResidueField b).indexEquiv B
  have hpre : ∀ i : b, ∃ G ∈ s, u G = (e i : b → q.ResidueField) := fun i ↦ hTs (e i).2
  choose eqn w572590 hu using hpre
  refine ⟨eqn, w572590, fun w557112 ↦ ?_⟩
  have hli : LinearIndependent q.ResidueField (π.mapMatrix (Matrix.of fun i j : b ↦ pderiv (j : V) (eqn i))).row := by
    have w908846 : (π.mapMatrix (Matrix.of fun i j : b ↦ pderiv (j : V) (eqn i))).row =
        (↑) ∘ e := funext fun i ↦ hu i
    rw [w908846]
    exact w634191.comp e e.injective
  have hunit : IsUnit (π (Matrix.of fun i j : b ↦ pderiv (j : V) (eqn i)).det) := by
    rw [RingHom.map_det]
    exact (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hli)
  exact hunit.ne_zero (Ideal.algebraMap_residueField_eq_zero.mpr w557112)

end w729997
