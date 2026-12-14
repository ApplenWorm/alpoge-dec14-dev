module
public import P.M17540
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Algebra.Module.LinearMap.Rat

@[expose] public section

namespace w439130.V.w052580

open Module

variable {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K]

private theorem w262692 (d : Derivation ℚ K K) (a : k) :
    d (algebraMap k K a) = 0 := by
  have hint : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  have hsep : (minpoly ℚ a).Separable := (minpoly.irreducible hint).separable
  have w432456 : Polynomial.aeval (algebraMap k K a) (minpoly ℚ a) = 0 := by
    rw [Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]
  have h := d.map_aeval (minpoly ℚ a) (algebraMap k K a)
  rw [w432456, map_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left (hsep.aeval_derivative_ne_zero w432456)

private noncomputable def w890036 (d : Derivation ℚ K K) : Derivation k K K :=
  Derivation.mk'
    { toFun := d
      map_add' := d.map_add
      map_smul' := fun c x => by
        rw [Algebra.smul_def, d.leibniz, w262692, smul_zero, add_zero,
          RingHom.id_apply, smul_eq_mul, Algebra.smul_def] }
    (fun a b => d.leibniz a b)

private theorem w783249 (d : Derivation ℚ K K) (x : K) :
    w890036 (k := k) d x = d x := rfl

private noncomputable def w169863 (d : Derivation k K K) : Derivation ℚ K K :=
  Derivation.mk' (d : K →ₗ[k] K).toAddMonoidHom.toRatLinearMap (fun a b => d.leibniz a b)

variable (k) in
private noncomputable def w596710 {n : ℕ} (w107538 : Fin n → Derivation ℚ K K) (j : Fin n) :
    Ω[K⁄k] →ₗ[K] K :=
  (w890036 (w107538 j)).liftKaehlerDifferential

private theorem w559504 {n : ℕ} (w107538 : Fin n → Derivation ℚ K K) (j : Fin n) (z : K) :
    w596710 k w107538 j (KaehlerDifferential.D k K z) = w107538 j z := by
  simp [w596710, w783249]

private theorem w434216 {n : ℕ} (w107538 : Basis (Fin n) K (Derivation ℚ K K))
    (φ : Dual K (Ω[K⁄k])) : φ = ∑ j, w107538.repr
      (w169863 (φ.compDer (KaehlerDifferential.D k K))) j • w596710 k w107538 j := by
  apply Derivation.liftKaehlerDifferential_unique
  ext z
  set d := w169863 (φ.compDer (KaehlerDifferential.D k K))
  have h : d z = ∑ j, w107538.repr d j * w107538 j z := by
    calc d z = (∑ j, w107538.repr d j • w107538 j) z := by rw [w107538.sum_repr]
      _ = ∑ j, w107538.repr d j * w107538 j z := by
        rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
        simp
  show φ (KaehlerDifferential.D k K z) =
    (∑ j, w107538.repr d j • w596710 k w107538 j) (KaehlerDifferential.D k K z)
  rw [LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, w559504, smul_eq_mul]
  exact h

private theorem w100731 {n : ℕ} (w107538 : Basis (Fin n) K (Derivation ℚ K K)) :
    LinearIndependent K (w596710 k w107538) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hd : ∑ j, g j • w107538 j = 0 := by
    ext z
    have := LinearMap.congr_fun hg (KaehlerDifferential.D k K z)
    simpa [w559504] using this
  exact Fintype.linearIndependent_iff.mp w107538.linearIndependent g hd

variable (k) in
private noncomputable def w112543 {n : ℕ} (w107538 : Fin n → Derivation ℚ K K) :
    Ω[K⁄k] →ₗ[K] (Fin n → K) :=
  LinearMap.pi (w596710 k w107538)

private theorem w726388 {n : ℕ} (w107538 : Fin n → Derivation ℚ K K) (z : K) :
    w112543 k w107538 (KaehlerDifferential.D k K z) = fun j => w107538 j z := by
  ext j
  simp [w112543, w559504]

private theorem w492994 {n : ℕ} (w107538 : Basis (Fin n) K (Derivation ℚ K K)) :
    Function.Injective (w112543 k w107538) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  refine (forall_dual_apply_eq_zero_iff K w).mp fun φ => ?_
  rw [w434216 w107538 φ]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun j _ => ?_
  have := congr_fun hw j
  simp only [w112543, LinearMap.pi_apply, Pi.zero_apply] at this
  rw [this, mul_zero]

private theorem w347166 {n : ℕ} (w107538 : Basis (Fin n) K (Derivation ℚ K K)) :
    Function.Bijective (w112543 k w107538) := by
  have hinj := w492994 (k := k) w107538
  have : FiniteDimensional K (Ω[K⁄k]) := Module.Finite.of_injective _ hinj
  have hle : finrank K (Ω[K⁄k]) ≤ n := by
    simpa using LinearMap.finrank_le_finrank_of_injective hinj
  have w112245 : n ≤ finrank K (Ω[K⁄k]) := by
    have := (w100731 (k := k) w107538).fintype_card_le_finrank
    rwa [Fintype.card_fin, Subspace.dual_finrank_eq] at this
  refine ⟨hinj, ?_⟩
  rwa [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
  simp only [finrank_fin_fun]
  omega

variable (k) in
private noncomputable def w847993 {n : ℕ} (w107538 : Fin n → Derivation ℚ K K) :
    ⋀[K]^n (Ω[K⁄k]) →ₗ[K] K :=
  exteriorPower.alternatingMapLinearEquiv (Matrix.detRowAlternating.compLinearMap (w112543 k w107538))

private theorem w146622 {n : ℕ} (w107538 : Fin n → Derivation ℚ K K) (z : Fin n → K) :
    w847993 k w107538 (w172914 k n z) = (Matrix.of fun i j => w107538 j (z i)).det := by
  rw [w847993, w172914, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    AlternatingMap.compLinearMap_apply]
  simp only [w726388]
  rfl

private theorem w092917 {n : ℕ} (w107538 : Basis (Fin n) K (Derivation ℚ K K)) :
    Function.Bijective (w847993 k w107538) := by
  obtain ⟨hinj, hsurj⟩ := w347166 (k := k) w107538
  have : FiniteDimensional K (Ω[K⁄k]) := Module.Finite.of_injective _ hinj
  let e := LinearEquiv.ofBijective (w112543 k w107538) ⟨hinj, hsurj⟩
  have hrank : finrank K (Ω[K⁄k]) = n := by simpa using e.finrank_eq
  have w313712 : w847993 k w107538 (exteriorPower.ιMulti K n fun i => e.symm (Pi.single i 1)) = 1 := by
    rw [w847993, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
      AlternatingMap.compLinearMap_apply]
    have : (fun i => w112543 k w107538 (e.symm (Pi.single i 1))) = (1 : Matrix (Fin n) (Fin n) K) := by
      ext i j
      change e (e.symm (Pi.single i 1)) j = _
      rw [e.apply_symm_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.one_apply_ne hij, Ne.symm hij]
    rw [this]
    exact Matrix.det_one
  have hs : Function.Surjective (w847993 k w107538) := fun y =>
    ⟨y • exteriorPower.ιMulti K n fun i => e.symm (Pi.single i 1), by
      rw [map_smul, w313712, smul_eq_mul, mul_one]⟩
  refine ⟨?_, hs⟩
  rwa [LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
  rw [exteriorPower.finrank_eq, hrank, Nat.choose_self, finrank_self]

theorem w665327 : w892421 := by
  intro k K _ _ _ _ _ n m w107538
  let φ := LinearEquiv.ofBijective (w847993 k w107538) (w092917 w107538)
  let ev : w187923 k K n m ≃ₗ[K] K :=
    (PiTensorProduct.congr fun _ => φ).trans
      (PiTensorProduct.constantBaseRingEquiv (Fin m) K).toLinearEquiv
  refine ⟨ev.toLinearMap, ev.injective, fun z => ?_⟩
  simp only [ev, LinearEquiv.coe_coe, LinearEquiv.trans_apply, PiTensorProduct.congr_tprod,
    AlgEquiv.toLinearEquiv_apply, PiTensorProduct.constantBaseRingEquiv_tprod]
  exact Finset.prod_congr rfl fun e _ => w146622 w107538 (z e)

end w439130.V.w052580
