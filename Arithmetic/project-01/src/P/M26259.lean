import Mathlib

set_option autoImplicit false

namespace w675311.w653546
open Polynomial

variable {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L] (B : Subalgebra k L) [IsFractionRing B L]

theorem fin (fg : B.FG) : Module.Finite B (integralClosure B L) := by
  have : Algebra.FiniteType k B := (Subalgebra.fg_iff_finiteType B).1 fg
  obtain ⟨s, g, inj, w379032⟩ := exists_finite_inj_algHom_of_fg k B
  let _ := g.toRingHom.toAlgebra
  let _ := ((algebraMap B L).comp g.toRingHom).toAlgebra
  have : IsScalarTower (MvPolynomial (Fin s) k) B L := .of_algebraMap_eq fun _ => rfl
  have : Module.Finite (MvPolynomial (Fin s) k) B := w379032
  have : FaithfulSMul (MvPolynomial (Fin s) k) L :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (Subtype.val_injective.comp inj)
  let _ := FractionRing.liftAlgebra (MvPolynomial (Fin s) k) L
  have : FaithfulSMul (MvPolynomial (Fin s) k) B := (faithfulSMul_iff_algebraMap_injective _ _).2 inj
  have : Module.Finite (FractionRing (MvPolynomial (Fin s) k)) L :=
    .of_isLocalization (MvPolynomial (Fin s) k) B (nonZeroDivisors (MvPolynomial (Fin s) k))
  have h := IsIntegralClosure.finite (MvPolynomial (Fin s) k) (FractionRing (MvPolynomial (Fin s) k)) L
    (integralClosure (MvPolynomial (Fin s) k) L)
  have h' : (Subalgebra.toSubmodule (integralClosure (MvPolynomial (Fin s) k) L)).FG := Module.Finite.iff_fg.1 h
  have e : Subalgebra.toSubmodule (integralClosure (MvPolynomial (Fin s) k) L) =
      (Subalgebra.toSubmodule (integralClosure B L)).restrictScalars (MvPolynomial (Fin s) k) :=
    Submodule.ext fun z => ⟨fun hz => IsIntegral.tower_top (A := B) hz, fun hz => isIntegral_trans (A := B) z hz⟩
  rw [e] at h'
  exact (Module.Finite.iff_fg (N := Subalgebra.toSubmodule (integralClosure B L))).2 (.of_restrictScalars _ h')

theorem v480059 {R : Type} [CommRing R] (δ : Derivation ℤ R R) (u : R) (n : ℕ) (a : R) :
    u ∣ δ^[n] (a * u ^ n) - n.factorial * a * δ u ^ n := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have e : δ (a * u ^ (n + 1)) = (δ a * u + (n + 1) * a * δ u) * u ^ n := by
      simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
      push_cast
      ring
    rw [Function.iterate_succ_apply, e]
    convert (ih (δ a * u + (n + 1) * a * δ u)).add (dvd_mul_right u (n.factorial * δ a * δ u ^ n)) using 1
    rw [Nat.factorial_succ]
    push_cast
    ring

theorem w642987 (fg : B.FG) (w379032 : Module.Finite B (integralClosure B L)) (D : Derivation k L L) (hD : ∀ x ∈ B, D x ∈ B)
    (x : L) (hx : IsIntegral B x) : IsIntegral B (D x) := by
  have : Algebra.FiniteType k B := (Subalgebra.fg_iff_finiteType B).1 fg
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have w807285 : (Subalgebra.toSubmodule (integralClosure B L)).FG := Module.Finite.iff_fg.1 w379032
  obtain ⟨c, c0, hc⟩ := FractionalIdeal.isFractional_of_fg (S := nonZeroDivisors B) w807285
  let _ : Differential L := ⟨D.restrictScalars ℤ⟩
  have co : ∀ (n : ℕ) (p : L[X]), (∀ i, p.coeff i ∈ B) → ∀ i, ((Differential.mapCoeffs (A := L))^[n] p).coeff i ∈ B := fun n => by
    induction n with
    | zero => exact fun p h => h
    | succ n ih => exact fun p h => ih _ fun i => by rw [Differential.coeff_mapCoeffs]; exact hD _ (h i)
  have key : ∀ n : ℕ, (c : L) * D x ^ n ∈ integralClosure B L := fun n => by
    obtain ⟨q, hq⟩ := v480059 (Differential.mapCoeffs (A := L)) (C x - X) n (C (c : L))
    have h1 := co n (C (c : L) * (C x - X) ^ n) fun i => by
      have e : (C x - X) ^ n = ((C (⟨x, hx⟩ : integralClosure B L) - X) ^ n).map (algebraMap _ L) := by
        rw [Polynomial.map_pow, Polynomial.map_sub, map_C, map_X]
        rfl
      rw [coeff_C_mul, e, coeff_map]
      obtain ⟨b, hb⟩ := hc _ (((C (⟨x, hx⟩ : integralClosure B L) - X) ^ n).coeff i).2
      have := b.2
      rw [show (b : L) = _ from hb] at this
      exact this
    generalize (Differential.mapCoeffs (A := L))^[n] (C (c : L) * (C x - X) ^ n) = p at hq h1
    have h2 : p.eval x ∈ integralClosure B L := by
      rw [eval_eq_sum_range]
      exact Subalgebra.sum_mem _ fun i _ => mul_mem ((integralClosure B L).algebraMap_mem ⟨_, h1 i⟩) (pow_mem hx _)
    have e : Differential.mapCoeffs (A := L) (C x - X) = C (D x) := by
      rw [map_sub, Differential.mapCoeffs_C, Differential.mapCoeffs_X, sub_zero]
      rfl
    have h3 := congrArg (eval x) (show p - (n.factorial : L[X]) * C (c : L) * C (D x) ^ n = (C x - X) * q by rw [← e]; exact hq)
    simp only [eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_natCast, sub_self, zero_mul, sub_eq_zero] at h3
    have h4 := mul_mem ((integralClosure B L).algebraMap_mem (algebraMap k B (n.factorial : k)⁻¹)) h2
    rw [h3, ← IsScalarTower.algebraMap_apply, ← map_natCast (algebraMap k L), mul_assoc, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero), map_one, one_mul] at h4
    exact h4
  let N : Submodule B L := ⨅ n : ℕ, (Subalgebra.toSubmodule (integralClosure B L)).comap (LinearMap.mulRight B (D x ^ n))
  have mem : ∀ z, z ∈ N ↔ ∀ n : ℕ, z * D x ^ n ∈ integralClosure B L := fun z => Submodule.mem_iInf _
  refine isIntegral_of_smul_mem_submodule N ((Submodule.ne_bot_iff N).2 ⟨c, (mem _).2 key,
    fun w => nonZeroDivisors.ne_zero c0 (Subtype.ext w)⟩) (w807285.of_le fun z hz => ?_) _ fun z hz => (mem _).2 fun n => ?_
  · simpa using (mem z).1 hz 0
  · rw [smul_eq_mul, mul_comm (D x), mul_assoc, ← pow_succ']
    exact (mem z).1 hz _

omit [CharZero k] [IsFractionRing B L] in
theorem v807956 (D : Derivation k L L) (hD : ∀ x, IsIntegral B x → IsIntegral B (D x)) (O : ValuationSubring L)
    (h : ∀ z, z ∈ O ↔ ∃ u v : integralClosure B L, O.valuation (algebraMap _ L v) = 1 ∧ z * algebraMap _ L v = algebraMap _ L u) :
    (∀ c : k, algebraMap k L c ∈ O) ∧ ∀ z ∈ O, D z ∈ O := by
  refine ⟨fun c => (h _).2 ⟨algebraMap B _ (algebraMap k B c), 1, by simp, by rw [map_one, mul_one]; rfl⟩, fun z hz => ?_⟩
  obtain ⟨u, v, h1, h2⟩ := (h z).1 hz
  refine (h _).2 ⟨v * ⟨_, hD u u.2⟩ - u * ⟨_, hD v v.2⟩, v * v, by rw [map_mul, map_mul, h1, mul_one], ?_⟩
  have h3 : z * (v : L) = u := h2
  have h4 := congrArg D h3
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h4
  show D z * ((v : L) * v) = v * D u - u * D v
  rw [← h4, ← h3]
  ring

omit [CharZero k] in
theorem w499379 (fg : B.FG) (w379032 : Module.Finite B (integralClosure B L)) (g : L)
    (h : IsNoetherianRing (integralClosure B L) → IsIntegrallyClosed (integralClosure B L) →
      IsFractionRing (integralClosure B L) L → g ∈ (algebraMap (integralClosure B L) L).range) : IsIntegral B g := by
  have : Algebra.FiniteType k B := (Subalgebra.fg_iff_finiteType B).1 fg
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  obtain ⟨u, rfl⟩ := h (Algebra.FiniteType.isNoetherianRing B _) (integralClosure.isIntegrallyClosedOfFiniteExtension L)
    (integralClosure.isFractionRing_of_finite_extension L L)
  exact u.2

end w675311.w653546
