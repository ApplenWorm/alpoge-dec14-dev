import Mathlib
set_option autoImplicit false

namespace w341306.w276189
open Polynomial
theorem ring {κ : Type} [Field κ] (O : ValuationSubring κ) (τ : κ ≃+* κ) {a : κ} (ha : τ a = a) (h : ∀ x ∈ O, O.valuation (τ x - x) < 1) :
    ∃ (w848696 : ValuationSubring (RatFunc κ)) (σ : RatFunc κ ≃+* RatFunc κ), (∀ p : κ[X], σ (algebraMap _ _ p) = algebraMap κ[X] _ (p.map (τ : κ →+* κ))) ∧ (∀ f ∈ w848696, w848696.valuation (σ f - f) < 1) ∧
      ∀ p q : κ[X], q.eval a ≠ 0 → p.eval a / q.eval a ∈ O → algebraMap κ[X] (RatFunc κ) p / algebraMap κ[X] _ q ∈ w848696 := by
  let S : Subring (RatFunc κ) :=
    { carrier := {f | ∃ p q : κ[X], q.eval a = 1 ∧ p.eval a ∈ O ∧ f * algebraMap κ[X] _ q = algebraMap κ[X] _ p}
      mul_mem' := fun ⟨p, q, u, v, w⟩ ⟨p', q', u', v', w'⟩ => ⟨p * p', q * q', by rw [eval_mul, u, u', mul_one], by rw [eval_mul]; exact mul_mem v v',
        by rw [map_mul, map_mul, ← w, ← w']; ring⟩
      add_mem' := fun ⟨p, q, u, v, w⟩ ⟨p', q', u', v', w'⟩ => ⟨p * q' + p' * q, q * q', by rw [eval_mul, u, u', mul_one],
        by rw [eval_add, eval_mul, eval_mul, u, u', mul_one, mul_one]; exact add_mem v v', by rw [map_add, map_mul, map_mul, map_mul, ← w, ← w']; ring⟩
      one_mem' := ⟨1, 1, eval_one, by rw [eval_one]; exact one_mem O, one_mul _⟩
      zero_mem' := ⟨0, 1, eval_one, by rw [eval_zero]; exact zero_mem O, by rw [zero_mul, map_zero]⟩
      neg_mem' := fun ⟨p, q, u, v, w⟩ => ⟨-p, q, u, by rw [eval_neg]; exact neg_mem v, by rw [neg_mul, w, map_neg]⟩ }
  have m : ∀ p q : κ[X], q.eval a ≠ 0 → p.eval a / q.eval a ∈ O → algebraMap κ[X] (RatFunc κ) p / algebraMap κ[X] _ q ∈ S := fun p q n v =>
    ⟨p * C (q.eval a)⁻¹, q * C (q.eval a)⁻¹, by rw [eval_mul, eval_C, mul_inv_cancel₀ n], by rwa [eval_mul, eval_C, ← div_eq_mul_inv],
      by rw [map_mul, map_mul, ← mul_assoc, div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero fun z => n (by rw [z, eval_zero]))]⟩
  let σ : RatFunc κ ≃+* RatFunc κ := IsFractionRing.ringEquivOfRingEquiv (mapEquiv τ)
  have s : ∀ p : κ[X], σ (algebraMap _ _ p) = algebraMap κ[X] _ (p.map (τ : κ →+* κ)) := IsFractionRing.ringEquivOfRingEquiv_algebraMap _
  have e : ∀ p : κ[X], (p.map (τ : κ →+* κ)).eval a = τ (p.eval a) := fun p => (congrArg (eval · (p.map (τ : κ →+* κ))) ha.symm).trans (eval_map_apply (τ : κ →+* κ) a)
  refine ⟨.ofSubring S fun f => ?_, σ, s, fun f hf => (ValuationSubring.mem_nonunits_iff _).1 ((ValuationSubring.mem_nonunits_iff_or _).2 (or_iff_not_imp_left.2 fun n hg => ?_)), m⟩
  · obtain ⟨b, c, i⟩ := f.isCoprime_num_denom
    replace i := congrArg (eval a) i
    rw [eval_add, eval_mul, eval_mul, eval_one] at i
    rw [← f.num_div_denom, inv_div]
    by_cases z : f.denom.eval a = 0
    · exact .inr (m _ _ (fun y => by simp [y, z] at i) (by rw [z, zero_div]; exact zero_mem O))
    by_cases y : f.num.eval a = 0
    · exact .inl (m _ _ z (by rw [y, zero_div]; exact zero_mem O))
    · exact (O.mem_or_inv_mem _).imp (m _ _ z) fun r => m _ _ y (inv_div (f.num.eval a) _ ▸ r)
  · obtain ⟨p, q, u, v, w⟩ := hf
    obtain ⟨p', q', u', v', w'⟩ := hg
    refine (h _ v).not_ge ?_
    have w₁ := congrArg σ w
    rw [map_mul, s, s] at w₁
    have i : q * q.map (τ : κ →+* κ) * q' = (p.map (τ : κ →+* κ) * q - p * q.map (τ : κ →+* κ)) * p' := RatFunc.algebraMap_injective κ (by
      rw [map_mul, map_mul, map_mul, map_sub, map_mul, map_mul, ← w, ← w₁, ← w']
      field_simp)
    replace i := congrArg (fun r => O.valuation (eval a r)) i
    simp only [eval_mul, eval_sub, e, u, u', map_one, mul_one, map_mul] at i
    exact i.trans_le (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 v'))
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω]
theorem v957260 (c : algebraicClosure k Ω) : (minpoly k c).natDegree = (minpoly (RatFunc k) (c : Ω)).natDegree := by
  have i : IsIntegral k c := Algebra.IsIntegral.isIntegral c
  have m := (minpoly.monic i).map (C : k →+* k[X])
  have r := (m.irreducible_iff_irreducible_map_fraction_map (K := RatFunc k)).1 (m.irreducible_of_irreducible_map (evalRingHom 0) _ (by
    rw [Polynomial.map_map, show (evalRingHom 0).comp C = RingHom.id k from RingHom.ext fun _ => eval_C, Polynomial.map_id]
    exact minpoly.irreducible i))
  rw [Polynomial.map_map, show (algebraMap k[X] (RatFunc k)).comp C = algebraMap k _ from rfl] at r
  rw [← minpoly.eq_of_irreducible_of_monic (x := (c : Ω)) r ((aeval_map_algebraMap _ _ _).trans ((aeval_algebraMap_apply Ω c _).trans (by rw [minpoly.aeval, map_zero]))) ((minpoly.monic i).map _),
    natDegree_map]
theorem v602423 (κ : IntermediateField k Ω) [Algebra.IsAlgebraic k κ] : ∃ (f : RatFunc k →+* RatFunc κ) (j : RatFunc κ →+* Ω), j.comp f = algebraMap _ Ω ∧
    (∀ p : k[X], f (algebraMap _ _ p) = algebraMap κ[X] _ (p.map (algebraMap k κ))) ∧ ∀ c : κ, j (algebraMap κ[X] _ (C c)) = c := by
  have t : Transcendental κ (algebraMap (RatFunc k) Ω RatFunc.X) := ((transcendental_algebraMap_iff (algebraMap (RatFunc k) Ω).injective).2 RatFunc.transcendental_X).extendScalars κ
  have i := (RatFunc.algebraMap_injective κ).comp (map_injective _ (algebraMap k κ).injective)
  have f := IsFractionRing.lift_algebraMap (K := RatFunc k) (g := (algebraMap κ[X] (RatFunc κ)).comp (mapRingHom (algebraMap k κ))) i
  have j := IsFractionRing.lift_algebraMap (K := RatFunc κ) (g := (aeval (algebraMap (RatFunc k) Ω RatFunc.X) : κ[X] →ₐ[κ] Ω).toRingHom) (transcendental_iff_injective.1 t)
  refine ⟨_, _, IsFractionRing.ringHom_ext (A := k[X]) fun p => (congrArg _ (f p)).trans ((j _).trans ?_), f, fun c => (j _).trans (aeval_C _ c)⟩
  exact (aeval_map_algebraMap κ _ p).trans ((aeval_algebraMap_apply Ω _ p).trans (congrArg _ (RatFunc.aeval_X_left_eq_algebraMap p)))
theorem w420516 [CharZero k] [Algebra.IsAlgebraic (RatFunc k) Ω] (κ : IntermediateField k Ω) [Algebra.IsAlgebraic k κ]
    (lift : ∀ [Algebra (RatFunc κ) Ω] [Algebra.IsAlgebraic (RatFunc κ) Ω] (w848696 : ValuationSubring (RatFunc κ)) (σ₀ : RatFunc κ ≃+* RatFunc κ), (∀ x ∈ w848696, w848696.valuation (σ₀ x - x) < 1) →
      ∃ (O : ValuationSubring Ω) (σ : Ω ≃+* Ω), O.comap (algebraMap _ Ω) = w848696 ∧ (∀ x ∈ O, O.valuation (σ x - x) < 1) ∧ ∀ x, σ (algebraMap _ Ω x) = algebraMap _ Ω (σ₀ x))
    {T : Set (RatFunc k)} (hT : T.Finite) : ∃ T' : Set k, T'.Finite ∧ ∀ (O' : ValuationSubring κ) (τ : κ ≃ₐ[k] κ), (∀ t ∈ T', algebraMap k κ t ∈ O') → (∀ x ∈ O', O'.valuation (τ x - x) < 1) →
      ∃ (O : ValuationSubring Ω) (σ : Ω ≃ₐ[RatFunc k] Ω), (∀ t ∈ T, algebraMap _ Ω t ∈ O) ∧ (∀ x ∈ O, O.valuation (σ x - x) < 1) ∧ ∀ c : κ, σ c = τ c := by
  obtain ⟨a, ha⟩ : ∃ a, (∏ t ∈ hT.toFinset, t.denom).eval a ≠ 0 := by
    by_contra! c
    exact Finset.prod_ne_zero_iff.2 (fun t _ => t.denom_ne_zero) (zero_of_eval_zero _ c)
  rw [eval_prod, Finset.prod_ne_zero_iff] at ha
  refine ⟨_, hT.image fun t => t.num.eval a / t.denom.eval a, fun O' τ m i => ?_⟩
  obtain ⟨f, j, e, hf, hj⟩ := v602423 κ
  obtain ⟨w848696, σ₀, s, i₀, m₀⟩ := ring O' τ.toRingEquiv (τ.commutes a) i
  let := j.toAlgebra
  have : Algebra.IsAlgebraic (RatFunc κ) Ω := ⟨fun y => (Algebra.IsAlgebraic.isAlgebraic (R := RatFunc k) y).ringHom_of_comp_eq f (RingHom.id Ω) f.injective e⟩
  obtain ⟨O, σ, rfl, u, v⟩ := lift w848696 σ₀ i₀
  have w : (σ₀ : RatFunc κ →+* RatFunc κ).comp f = f := IsFractionRing.ringHom_ext (A := k[X]) fun p => by
    rw [RingHom.comp_apply, hf]
    exact (s _).trans (congrArg _ ((Polynomial.map_map _ _ p).trans (congrArg (p.map ·) (RingHom.ext τ.commutes))))
  refine ⟨O, .ofRingEquiv (f := σ) fun t => ?_, fun t q => ?_, u, fun c => (congrArg σ (hj c).symm).trans ((v _).trans ((congrArg j ((s _).trans (congrArg _ (map_C _)))).trans (hj _)))⟩
  · rw [← e]
    exact (v (f t)).trans (congrArg j (RingHom.congr_fun w t))
  · rw [← e, RingHom.comp_apply, ← t.num_div_denom, map_div₀, hf, hf]
    refine m₀ _ _ ?_ ?_
    · rw [eval_map_apply]
      exact (_root_.map_ne_zero _).2 (ha t (hT.mem_toFinset.2 q))
    · rw [eval_map_apply, eval_map_apply, ← map_div₀]
      exact m _ ⟨t, q, rfl⟩
end w341306.w276189
