import P.M69025
import P.M58976

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

section
variable {k d : ℕ} {κ t : ℂ} {A A' : Subalgebra ℂ ℂ⸨X⸩} (Φ : A ≃ₐ[ℂ] A') {φ f : A} {φ' f' : A'}

private theorem w784374 (u : w209440 k d) (hφ : Φ φ = κ ^ k • φ') (hf : Φ f = κ ^ (k + 1) • f') :
    Φ (v294300 (u.v563462 κ).1 φ f) = κ ^ (k * (k + 1)) • v294300 u.1 φ' f' := by
  simp only [v294300, map_add, map_sub, map_sum, map_smul, map_mul, map_pow, hφ, hf, _root_.smul_pow, smul_mul_smul_comm,
    smul_smul, smul_add, smul_sub, Finset.smul_sum, ← pow_mul, mul_comm (k + 1) k, w209440.v563462]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun p _ => congrArg (· • _) ?_)
  have h : k * (k + 1) = (k * (k + 1) - (p.1.1 * k + p.1.2 * (k + 1))) + (k * p.1.1 + (k + 1) * p.1.2) := by
    have := p.2.le
    rw [mul_comm k p.1.1, mul_comm (k + 1) p.1.2]
    omega
  conv_rhs => rw [h, pow_add, pow_add]
  ring

private theorem v259204 (hφ : Φ φ = t • φ') (q : ℂ[X]) : Φ (aeval φ q) = aeval φ' (q.comp (C t * X)) := by
  rw [aeval_comp, map_mul, aeval_C, aeval_X, ← Algebra.smul_def, ← hφ]
  exact (aeval_algHom_apply Φ φ q).symm

private theorem w935376 (ht : t ≠ 0) (hφ : Φ φ = t • φ') {b : Fin k → A'} (hb : v359387 φ' b) :
    v359387 φ fun a => Φ.symm (b a) := fun y => by
  have hc : ∀ {s s' : ℂ}, s * s' = 1 → ∀ q : ℂ[X], (q.comp (C s * X)).comp (C s' * X) = q := fun h q => by
    rw [comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, h, C_1, one_mul, comp_X]
  have key : ∀ q : Fin k → ℂ[X], y = ∑ a, aeval φ (q a) * Φ.symm (b a) ↔
      Φ y = ∑ a, aeval φ' ((q a).comp (C t * X)) * b a := fun q => by
    rw [← Φ.injective.eq_iff, map_sum]
    simp only [map_mul, v259204 Φ hφ, AlgEquiv.apply_symm_apply]
  obtain ⟨q, hq, hu⟩ := hb (Φ y)
  refine ⟨fun a => (q a).comp (C t⁻¹ * X), (key _).2 ?_, fun q' hq' => funext fun a => ?_⟩
  · simpa only [hc (inv_mul_cancel₀ ht)] using hq
  · rw [← hu _ ((key q').1 hq'), hc (mul_inv_cancel₀ ht)]

private theorem w327087 (ht : t ≠ 0) (hφ : Φ φ = t • φ') (b : Fin k → A') (T : ℂ) :
    v376252 φ (fun a => Φ.symm (b a)) (t * T) = v376252 φ' b T := by
  have hbij : BijOn (fun x : A' →ₐ[ℂ] ℂ => x.comp Φ.toAlgHom) (w715738 φ' T) (w715738 φ (t * T)) := by
    refine ⟨fun x hx => ?_, fun x _ x' _ h => AlgHom.ext fun y => ?_, fun x hx => ⟨x.comp Φ.symm.toAlgHom, ?_,
      AlgHom.ext fun y => by simp⟩⟩
    · change x (Φ φ) = t * T
      rw [hφ, map_smul, show x φ' = T from hx, smul_eq_mul]
    · simpa using DFunLike.congr_fun h (Φ.symm y)
    · change x (Φ.symm φ') = T
      refine mul_left_cancel₀ ht ?_
      rw [← smul_eq_mul, ← map_smul, ← map_smul, ← hφ, Φ.symm_apply_apply]
      exact hx
  unfold v376252
  congr 2
  ext a a'
  exact (finsum_mem_eq_of_bijOn _ hbij fun x _ => by simp).symm

end

theorem w979858 : w924271 := by
  intro k d κ u hκ hk
  have ht : κ ^ k ≠ 0 := pow_ne_zero k hκ
  refine ⟨by rw [w750442, w535550 ht], w856077 hκ hk u,
    fun A A' Φ φ f φ' f' h1 h2 hφ hf ⟨_, _, he, b, c, hb, hc, hg⟩ => ⟨h1, h2, Φ.injective ?_,
      fun a => Φ.symm (b a), c * (((κ ^ k) ^ d)⁻¹), w935376 Φ ht hφ hb,
      mul_ne_zero hc (inv_ne_zero (pow_ne_zero d ht)), ?_⟩⟩
  · rw [w784374 Φ u hφ hf, he, smul_zero, map_zero]
  · filter_upwards [(mul_right_injective₀ (inv_ne_zero ht)).tendsto_cofinite.eventually hg] with T hT
    obtain ⟨T, rfl⟩ : ∃ T', T = κ ^ k * T' := ⟨(κ ^ k)⁻¹ * T, (mul_inv_cancel_left₀ ht T).symm⟩
    rw [inv_mul_cancel_left₀ ht] at hT
    rw [w327087 Φ ht hφ, hT, w750442, scaleRoots_eval_mul, w736458, mul_assoc,
      inv_mul_cancel_left₀ (pow_ne_zero d ht)]

end w439130.w705092.w742786
