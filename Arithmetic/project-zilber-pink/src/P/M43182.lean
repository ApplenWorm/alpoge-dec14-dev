import Mathlib
import P.M19957

namespace v648205

namespace w507089

namespace w836705

namespace v349236

open scoped TensorProduct

variable {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M] [Algebra K F]

theorem w554058 (τ : M ≃ₐ[K] M) (c : F) (m : M) :
    v089970 K M F τ (c ⊗ₜ[K] m) = c ⊗ₜ[K] τ m := by
  simp [v089970, Algebra.TensorProduct.map_tmul]

theorem v834731 (x : F ⊗[K] M) : v089970 K M F 1 x = x := by
  induction x using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul c m => rw [w554058]; rfl
  | add x y hx hy => rw [map_add, hx, hy]

theorem w963817 (τ τ' : M ≃ₐ[K] M) (x : F ⊗[K] M) :
    v089970 K M F (τ * τ') x = v089970 K M F τ (v089970 K M F τ' x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul c m => rw [w554058, w554058, w554058, AlgEquiv.mul_apply]
  | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]

theorem w554598 (τ : M ≃ₐ[K] M) (c : F) :
    v089970 K M F τ (algebraMap F (F ⊗[K] M) c) = algebraMap F (F ⊗[K] M) c :=
  (v089970 K M F τ).commutes c

theorem w364134 (τ τ' : M ≃ₐ[K] M) (x : (F ⊗[K] M)ˣ) :
    w871372 K M F (τ * τ') x = w871372 K M F τ (w871372 K M F τ' x) := by
  exact Units.ext (w963817 τ τ' (x : F ⊗[K] M))

theorem w000423 (τ : M ≃ₐ[K] M) (i : ℕ) (x : F ⊗[K] M) :
    v089970 K M F (τ ^ i) x = (v089970 K M F τ)^[i] x := by
  induction i generalizing x with
  | zero => rw [pow_zero, v834731, Function.iterate_zero, id]
  | succ i ih => rw [pow_succ, w963817, ih, Function.iterate_succ_apply]

end v349236

end w836705

end w507089

end v648205
