import P.M18128
import P.M60490
import P.M21343
import P.M57288

namespace w595962

open Matrix w588922 Module

theorem v343273 : v593376 := by
  refine ⟨w404639, by unfold w404639; fun_prop, fun κ _ _ j E N hN h hF T hT => ?_⟩
  obtain ⟨_, hs⟩ := h.w106821
  let i : w731685 j →ₗ[ℤ] Matrix κ κ ℤ := (w731685 j).subtype.toAddMonoidHom.toIntLinearMap
  have hi : Function.Injective i := Subtype.val_injective
  have : Module.Finite ℤ (w731685 j) := .of_injective i hi
  have : Module.IsTorsionFree ℤ (w731685 j) := hi.moduleIsTorsionFree i (map_smul i)
  obtain ⟨n, hn, hx⟩ := (hF.w862350 h hs).w385762 (h.w630945 hs) (by simpa using hN)
    ((LinearMap.finrank_le_finrank_of_injective hi).trans (by
      rw [finrank_matrix, finrank_self, mul_one, sq]
      exact Nat.mul_le_mul hN hN)) ⟨T, hT⟩
  refine ⟨n, hn, ?_⟩
  have := AddSubgroup.mem_map_of_mem (w731685 j).subtype.toAddMonoidHom hx
  rw [AddMonoidHom.map_closure] at this
  refine AddSubgroup.closure_mono ?_ this
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨y.2, le_of_eq_of_le ?_ hy⟩
  change (y.1 * (E⁻¹ * y.1ᵀ * E)).trace = ((star y).1 * y.1).trace
  rw [mul_assoc, ← hs, nonsing_inv_mul_cancel_left _ _ h.w650114, trace_mul_comm]

end w595962
