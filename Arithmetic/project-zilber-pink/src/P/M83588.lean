import P.M31622
import P.M86607
import P.M79009
import P.M12420
import P.M81019
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
namespace w581521.w556393
theorem w268783 (w644784 : w380013.w460388) : w890962 := fun s => by
  obtain ⟨c, -, hc⟩ := w380013.w559729.w056184 s.hH.1
  refine (w725849.w809268 w644784 s c).v817128 fun _ h => ⟨h.1, fun p e a b O _ j φ N Z u G' Γ ⟨P, M, L, _⟩ z hu w144888 hs q => ?_⟩
  obtain ⟨c1, hp, -, -, -, hμ, co, -⟩ := h.2 p e a b
  subst a
  obtain ⟨Γ₀, w, k, up, e1, w456038, e2⟩ := w725849.v040221 ((hc p _ hp c1 hμ).2 O _ P.2 (Ideal.mem_span_singleton_self _)) P z hu hs q
  obtain ⟨E, rfl⟩ := w725849.w538806.1 w144888
  obtain ⟨x, hx, g, hg, w694113⟩ := co O j φ N Γ₀ w P M L up (w725849.w538806.2 ⟨-((p : O) ^ (2 * N + 1) • (Γ₀.map φ * E)), by
    rw [← e1, mul_add, mul_one, mul_smul_comm, smul_neg, smul_smul, ← pow_add, show 2 * N + (2 * N + 1) = 4 * N + 1 by ring,
      add_neg_cancel_right]⟩)
  exact ⟨x, hx, _, w725849.w165106 w456038.1 hg, by rw [e2, w694113, mul_assoc]⟩
end w581521.w556393
