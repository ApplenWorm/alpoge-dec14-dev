import P.M86899
import P.M97091

set_option autoImplicit false
namespace w258468.w338631
theorem w336925 (w676138 : w803620.w846000) : w258468.w477803 := by
  intro k _ _ _ N σ δ F h3 hσ l h s
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h3
  obtain ⟨L, _, _, ξ, e, g, ind⟩ := gen (by omega) h s
  obtain ⟨a, a1, a2, a3⟩ := w566256 (k := k) hσ ξ
  obtain ⟨q, u, D, f, w357546, w085608, r⟩ := v202846 h s w676138 l ((e F).2 fun _ x => x) g ind _ rfl
  exact ⟨L, inferInstance, inferInstance, ξ, a, _, _, e, a1, a2, congrArg _ a3.symm, q, _, u, D, 1, f, w357546.tb,
    Matrix.ext fun i j => (w357546.dual i j).trans Matrix.one_apply.symm, Nat.one_pos, by omega, w085608, r⟩
end w258468.w338631
