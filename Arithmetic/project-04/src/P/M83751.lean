import P.M45545
import P.M19154

set_option autoImplicit false
namespace w258468.w436639.C
open IntermediateField w803620 w258468.w872511 Set

theorem w105376 (w641148 : w803620.w710439) (h : w206550) : w380666 := by
  intro n k K _ _ _ _ z D fg w281695 tb du gt m hm
  have e : ∀ m g, v160468 D (fun _ => 1) m g ↔ ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∀ c : k, algebraMap k K c ∈ O) →
      ∃ u : Fin n → O, O.valuation g ≤ O.valuation (Matrix.of fun i j => D i (u j)).det ^ m := fun m g => forall₃_congr fun O _ _ => by
    simp only [ceilDiv_one, Nat.sub_self, pow_zero, mul_one]
    exact ⟨fun p => (IsDiscreteValuationRing.exists_irreducible O).elim p, fun p _ _ => p⟩
  have e' : ∀ g, GT.v703907 D m g ↔ v160468 D (fun _ => 1) m g := fun g => Iff.trans (forall₃_congr fun O _ _ => exists_comm.trans (exists_congr fun u => by
    rw [← map_pow, O.valuation_le_iff]
    exact exists_congr fun _ => eq_comm)) (e m g).symm
  simp only [e']
  obtain ⟨l, -, g, w586492, q⟩ := (w641148 k K fg (Fin n) z D ⟨fg, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩ _ z).1 gt
  have s : ∀ a, (∀ O : ValuationSubring K, O.valuation a ≤ ht z O) → v160468 D (fun _ => 1) l (a * g) := fun a p => (e l _).2 fun O d c => by
    obtain ⟨u, u1, w780697⟩ := (q O ⟨d, c⟩).smul (γ' := 1) (mul_inv_le_one_of_le₀ (p O) zero_le)
    exact ⟨fun i => ⟨u i, u1 i⟩, w780697.trans_eq (one_mul _)⟩
  refine h n k K z D fg w281695 tb du (fun _ => 1) ∅ (fun _ _ => rfl) ⟨l, ⟨fun a => (tb.isAlgebraic.1 a).tower_top_of_subalgebra_le (B := (w546738 D (fun _ => 1) l).toSubalgebra)
    (Algebra.adjoin_le (range_subset_iff.2 fun i => subset_adjoin _ _ ⟨_, _, s _ (w647261 z · i), s 1 fun O => (map_one _).trans_le (w017923 z O), ?_⟩))⟩⟩ m hm
  rw [one_mul, mul_div_cancel_right₀ _ w586492]

end w258468.w436639.C
