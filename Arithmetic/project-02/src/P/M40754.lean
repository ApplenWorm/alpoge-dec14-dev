module

public import P.M34581
public import P.M55100

@[expose] public section

noncomputable section
namespace w439130.V.w618655.w798481
open w313156 w439130.V.v878938

private theorem w499395 {G G' : ℕ → ℕ} (hG : Lift G G') (b : ℕ) : G b ≤ G' b := by
  have w759487 : id ≤ G := fun c =>
    (Nat.lt_pow_self (by omega : 1 < c + 2)).le.trans (hG.1.2 c) |>.trans' (by simp)
  calc G b ≤ G^[98] (G b) := Function.id_le_iterate_of_id_le w759487 98 (G b)
    _ = G^[99] b := (Function.iterate_succ_apply G 98 b).symm
    _ ≤ G' b := hG.2 b

theorem w785298 : w787850 := by
  intro w990904 G G' hG hN n σ ν B _ _ _ _ _ _ β ρ hcard w740289 F _ _ x v h0 w557112 w637352 htan
  let S : System :=
    { σ := σ, ν := ν, B := B, β := β, ρ := ρ, homogeneous := fun i => (w740289 i).1 }
  have hS : S.v475981 (1 / (n + 1)) (G n) fun d => (G (n + d) : ℝ) :=
    w990904 S _ _ _ (by positivity) ((Nat.one_le_pow _ _ (by omega)).trans (hG.1.2 n))
      (fun _ => by positivity) fun lead hlead => hN S lead n hlead hcard w740289
  exact hS.mono (C' := fun d => (G' (n + d) : ℝ)) (w499395 hG n)
    (fun d => by exact_mod_cast w499395 hG (n + d)) F x v ⟨h0, w557112, w637352, htan⟩

end w439130.V.w618655.w798481
