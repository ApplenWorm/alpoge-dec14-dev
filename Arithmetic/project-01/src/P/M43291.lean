import P.M45289
import P.M22449
set_option autoImplicit false

namespace w675311.E
open MvPolynomial
theorem w964888 : v119115 → w990209 → w236525 → w408253 := by
  intro _ e _
  have c := fun f g a b => (e.w382273 f g).2 a b
  have i : Computable fun σ : ℕ => σ := Computable.id
  have o : Computable fun _ : ℕ => 1 := Computable.const 1
  refine ⟨fun σ => σ * (σ * (σ + 1) + 1) ^ σ + 1, (c _ _ (c _ _ i (c _ _ (c _ _ (c _ _ i (c _ _ i o).1).2.1 o).1 i).2.2.1).2.1 o).1, fun σ N hN k J _ _ G d hG hz m hm f hf => ?_⟩
  refine w966260.v896483 G d (fun j => ⟨(hG j).1, (hG j).2.trans σ.le_succ⟩) σ.succ_pos (fun x x0 h => hz _ (algebraMap k _) x ⟨x0, fun g hg => ?_⟩)
    (fun P => e.w388209 N _ _ P σ.succ_pos) (lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.mul_le_mul hN ?_)) hm) f hf
  · exact (Ideal.span_le (I := RingHom.ker (aeval (R := k) x))).2 (Set.range_subset_iff.2 h) hg
  · exact (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul_right _ hN)) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hN)
end w675311.E
