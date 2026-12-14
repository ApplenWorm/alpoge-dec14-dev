import P.M90806
import P.M06266
import P.M83926
import P.M05972

set_option autoImplicit false
namespace w399838.J
open w581521
variable {F : Sc} {S : w911996}
def w800042 : Prop := ∀ (S : w911996) D, H.w170503 (S.C D)
theorem v115716 {D : w063846} {R : ℕ} (s : w224615 D R) : w693945.w117227 D R := ⟨s.2.1.1, fun i j k => by have := s.2.1.2 i j k; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this⟩
theorem w660186 (g : w265480 F) (n : w451509 F S) (a : w276988.w226213 F) (b : w276988.w731612 F) (c : w276988.w607295 F) (d : w276988.w878357 F S) (e : w651187.w473844 F S) (f : w399838.v116446 F S)
    (z : Z.w493620 F S) (m : X.w084010 F S) : X.w599097 (w733626 F) S := fun D R s => by
  have t := w099830 g s 97
  rw [w349855]
  generalize F^[97] R = Q at t
  have u := w788870 t (v124077 g Q)
  have v := w788870 u (v124077 g _)
  exact ⟨⟨v.1, v115716 v, (a D _ _ u le_rfl).2.1, fun y h => ((b D _ _ u le_rfl).1 y h).2.2, _, le_rfl, c D _ _ u le_rfl⟩,
    (Nat.add_le_add_right (n.nm D 3 Q t (w043570 t.1)).r 2).trans (w915083 g _), e D _ u, ⟨_, le_rfl, d D _ _ u le_rfl⟩, ⟨_, le_rfl, f D _ u⟩,
    ⟨_, le_rfl, z D _ u⟩, m D _ u⟩
theorem ht (h : H.w636366) (g : w265480 F) (i : X.w599097 F S) : w399838.w527224 (w733626 F) S := fun D R s => w581521.w399875.w497977.w314846 (h S D _ (i D R s)) (w894974 g)
end w399838.J
