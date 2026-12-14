import P.M16746
import P.M93769
import P.M57778
set_option autoImplicit false
namespace w258468.w069090.Y
open w258468.W
theorem v685860 (w511153 : w258468.Y.w696546) (w924562 : w258468.Y.w472418) (sub : w803620.w456900) : w258468.Y.w090124 := fun va wp => by
  obtain ⟨C, c, hC⟩ := w511153 va wp
  obtain ⟨D, d, hD⟩ := w924562
  have key : w258468.v819083.w096640 fun B K X => ∃ a b, a * b + a + b ≤ B ∧ w775528 a b (w803620.v893965.v566686 K X) X := fun k _ _ _ σ N l t i K r X x => by
    have m := Nat.mul_le_mul_right σ l
    have s : w488775 21 2 σ (σ * σ + σ) := .add (.mul .v570375 .v570375) .v570375
    have a := w488775.v987712 (c _) s
    have b := w488775.v987712 (d _) (w488775.add a s.mono)
    exact ⟨_, _, (w488775.add (j := 1000200) (.add (.mul a.mono b.mono) a.mono) b.mono).trans (v761359 (by omega) (by omega)), push (fun _ _ _ _ _ _ j g => w803620.w852492.w451419 sub j g) K r x
      (fun Y y => hC _ k _ (by omega) t i Y (w934679 y (by omega))) fun Z z f => (hD _ k _ (by omega) Z (w934679 z (by omega))).2 N (by omega) f⟩
  refine ⟨fun k _ _ _ σ N l t i K r X x g => ?_, fun k _ _ _ σ N l t i K r X x => ?_, fun k _ _ _ σ N l t i K r X x g => ?_⟩ <;> obtain ⟨a, b, e, h⟩ := key k σ N l t i K r X x
  · exact (v879284 h g).imp fun _ p => ⟨p.1.trans (le_trans (by omega) e), p.2⟩
  · exact h.imp fun _ p => ⟨p.1.trans (Nat.cast_le.2 (le_trans (by omega) e)), p.2.1, fun Z z => ⟨(p.2.2 Z z).1, w934679 (p.2.2 Z z).2.1 (le_trans (by omega) e), (p.2.2 Z z).2.2⟩⟩
  · exact (v655071 h g).trans (Nat.cast_le.2 (le_trans (by omega) e))
end w258468.w069090.Y
