import P.M93266
import P.M07759
import P.M02356

set_option autoImplicit false
noncomputable section
namespace w056784.S
open w810138 w228282 w228282.w334846
open w299695 (w524132 E w731930 Le)
attribute [local irreducible] w299695.E w299695.w731930

theorem w517979 {g R : ℕ} (hR : w524132 R) (h : g ≤ R) : w810138.N.v040221 g ≤ E 1 R := by
  have a : Le 0 R g := .v570375 h
  have n : ∀ a, a ≤ 9 → Le 0 R a := fun a h => .v458496 (by omega)
  have n1 := n 1 (by omega)
  have w570428 := n 2 (by omega)
  exact w299695.w938564 hR ((v665522 w570428 (v665522 (v665522 (w613781 (ad a n1) w570428) (w613781 (n 4 (by omega)) a))
    (ad (w613781 (ad w570428 (v665522 (v665522 w570428 (w613781 a w570428)) (w613781 w570428 a))) a) n1))).mono (by norm_num))

theorem w559944 (w057762 : w810138.N.w679189) (h : w357124) : w247541 := fun g M lv r R w785716 => by
  have hR : w524132 R := (lv.w744622.E 95).mono w785716.1
  have hg : g ≤ R := (Nat.le_add_right _ _).trans w785716.2
  obtain ⟨e, e1, e2⟩ := h g r (1 / w810138.N.v040221 g) (by unfold w810138.N.v040221; positivity) (E 1 R) (hR.E 1) (w299695.w718892 1 hg)
    (w299695.w718892 1 ((Nat.le_add_left _ _).trans w785716.2)) (by rw [one_div, inv_inv]; exact Nat.cast_le.2 (w517979 hR hg))
  rw [w299695.w579519] at e1
  refine ⟨e, e1.trans (w299695.w848451 (by norm_num) R), fun 𝔥 T N a b c => ?_⟩
  obtain ⟨H, _, d1, d2, -⟩ := e2 𝔥 T N ⟨a.1, (w057762 g).2 _ a.2.1, a.2.2⟩ b c
  exact ⟨H, fun k i j => (d1 k i j).1, d2⟩

theorem w154018 (f : w299695.w409063) (G : w486896) (l : w326116) (b : w920562) (w057762 : w810138.N.w679189) (w656176 : w638137) (cn : w804152) (al : w824166 6)
    (ms : w357124) : w933264 := w618783 f G l b w057762 w656176 cn (fun g M h r 𝔲 D => (al g M h r 𝔲 D).1) (w559944 w057762 ms)

end w056784.S
