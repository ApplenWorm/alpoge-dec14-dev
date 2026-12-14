import P.M93887
import P.M02982
import P.M33586
import P.M24049
import P.M14382
import P.M64780
import P.M36559
import P.M57219
import P.M42832
import P.M33646
import P.M81227
import P.M83540
import P.M51899
import P.M15057
import P.M88029
import P.M35121
import P.M83727
import P.M33141
import P.M80788
import P.M31091
import P.M57193
import P.M12120
import P.M15780
import P.M31164
import P.M41821
import P.M87926
import P.M72836
import P.M15593
import P.M31155
import P.M33835
import P.M34392
import P.M51103
import P.M17617
import P.M41091
import P.M30591
import P.M54229
import P.M46884
import P.M40332
import P.M66760
import P.M84479
import P.M31307
import P.M11800
import P.M48531
import P.M14625
import P.M36067

namespace w439130.w538275
open w439130.V.w618655 w439130.V.w214750 w439130.w642147 w387988 w387988.w897473 w387988.w233111 w387988.w530595

def w527032 : ℕ → ℕ := w126701^[22] fun b => ack (4 * b + 21) (b + 5)

theorem w997688 : w527032 = w126701^[7] (w126701^[6] w704379) := by
  rw [w527032, w704379, ← Function.iterate_add_apply, ← Function.iterate_add_apply]

theorem w972641 : Computable w527032 := by
  rw [w997688]
  exact w624524.w726273 w109543
    (w624524.w726273 w109543 (w330367 w109543) 6) 7

theorem w652370 : w836271 :=
  ⟨w984754, w030589, w774331, w757757, w814975, w301892, w508307, w351148,
    w677160, w533915, w918358, w514432, w123524, w436975, v205952, w075995,
    w545015, w300177, w091845, w327235, w907851⟩

theorem w677605 : v801307.w836271 :=
  ⟨v801307.w291227, v801307.w976453, v801307.w973558, v801307.w123524, v801307.w047426,
    v801307.w264434, v801307.w119068⟩

theorem w150563 {G : ℕ → ℕ} (h : w767388 G) (i b : ℕ) : G b ≤ w126701^[i] G b := by simpa using h.w375972 0 i b

section
variable {G : ℕ → ℕ} (h : w767388 G) (frames : w291154 G G)
include h frames

theorem w305457 : w855058 (w126701^[6] G) w607234 := fun _ hG =>
  (w837130 ⟨h, fun b => (h.w375972 1 5 b).trans (hG b)⟩).2 frames

theorem w573583 : w855058 (w126701^[6] G) w174758 := fun _ hG =>
  ((w624524.w608435 _ _ ⟨h.w812168 1, fun b => by rw [← Function.iterate_add_apply]; exact hG b⟩).2
    ((w837130 ⟨h, fun _ => le_rfl⟩).2 frames)).2

theorem w190877 : w855058 (w126701^[6] (w126701^[6] G)) w798334 :=
  w652370.w305037 w165410 w506851.w840855.2 w568001
    (w742484 w222285 w109754) w493202 (h.w812168 6) (w305457 h frames) (w573583 h frames)

theorem w757485 : w855058 (w126701^[3] (w126701^[2] (w126701^[6] G))) v801307.w905922 := by
  have g := h.w812168 6
  have fibre := w305457 h frames
  have w284285 := w573583 h frames
  generalize w126701^[6] G = H at g fibre w284285
  have j₀ : v383889 1 H (w126701^[1] H) := ⟨g, fun _ => le_rfl⟩
  have j₁ : v383889 1 (w126701^[1] H) (w126701^[2] H) := w624524.w255452 g 1 1 0
  have facts := w493202 _ _ j₀.lift
  exact w677605.w627467 w506851.w840855.2 w757757
    (w814975 w165410 w506851.w840855.2) w301892 (w508307 w165410)
    (w742484 w222285 w109754) (g.w812168 2) (w774331 _ _ j₁ facts (w030589 _ _ j₀.lift))
    (w075995 v205952 _ _ j₁.lift facts (w436975 w568001 _ (fibre _ (w150563 g 1))))
    fun _ hG => w284285 _ fun b => (w150563 g 2 b).trans (hG b)

theorem w708293 : w798334 (w126701^[7] (w126701^[6] G)) := w190877 h frames _ ((h.w812168 6).w375972 6 1)

theorem w079726 : v801307.w905922 (w126701^[7] (w126701^[6] G)) :=
  w757485 h frames _ fun b => by
    rw [← Function.iterate_add_apply w126701 3 2]
    exact (h.w812168 6).w375972 5 2 b

theorem w975739 {W : ℕ → ℕ} (fibre : w054166 W) (hW : ∀ b, W b ≤ G b) :
    ∃ G', Lift G' (w126701^[7] (w126701^[6] G)) ∧ w054166 G' ∧ w798334 G' :=
  ⟨w126701^[6] (w126701^[6] G), v383889.lift (i := 0) (w624524.w255452 (h.w812168 6) 6 1 0),
    Integral.w479327 fibre fun b => (hW b).trans ((w150563 h 6 b).trans (w150563 (h.w812168 6) 6 b)),
    w190877 h frames _ fun _ => le_rfl⟩
end

theorem w443049 (b : ℕ) : w593288 b ≤ w704379 b := by
  have w := w506851.w243749
  have v : ∀ b, w832602.w048771 b ≤ ack 12 (b + 5) := fun b => by rw [w832602.w048771]; exact w780623 b
  have d : w767388 fun b => ack (4 * b + 21) (b + 5) := ⟨fun _ _ h => ack_le_ack (by omega) (by omega), fun b =>
    ((w355839.2 b).trans (v b)).trans (ack_le_ack (by omega) le_rfl)⟩
  refine ((w150563 w.1 1 b).trans (w.2 b)).trans ?_
  rw [w506851.w137089, w704379]
  exact le_trans (ack_le_ack (by omega) le_rfl) (w150563 d 9 b)

theorem w305037 : w798334 w527032 := by
  rw [w997688]
  exact w708293 w506851.w599518 w373215.w904223.1

theorem w627467 : v801307.w905922 w527032 := by
  rw [w997688]
  exact w079726 w506851.w599518 w373215.w904223.1

open w979832.w569116 in
theorem w081561 : w657744 w527032 :=
  w945899 _ w305037 w377421 w339635 w089241 w625391 w428578
    w420818 w485049 w055939 w797276

theorem w505422 : ∃ G, Lift G w527032 ∧ w054166 G ∧ w798334 G := by
  rw [w997688]
  exact w975739 w506851.w599518 w373215.w904223.1 w536695 w443049

theorem w187177 : w979832.w993584.w652078 w527032 :=
  have ⟨G, lift, fibre, w482450⟩ := w505422
  w979832.v353820.w784198 G _ lift fibre w482450

end w439130.w538275
