module
public import P.M60167
public import P.M87580

@[expose] public section

noncomputable section

namespace w439130.w611278

open w960567

private theorem w401010 {L L' : ℕ → ℕ} {g : ℕ} (hL : 0 < L g) (hL' : 0 < L' g) :
    0 < w716223 L L' g :=
  Nat.mul_pos two_pos (Nat.lcm_pos (by norm_num) (Nat.lcm_pos hL hL'))

private theorem w692734 {L L' : ℕ → ℕ} {g M : ℕ}
    (h : w716223 L L' g ∣ M) :
    2 ∣ M ∧ 4 ∣ M ∧ L g ∣ M ∧ L' g ∣ M := by
  have hl : Nat.lcm 4 (Nat.lcm (L g) (L' g)) ∣ M := Dvd.dvd.trans (Dvd.intro_left 2 rfl) h
  have w257914 : Nat.lcm (L g) (L' g) ∣ M := (Nat.dvd_lcm_right _ _).trans hl
  exact ⟨(Dvd.intro _ rfl).trans h, (Nat.dvd_lcm_left _ _).trans hl,
    (Nat.dvd_lcm_left _ _).trans w257914, (Nat.dvd_lcm_right _ _).trans w257914⟩

theorem w694348 : w062583 := by
  intro w330451 hprime w450238 w357609 L L' hB hS g
  obtain ⟨hdesc, w421934⟩ := w834397 w608358
    w394652 w186832 w135314
    w037557 w166538
    (fun g M => w452150 (g := g) (M := M)) w179030
    w342018 (fun g M => w955429 (g := g) (M := M))
    w147838 w958872 w522252
  refine ⟨w401010 (hB g).1 (hS g).1, fun M hM hdvd => ?_⟩
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact w430893 M hM
  obtain ⟨w682118, h4, w546845, w982747⟩ := w692734 hdvd
  have h2 : 2 ≤ M := Nat.le_of_dvd hM w682118
  exact w159299 w076260 hprime w450238
    w510803 w960393 g M hM hg h2 w682118
    (w330451 w105417 w331960 w357609 w230246 g M hM h4
      ((hB g).2 M hM w546845) ((hS g).2 M hM w982747)
      (w454311 w855702 g M hM (hdesc g M)
        (w421934 g M hM)))

end w439130.w611278
