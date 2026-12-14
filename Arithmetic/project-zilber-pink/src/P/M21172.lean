import P.M89640
import P.M84024
import P.M32494
import P.M52987
import P.M53724
import P.M94841
set_option autoImplicit false
noncomputable section
namespace w228282.w580425
open w810138 w228282.w642562 w228282.w205746
theorem w567287 (E : Ext) (h0 : v019152) (h1 : v998734) (w983981 : w524528) (nz : w418755) : w280337 := w557246.w894644 nz E h0 h1 w983981 (w125000 E.fr.w831488)
theorem w321712 (E : Ext) (w475316 : w149117) (w021248 : w363719) (g2 : w493547) (h0 : v019152) (h1 : v998734) (w983981 : w524528) (nz : w418755) : w335363 :=
  have w398810 := w007903 E w021248 w848539 w183696
  w506983 E g2 h0 (w179377 E w021248 (w079040 w228190 E)) (w118647 E w246260 (w125000 E.fr.w831488) (w084920 w228190 E) (w557246.w192136 E)) w398810
    (w692339 w475316 w021248 E w909387 w398810) (w557246.w516914 E h0 h1 w983981) (w624930.w223620 E h0 h1 w246260 w398810 (w567287 E h0 h1 w983981 nz))
    (w369127 E w475316 w021248 w183696 w398810)
theorem w843388 (E : Ext) (h0 : v019152) (wt : w930260) (w927159 : w861704) (w021248 : w363719) (rc : w339482) (w293067 : w376138) (d1 : w096828) (d2 : w335363)
    {j : ℕ} (hj : j ≤ 55) (lw : ∀ g M, w056784.v080436 8 g M → Lw g M)
    (w511153 : ∀ g M, w056784.v080436 8 g M → ∀ r R, w056784.w863139 g r M R → w293906 g r M (w299695.E j R)) : w056784.w269973 := by
  intro g M lv r R w785716
  have hM : M ≤ R := (w299695.w633640 95 M).trans w785716.1
  have hR : w299695.w524132 R := le_trans (Nat.le_add_left _ g) ((w299695.w633640 8 _).trans ((Nat.self_le_factorial _).trans
    ((Nat.le_of_dvd lv.1 lv.2).trans hM)))
  have hg : g ≤ R := (Nat.le_add_right g r).trans w785716.2
  have la : ∀ a ≤ g, w056784.v080436 8 a M := fun a ha =>
    ⟨lv.1, (Nat.factorial_dvd_factorial (w299695.w689939 8 (Nat.add_le_add_right ha _))).trans lv.2⟩
  obtain ⟨c, w910061, h⟩ := w706915 E h0 wt w927159 w021248 rc w293067 d1 d2 (hR.E 55) (w299695.w718892 _ ((Nat.le_add_left r g).trans w785716.2))
    (w299695.w718892 _ hM) g (w299695.w718892 _ hg) fun a ha => ⟨lw a M (la a ha), fun m n R₀ x y => w511153 a M (la a ha) r R
      ⟨w785716.1, (Nat.add_le_add_right ha r).trans w785716.2⟩ m n R₀ x ((w299695.w848451 hj R).trans y)⟩
  rw [w299695.w579519] at w910061 h
  have b : w299695.w731930 (198 * (g + 1)) (w299695.E (71 + 55) R) ≤ w299695.E 128 R := by
    have := w299695.v480059 (n := 2 * (g + 1)) (hR.E 126) (w299695.v791119 (k := 125) hR (by repeat' first | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092)))
    rwa [w299695.w579519, ← mul_assoc] at this
  refine ⟨c, w299695.up (w910061.trans b), fun A A2 R' l1 w079641 𝔲 T T' k _ y y' hu hT hT' => ?_⟩
  obtain ⟨B, w490702, h⟩ := h A A2
  obtain ⟨r1, r2⟩ := h 𝔲 T T' k y y' hu hT hT'
  refine ⟨r1.imp_left fun w => w322135 w (fun _ x => ⟨x, trivial⟩) le_rfl,
    r2.imp (fun w => w322135 w (fun _ x => ⟨x.1, trivial, x.2⟩) le_rfl) fun w => w996828 w (w490702.trans ?_)⟩
  have x1 := b.trans (w299695.w689939 128 l1)
  have w838305 := Nat.ceil_le.2 w079641
  have := w299695.w689939 31 (w299695.v791119 (k := 128) (hR.mono l1) ((w299695.Le.v570375 x1).add (w299695.Le.v514491 w838305)))
  rw [w299695.w579519] at this
  exact w299695.up this
end w228282.w580425
