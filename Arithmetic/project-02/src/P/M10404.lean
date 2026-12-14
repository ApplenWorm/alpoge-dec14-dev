module
public import P.M97412
public import P.M33750
public import P.M78429
public import P.M80188

@[expose] public section

noncomputable section
namespace w439130.V.w052580
open w439130.V.w618655 w439130.V.w214750 w596018

theorem w310975 {G : ℕ → ℕ} (hG : w767388 G) : Lift G (w126701 G) :=
  ⟨hG, fun b => by simpa using hG.w111181 (i := 1) (by norm_num) b⟩

theorem w766495 (generator : w362557)
    (comparison : w331302) {G : ℕ → ℕ} (hG : w767388 G) :
    w634834 (w126701 G) ∧ w926538 (w126701 G) := by
  have gb := hG.w858901 0 fun _ h => generator _ _ h
  have w364621 := hG.w858901 1 fun _ h => comparison _ _ h (gb.at hG 1)
  have top : ∀ b, (w126701 G)^[99 ^ 0] b ≤ w126701 G b := fun b => by
    rw [pow_zero, Function.iterate_one]
  exact ⟨(gb.next hG) _ top, (w364621.next hG) _ top⟩

theorem w277671 (generator : w362557) (comparison : w331302)
    (w667054 : w174938) (bound : w074897) (w961102 : w813242)
    (wedge : w486553) (w382262 : w179014) (points : w223250)
    (value : w961652) (w109543 : w011933) (w701540 : w211980)
    (w394067 : w313652) (weak : w056610.v689195) (w771921 : w056610.w564828) :
    w045188 := by
  obtain ⟨w942977, -, w731930⟩ := w701540
  obtain ⟨w648733, -, w684822⟩ := w394067
  have hw := w942977.w126701
  have hs := w648733.w126701
  obtain ⟨w356949, w969846⟩ := w766495 generator comparison w942977
  obtain ⟨w651824, w012838⟩ := w766495 generator comparison w648733
  have lw : v074912.v602443 w056610.w685127 := (w731930 _ fun b => by
    simpa [w056610.w685127] using w942977.w111181 (i := 0) (by norm_num) b).w505422.1
  have w222901 : v074912.v602443 w056610.w093235 := (w684822 _ fun b => by
    simpa [w056610.w093235] using w648733.w111181 (i := 0) (by norm_num) b).weak.w505422.1
  have f := w667054 w961102 wedge
  exact ⟨⟨w109543 _ w771921.1,
      (bound w382262 points value f _ _ (w310975 hs) w222901 w651824 w012838).1 w771921.2.1⟩,
    w109543 _ weak.1,
    (bound w382262 points value f _ _ (w310975 hw) lw w356949 w969846).2 weak.2.1⟩

theorem w712248 (model : w196949)
    (trdeg : w930427) (w072832 : w394570)
    (evaluation : w892421) (w563317 : w520654) (w109543 : w011933)
    (w701540 : w211980) (weak : w056610.v689195) : w384139 := by
  obtain ⟨w942977, -, w731930⟩ := w701540
  have hw := w942977.w126701
  have w505422 := (w731930 _ fun b => by simpa using w942977.w111181 (i := 0) (by norm_num) b).w505422
  exact ⟨w109543 _ weak.1, model trdeg w072832 evaluation w563317 _ _ (w310975 hw)
    w505422.1 w505422.2.2.2.2.2.2.2.1 w505422.2.2.1 weak.2.2.2.1⟩

theorem w943715 (sized : w087309) (w140197 : w246217)
    (rank : w840435) (w870684 : w641662) (dense : w360520)
    (parameters : w890880) (w851182 : w419899)
    (h : w045188) : w316916 :=
  w851182 (sized w140197 rank w870684 dense parameters) _ h.1.2

theorem w201781 (w851182 : w218008)
    (h : w384139) : w342689 :=
  w851182 _ h.2

end w439130.V.w052580
