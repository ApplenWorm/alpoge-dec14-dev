import P.M74246
import P.M08194
import P.M41443
import P.M17294
import P.M37072

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w816080
open w357961 w357961.w075803 w903466 w439130.E.v208099 w439130.E.v307400
open w439130.G (w036615 w536022)

theorem w361173 (w920829 : w920055) (ref : w826191) (good : w097616) (w502884 : w969002) (top : w666924)
    (w464261 : w518398) (small : w817415) (w617739 : w310860) (w381272 : w752900) (w727026 : w986850) :
    w734734 := by
  intro A d n ι _ _ K dep τ hK sh w867326 M hc hM hM'
  obtain ⟨R⟩ := ref K dep τ hK sh
  obtain ⟨q, m, hq, w631263, clean⟩ := good K dep τ hK sh R w867326 M hc hM hM'
  obtain ⟨w382937, mv, w252789, off⟩ := w727026 K dep τ hK.num sh R q m hq
  have r := w920829 K dep τ hK.num sh
  have w938749 : ∀ β, (v115716 K dep ∘ v929462 K dep τ) (β, true) + K.w922789 ≤ (v115716 K dep ∘ v929462 K dep τ) (β, false) := fun β => by
    have e := r.w839370 β _ (r.w825512 (G.w036615.v153197 β)).2.1
    have w513829 : 0 ≤ K.J := le_trans (by positivity) hK.num.w144903
    have h₁ : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := by positivity
    have h₂ : 0 ≤ (v153280 K τ (G.w036615.v153197 β) : ℝ) * K.L := by unfold v479324.L; positivity
    change K.w922789 + K.w922789 ≤ v115716 K dep (w473205 K dep β (v153280 K τ (G.w036615.v153197 β)))
    linarith [hK.num.w846178.2.2.2.1]
  refine ⟨⟨q, R.v749107 q m, R.F, v115716 K dep ∘ v929462 K dep τ, fun l => m * v153280 K τ l, mv, hq.mem,
    ((A.pl q).w453492 _ 0).2.1, R.w495615, fun α => r.size _, w938749, w382937, w252789, fun z hz => (off z hz).2,
    (w502884 K dep τ hK.num sh R q m hq).2.2, top K dep τ hK.num sh R q m hq, w464261 K dep τ hK.num sh R q m hq,
    small K dep τ hK.num sh R q m hq⟩, w631263, fun ω hω hτ => ⟨R.w752587 q m ω, ((A.pl q).w453492 _ 0).2.1,
    w617739 K dep τ hK.num sh R q m hq ω hτ (clean ω hω), fun z hz supp =>
      w381272 K dep τ hK.num sh R q m hq ω z _ supp (off z hz).1⟩⟩

theorem w319698 (w763812 : w682959) (st : w836271) {A : v746865} {d : v622112 A} {T : w673368} {S : w143928 d T.n} {b C m Q' : ℕ}
    {J t : ℝ} {s : w560388.w816080} (pre : v930451 S b C J t (100 * m ^ 3)) (hyp : w541061.v724991 T s m)
    (tol : (100 * m ^ 3) ^ 12 ≤ Q') : w541061.w436298 T s m Q' J := by
  have w814129 : w614892 := st.w814129 w763812
  have w758559 : w514786 := st.w758559 w763812 w814129
  have w634836 : w199026 := st.w634836 w763812 w814129 w758559
  have w667653 : w184503 := st.w667653 w763812 w814129 w758559
  have w632069 : w226893 := st.w632069 w763812 w814129 w758559
  have w223887 : w357589 := st.w223887 w763812
  have w806775 : w749415 := st.w806775 w763812 w223887
  have w693471 : w447936 := st.w693471 w763812
  have w400779 : w035077 := st.w400779 w763812 w223887
  have w433432 : w511673 := st.w433432 w763812
  have w679892 : w584462 := st.w679892 w763812
  have w257786 : w451254 := st.w257786 w763812 w679892
  have w345452 : w056097 := st.w345452 w763812
  have w868444 : w473098 := st.w868444 w763812 w806775 w693471 w400779
  have upperBound : v549297 := st.upperBound w763812
  have w190135 : w040720 := st.w190135 w763812
  have w850199 : w920055 := st.w850199 w763812
  have w497169 : w094936 := st.w497169 w763812 w850199
  have w514295 : w976163 := st.w514295 w763812 w850199
  have w322754 : w170012 := st.w322754 w763812 w850199 w514295
  have w915770 : w826191 := st.w915770 w763812 w850199 w806775
  have w664530 : w097616 := st.w664530 w763812 w850199 w223887 w868444
  have w572488 : w033646 := st.w572488 w763812 w850199 w345452
  have w680446 : w969002 := st.w680446 w763812 w850199 w514295 w806775 w693471 w400779 w345452 w572488
  have w187365 : w608936 := st.w187365 w763812 w850199 w497169 w693471
  have w706993 : w983002 := st.w706993 w763812 w680446
  have w623706 : w666924 := st.w623706 w763812 w223887 w680446 w187365 w706993
  have w930478 : w518398 := st.w930478 w763812 w850199 w514295 w322754 w806775 w693471 w400779
  have w384570 : w817415 := st.w384570 w763812 w850199 w497169 w433432 w680446
  have w235250 : w310860 := st.w235250 w763812 w850199 w514295 w806775 w693471 w400779
  have w577953 : w752900 := st.w577953 w763812 w850199 w806775 w693471 w400779 w679892
  have w430959 : w986850 := st.w430959 w763812 w850199 w497169 w433432
  have w476028 : w399013 := st.w476028 w763812
  have w641850 : w167966 := st.w641850 w763812
  have w174446 : w815743 := st.w174446 w763812 w641850
  have w343190 : w505454 := st.w343190 w763812 w850199 w514295 w223887 w806775 w693471 w400779
  have w190585 : w600893 := st.w190585 w763812 w223887 w806775
  have w061185 : w195148 := st.w061185 w763812 w850199 w514295 w806775 w693471 w400779 w223887 w190585
  have w678402 : w973191 := st.w678402 w763812 w514295 w223887 w641850
  have w267716 : w899548 := st.w267716 w763812
  have w855470 : w977764 := st.w855470 w763812 w850199 w693471 w267716
  have w791201 : w610055 := st.w791201 w763812 w806775 w257786 w678402 w267716
  have w907312 : w609265 := st.w907312 w763812 w174446 w855470 w791201
  have w060396 : w332726 := st.w060396 w763812 w223887 w806775 w907312 upperBound
  have corner : v363350 := st.corner w763812 w850199 w806775 w693471 w400779
  have w295837 : w188647 := st.w295837 w763812 w223887 w476028 w907312
  have w751383 : w862060 := st.w751383 w763812 w855470 w791201
  have congruence : v567216 := st.congruence w763812 w850199 w514295 w223887 w806775 w257786 w343190 w678402 w855470 w791201
  have liouville : Liouville := st.liouville w763812 w850199 w806775 w257786 w693471 w400779 w190135 w907312 w060396 corner
  have reduction : v760493 := st.reduction w763812 w850199 w693471 w855470 w791201
  have w968613 : w650215 := st.w968613 w763812
  have w686176 : w110496 := st.w686176 w763812
  have w490001 : w470420 := st.w490001 w763812 w968613 w686176
  have w595100 : w734734 := w361173 w850199 w915770 w664530 w680446 w623706 w930478
    w384570 w235250 w577953 w430959
  have w255193 : w369582 := st.w255193 w763812 w968613 w686176 w641850 w595100 w061185 w295837 w751383 congruence liouville reduction w490001
  exact w255193 T (w997149 S b J t (100 * m ^ 3)) s m Q' ⟨w758559 _ _ _ _ _ _ pre, w634836 _ _ _ _ _ _ pre,
    w667653 _ _ _ _ _ _ pre, w632069 _ _ _ _ _ _ pre⟩ hyp rfl tol

theorem w787507 {T : w673368} {s : w560388.w816080} {m : ℕ} (hyp : w541061.v724991 T s m) :
    T.n ≤ m ∧ 0 < T.n ∧ 100 ≤ 100 * m ^ 3 ∧ T.n ≤ 100 * m ^ 3 := by
  have nm : T.n ≤ m := hyp.wf.card.2.1.trans hyp.k
  have m1 : 1 ≤ m := hyp.wf.card.2.2.trans_le hyp.k
  have n0 : 0 < T.n := let ⟨l⟩ := hyp.wf.ne; (hyp.wf.dep l).1.trans_le (hyp.wf.dep l).2
  have w894543 : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
  exact ⟨nm, n0, by omega, by omega⟩

theorem w598768 (model : w016441) (w763812 : w682959) (st : w836271) : w541061.w470919 w933082 := by
  obtain ⟨w097175⟩ := model
  obtain ⟨A⟩ := w811547 w097175
  obtain ⟨d⟩ := w378748 A
  intro T s m wf tau hk hA he hN hmN J w513829
  have hyp : w541061.v724991 T s m := ⟨wf, tau, hk, hA, he, hN, hmN⟩
  obtain ⟨nm, n0, hQ, w824767⟩ := w787507 hyp
  obtain ⟨t₁, t₂, t₃⟩ := st.w901489 w763812 T.n m J nm w513829
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w243037, w499190, -⟩ := w763812.w454235
  obtain ⟨W, rfl, -⟩ := w243037 d 2000 2000 (w785088.w196616 d) (by norm_num) T.n J t₁
  obtain ⟨s₁, s₂⟩ := st.w247256 w763812 T.n W.b W.C _ W.c₀ W.J W.t W.w886819 hQ w824767 t₂
  obtain ⟨S, num, sizes, c₀, -⟩ := w499190 W _ s₁ s₂
  exact w319698 w763812 st ⟨num, c₀ ▸ W.w886819, hQ, n0, w824767, t₂, sizes⟩ hyp t₃

end w439130.E.w816080
