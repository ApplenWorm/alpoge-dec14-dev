module
public import P.M49734
public import P.M89147
public import P.M80595
public import P.M25857

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open w439130.V.w618655
open scoped Polynomial.Bivariate

namespace w439130.w250134

namespace w433795

variable {s : w119141} {d : ℕ} {la : s.σ.Γ → w566519 s.σ.g d} {X : w194980 s.σ.g d}
  {e : Fin (w738265 s.σ.g d) → X.K} {C : w433795 la X e} {J : ℝ} {G : ℕ → ℕ} {b : ℕ}
  (hG : w767388 G) (hs : s.w841495 b) (h : C.v452669 J b)
  {A B : s.σ.Γ} {P : w001041 X.F} (hP : C.w542772 A B P)
include hG hs h

theorem v452669.w978489 {f : w962455 s.σ.g → X.K} {t : w201712 s X.F} (ht : C.w200862 f t)
    (hf : ∀ a, X.w854440 J e (la s.σ.w827718) a.1.1 b (f a)) (A : s.σ.Γ) (a : w962455 s.σ.g) :
    (w438057 X.F J).w284285.size (t.w136368 A (s.basis a) %ₘ t.w399135 A) ≤ w126701^[4] G b := by
  rw [ht.w399135 A]
  set N := t.w136368 A (s.basis a)
  have hu : aevalAeval (C.w940468 A) (C.w225255 A) N = (C.v761929 (.inl A)).triv a.1.1 (f a) := by
    have h1 := ht.w136368 A a
    obtain ⟨-, hinv⟩ := C.w933641 (.inl A)
    change _ = f a * (C.v969489 A ^ s.σ.w095456 * w093574 X.F (C.w940468 A) X.x) ^ a.1.1
    change w093574 X.F (C.w940468 A) X.x * w093574 X.F X.x (C.w940468 A) = 1 at hinv
    calc aevalAeval (C.w940468 A) (C.w225255 A) N
        = aevalAeval (C.w940468 A) (C.w225255 A) N *
            (w093574 X.F (C.w940468 A) X.x * w093574 X.F X.x (C.w940468 A)) ^ a.1.1 := by
          rw [hinv, one_pow, mul_one]
      _ = (aevalAeval (C.w940468 A) (C.w225255 A) N * w093574 X.F X.x (C.w940468 A) ^ a.1.1) *
            w093574 X.F (C.w940468 A) X.x ^ a.1.1 := by ring
      _ = f a * C.v969489 A ^ (a.1.1 * s.σ.w095456) * w093574 X.F (C.w940468 A) X.x ^ a.1.1 := by rw [h1]
      _ = _ := by rw [mul_pow, ← pow_mul, mul_comm s.σ.w095456]; ring
  have hk : a.1.1 ≤ G^[5] b := w112956 hG (i := 0) hs.model.w236986 a.1
  have w957859 : b ≤ G^[5] b := hG.w016201 5 b
  have w789389 := v452669.triv hG (hs.mono w957859) (h.mono w957859) A (.inl A) hk ((hf a).mono w957859)
  have hH := hG.w812168 3
  have h5 : G^[5] b ≤ w126701^[3] G b := hG.w775925 (k := 1) (hG.w033403 (n := 5) (by norm_num) le_rfl) (by norm_num)
  have hmono : w126701^[3] G (G^[5] b) ≤ (w126701^[3] G)^[2] b := by
    exact hH.1 h5
  have w740289 : C.w788913 J A ((w126701^[3] G)^[2] b) (aevalAeval (C.w940468 A) (C.w225255 A) N) := by
    rw [hu]
    exact w789389.mono hmono
  have w418967 := v452669.w442049 hG (h.mono (hH.w016201 2 b)) (C.w612811 A N) w740289
  exact hG.w219179 (n := 3) (by norm_num) (hG.w970934 (k := 1) (by norm_num) w418967)

include hP

theorem v452669.w577012 : (w438057 X.F J).w284285.size P.w294514 ≤ w126701^[5] G b := by
  have hH := hG.w812168 4
  have hn : (w438057 X.F J).v185148.size P.n ≤ (w126701^[4] G)^[1] b :=
    hG.w775925 (k := 1) (v452669.w020216 hG hs h hP) (by norm_num)
  have hpn : (w438057 X.F J).v185148.size (P.w474787 ^ s.w441915) ≤ (w126701^[4] G)^[1] b :=
    v452669.w305308 hG hs h hP
  have hden : (w438057 X.F J).w284285.size P.den ≤ (w126701^[4] G)^[1] b :=
    hG.w775925 (k := 2) (v452669.w672143 hG h hP) (by norm_num)
  have hnum : (w438057 X.F J).w284285.size P.num ≤ (w126701^[4] G)^[1] b :=
    hG.w775925 (k := 2) (v452669.w086484 hG h hP) (by norm_num)
  have hE : (w438057 X.F J).w284285.size (C.G A) ≤ (w126701^[4] G)^[1] b := hG.w150563 4 (h.w399135 A)
  have hW := (w438057 X.F J).w327486 hH hE hden hnum
  have hp := (w438057 X.F J).v185148.v904578 hH hn hpn
  have hx : w698571 X.F J (C.w940468 A) (C.w225255 A) ((w126701^[4] G)^[1 + 1] b) (C.w940468 A) :=
    w698571.left hH
  have ha := w698571.aeval hH hx hp
  have hw : w698571 X.F J (C.w940468 A) (C.w225255 A) ((w126701^[4] G)^[1 + 20] b)
      (aevalAeval (C.w940468 A) (C.w225255 A) (w134753 (C.G A) P.den P.num)) :=
    w698571.eval hW
  have hd := w698571.v964276 hH (w698571.up hH ha (by norm_num : 1 + 1 + 5 ≤ 1 + 20)) hw
  have w418967 := v452669.w442049 hG (h.mono (hH.w016201 _ b)) hP.wronskian hd
  exact hG.w219179 (n := 1 + 20 + 1 + 1) (by norm_num) (hG.w970934 (k := 1) (by norm_num) w418967)

theorem v452669.w991352 (hm : (C.w778860 A B).Monic) : (w438057 X.F J).v185148.size P.a ≤ w126701^[5] G b := by
  have hH := hG.w812168 4
  have w295639 : (P.w474787 ^ s.w441915).Monic := by
    rw [hP.w709072]
    exact hm.pow _
  have hn : (w438057 X.F J).v185148.size P.n ≤ (w126701^[4] G)^[1] b :=
    hG.w775925 (k := 1) (v452669.w020216 hG hs h hP) (by norm_num)
  have hpn : (w438057 X.F J).v185148.size (P.w474787 ^ s.w441915) ≤ (w126701^[4] G)^[1] b :=
    v452669.w305308 hG hs h hP
  exact hG.w219179 (n := 1 + 16) (by norm_num) (w947560 hH w295639 hP.degree_lt hP.w096180 hpn hn)

end w433795

end w439130.w250134
