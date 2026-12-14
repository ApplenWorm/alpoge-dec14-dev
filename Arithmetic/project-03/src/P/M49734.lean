module
public import P.M80922
public import P.M90485
public import P.M37270
public import P.M00066
public import P.M37099

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open w439130.V.w618655
open scoped Polynomial.Bivariate

namespace w439130.w250134

namespace w433795

variable {s : w119141} {d : ℕ} {la : s.σ.Γ → w566519 s.σ.g d} {X : w194980 s.σ.g d}
  {e : Fin (w738265 s.σ.g d) → X.K} {C : w433795 la X e} {J : ℝ} {G : ℕ → ℕ} {b : ℕ}

private theorem w765632 {H : ℕ → ℕ} (hH : w767388 H) {i : ℕ} {A : s.σ.Γ} {N : X.F[X][Y]} {u : X.K}
    (hE : (w438057 X.F J).w284285.size (C.G A) ≤ H^[i] b) (hN : C.w169129 A N u)
    (hu : C.w788913 J A (H^[i] b) u) : (w438057 X.F J).w284285.size N ≤ H^[i + 60] b := by
  have w795580 : N.degree < (C.G A).natDegree := by
    rw [(C.w400542 A).v416253 s.σ.two_le]
    exact hN.degree_lt
  have hu' : w698571 X.F J (C.w940468 A) (C.w225255 A) (H^[i] b)
      (aevalAeval (C.w940468 A) (C.w225255 A) N) := by
    rw [hN.eq]
    exact hu
  exact w309741.w075540 hH (C.w400542 A).w342427 hE w795580 hu'

variable (hG : w767388 G) (hs : s.w841495 b) (h : C.v452669 J b)
  {A B : s.σ.Γ} {P : w001041 X.F} (hP : C.w542772 A B P)
include hG hs h

omit hs in
theorem v452669.w442049 {N : X.F[X][Y]} {u : X.K} (hN : C.w169129 A N u) (hu : C.w788913 J A b u) :
    (w438057 X.F J).w284285.size N ≤ w126701 G b :=
  hG.w033403 (n := 0 + 60) (by norm_num) (w765632 hG (i := 0) (h.w399135 A) hN hu)

include hP

omit hs in
theorem v452669.w086484 : (w438057 X.F J).w284285.size P.num ≤ w126701^[2] G b := by
  have hH := hG.w812168 1
  have h1 : C.w788913 J A ((w126701^[1] G)^[1] b) (C.v969489 A) := h.v969489 hG A A
  have h0 : C.w788913 J A ((w126701^[1] G)^[1] b) (C.w975593 A B 1) := (h.ratio A B 1).mono (hH.v558824 1 le_rfl)
  have hE : (w438057 X.F J).w284285.size (C.G A) ≤ (w126701^[1] G)^[2] b := hH.v558824 2 (h.w399135 A)
  exact hG.w219179 (k := 1) (n := 2 + 60) (by norm_num)
    (w765632 hH hE hP.num (w698571.mul hH h0 h1))

omit hs in
theorem v452669.w672143 : (w438057 X.F J).w284285.size P.den ≤ w126701^[2] G b := by
  have hH := hG.w812168 1
  have h1 : C.w788913 J A ((w126701^[1] G)^[1] b) (C.v969489 A) := h.v969489 hG A A
  have h0 : C.w788913 J A ((w126701^[1] G)^[1] b) (C.w975593 A B 0) := (h.ratio A B 0).mono (hH.v558824 1 le_rfl)
  have hE : (w438057 X.F J).w284285.size (C.G A) ≤ (w126701^[1] G)^[2] b := hH.v558824 2 (h.w399135 A)
  exact hG.w219179 (k := 1) (n := 2 + 60) (by norm_num)
    (w765632 hH hE hP.den (w698571.mul hH h0 h1))

theorem v452669.w020216 : (w438057 X.F J).v185148.size P.n ≤ w126701 G b := by
  rw [hP.n_eq]
  have hpd : s.σ.w095456 ≤ G^[0 + 3] b := hs.model.w292778 (i := 0) hG
  have hE : (w438057 X.F J).w284285.size (C.G A) ≤ G^[3] b := hG.v558824 3 (h.w399135 A)
  have hd : (w438057 X.F J).v185148.size (C.w739387 A) ≤ G^[3 + 9] b := (w438057 X.F J).w395765 hG hpd hE
  have hk : s.w441915 ≤ G^[3 + 9] b := hG.up (hs.w807328 (i := 0) hG) (by norm_num)
  exact hG.w033403 (n := 3 + 9 + 1) (by norm_num) ((w438057 X.F J).v185148.v049081 hG hd hk)

theorem v452669.w241585 : (w438057 X.F J).w284285.size P.w826713 ≤ w126701^[2] G b := by
  have hH := hG.w812168 1
  have hn : (w438057 X.F J).v185148.size P.n ≤ (w126701^[1] G)^[1] b := h.w020216 hG hs hP
  have hx : C.w788913 J A ((w126701^[1] G)^[0 + 1] b) (C.w940468 A) := w698571.left hH
  have ha := w698571.aeval hH hx hn
  have hpd : s.σ.w095456 ≤ (w126701^[1] G)^[1] b :=
    hG.w033403 (n := 0 + 3) (by norm_num) (hs.model.w292778 (i := 0) hG)
  have h1 : C.w788913 J A ((w126701^[1] G)^[1] b) (C.v969489 A) := h.v969489 hG A A
  have hp := w698571.pow hH h1 hpd
  have hq := w698571.v964276 hH ha (hp.up hH (by norm_num))
  have hE : (w438057 X.F J).w284285.size (C.G A) ≤ (w126701^[1] G)^[1 + 5 + 1] b := hH.v558824 _ (h.w399135 A)
  exact hG.w219179 (k := 1) (n := 1 + 5 + 1 + 60) (by norm_num) (w765632 hH hE hP.polar hq)

theorem v452669.w590820 : (w438057 X.F J).w284285.size P.χ ≤ w126701^[3] G b := by
  rw [hP.eqn]
  have hH := hG.w812168 2
  have w246939 : w126701 G b ≤ (w126701^[2] G)^[1] b := hG.w775925 (k := 1) le_rfl (by norm_num)
  have hpd : s.σ.w095456 ≤ (w126701^[2] G)^[1] b :=
    (hG.w033403 (n := 0 + 3) (by norm_num) (hs.model.w292778 (i := 0) hG)).trans w246939
  have h0 : C.w788913 J A ((w126701^[2] G)^[1] b) (C.w975593 A B 0) := (h.ratio A B 0).mono (hH.v558824 1 le_rfl)
  have h1 : C.w788913 J A ((w126701^[2] G)^[1 + 1] b) (C.v969489 B) := (h.v969489 hG A B).mono (w246939.trans (hH.up le_rfl (by norm_num)))
  have hu : C.w788913 J A ((w126701^[2] G)^[1 + 1 + 1] b) (C.w167766 A B) :=
    w698571.mul hH (w698571.pow hH h0 hpd) h1
  have hb : b ≤ (w126701^[2] G)^[3] b := hH.v558824 3 le_rfl
  have hc := v452669.w920124 hG (hs.mono hb) (h.mono hb) (.inl A) hu (C.w933101 A B).1
  exact hG.w219179 (k := 2) (n := 3 + 1) (by norm_num) (hG.w970934 (k := 2) le_rfl hc)

theorem v452669.w305308 : (w438057 X.F J).v185148.size (P.w474787 ^ s.w441915) ≤ w126701^[4] G b := by
  have hH := hG.w812168 3
  have hχ : (w438057 X.F J).w284285.size P.χ ≤ (w126701^[3] G)^[1] b := h.w590820 hG hs hP
  have hc0 : (w438057 X.F J).v185148.size (P.χ.coeff 0) ≤ (w126701^[3] G)^[1 + 1] b :=
    (w438057 X.F J).v185148.w940624 hH hχ 0
  have hc : (w438057 X.F J).size P.lcInv ≤ (w126701^[3] G)^[1 + 1 + 1] b := by
    rw [hP.lcInv, w433795.w829919, w190876, ← hP.eqn]
    exact (w438057 X.F J).w940624 hH hc0 _
  have hm : (w438057 X.F J).v185148.size P.w474787 ≤ (w126701^[3] G)^[3 + 1] b :=
    (w438057 X.F J).v185148.v904578 hH ((w438057 X.F J).w655083 hH hc) (hc0.trans (hH.up le_rfl (by norm_num)))
  have hk : s.w441915 ≤ (w126701^[3] G)^[3 + 1] b :=
    hH.up (i := 1) (hG.w775925 (k := 1)
      (hG.w033403 (n := 0 + 5) (by norm_num) (hs.w807328 (i := 0) hG)) (by norm_num)) (by norm_num)
  exact hG.w219179 (k := 3) (n := 3 + 1 + 1) (by norm_num) ((w438057 X.F J).v185148.v049081 hH hm hk)

end w433795

end w439130.w250134
