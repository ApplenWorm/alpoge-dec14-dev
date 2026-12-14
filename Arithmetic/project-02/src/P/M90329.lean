module
public import P.M42218
public import P.M92352
public import P.M06574
public import P.M75205

@[expose] public section

noncomputable section

open w357961 w563048.V w655421 Polynomial IntermediateField Module w439130.w250134.w274735
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

variable {s : w119141} {A : Type} [CommRing A] {p : ℕ} [Fact p.Prime]

def w001041.w041425 (P : w001041 A) (b : w201712 s A) (c : s.σ.Γ) (e : ℕ) {T : Type} [CommRing T]
    (g : A →+* w274735 p T) : w014759 p T where
  G := (b.w399135 c).map (mapRingHom g)
  num := P.num.map (mapRingHom g)
  den := P.den.map (mapRingHom g)
  n := P.n.map (w038842.comp g)
  m := (P.w474787 ^ e).map (w038842.comp g)
  a := P.a.map (w038842.comp g)
  U := P.w294514.map (mapRingHom (w038842.comp g))

def w001041.w061338 (P : w001041 A) (b : w201712 s A) (c : s.σ.Γ) (i j : w962455 s.σ.g) (m r : ℕ) :
    A[X][Y] :=
  (b.w136368 c (s.basis i) %ₘ b.w399135 c) ^ m * (b.w136368 c (s.basis j) %ₘ b.w399135 c) * P.w826713 ^ r

variable {b : w201712 s A} {P : w001041 A} {c c' : s.σ.Γ} {e : ℕ} {x : w281707 p A}

private theorem w463867 (x : w281707 p A) (Q : A[X][Y]) :
    w333576 (Q.map (mapRingHom x.v139867)) = Q.map (mapRingHom x.v711957) := by
  rw [w333576, Polynomial.map_map, mapRingHom_comp, x.w925993]

namespace w574486

variable (C : w574486 b x) (c : s.σ.Γ)

private theorem w209305 : C.M.red (C.w608014.w667821 c).x = (b.w560990 x.v711957).w612997 C.w482450 c := by
  rw [C.w608014.w090643, w574486.w151639, C.w068554, C.w374367]

private theorem w793237 : C.M.red (C.w608014.w667821 c).y = (b.w560990 x.v711957).w202729 C.w482450 c := by
  rw [C.w608014.w130386, w574486.w151639, C.w068554, C.w374367]

private theorem w476307 : w333576 (C.w608014.w667821 c).G = (b.w560990 x.v711957).w399135 c := by
  rw [C.w608014.w820473, v088177.w200209, w574486.w151639]

end w574486

private theorem w574486.w705057 (C : w574486 b x) (c c' : s.σ.Γ) :
    IsUnit (aevalAeval (C.w608014.w667821 c).x (C.w608014.w667821 c).y ((b.w560990 x.v139867).w136368 c (s.σ.s c' 0))) := by
  obtain ⟨κ, -, w573381⟩ := C.w608014.w188078 c
  have hu := C.w608014.w992524 c'
  rw [show v088177.w186083 (b.w560990 x.v139867).core C.M.coord C.z (c', 0) =
    aevalAeval C.M.coord C.z (v088177.w872776 (b.w560990 x.v139867).core (s.σ.s c' 0)) from rfl, w573381] at hu
  exact isUnit_of_mul_isUnit_left hu

theorem w001041.w776169.w977875 (h : P.w776169 b c c' e) (he : 0 < e) (C : w574486 b x) :
    (P.w041425 b c e x.v139867).w009652 (C.w608014.w667821 c) (C.w608014.w667821 c') := by
  have hn : (P.w041425 b c e x.v139867).n = (P.w560990 x.v711957).n := by
    show P.n.map (w038842.comp x.v139867) = P.n.map x.v711957
    rw [x.w925993]
  have hr := h.map x.v711957
  refine ⟨(w201712.w034425 b _ c).symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [C.w209305, C.w793237, C.w476307]
    exact (b.w560990 x.v711957).w717078 C.w482450 c
  · set u := (C.w608014.w667821 c).x
    set v := (C.w608014.w667821 c).y
    obtain ⟨q, hq⟩ := (h.map x.v139867).fraction
    have hz : aevalAeval u v ((b.w560990 x.v139867).w399135 c) = 0 := (C.w608014.w667821 c).aeval_eq_zero
    have e1 := congrArg (aevalAeval u v) hq
    rw [map_mul, hz, zero_mul, map_sub, map_mul, map_mul, sub_eq_zero] at e1
    have hx := C.w608014.w253531 c c'
    refine (C.w705057 c c').mul_left_cancel ?_
    show _ * (_ * aevalAeval u v (P.w560990 x.v139867).den) = _ * aevalAeval u v (P.w560990 x.v139867).num
    rw [← e1, ← mul_assoc, mul_comm (aevalAeval u v _) (C.w608014.w667821 c').x]
    exact congrArg (· * _) hx
  · exact (h.w880696.v730958.pow e).map _
  · rw [hn]
    exact hr.nonzero.v915263
  · simpa [w001041.w041425] using Polynomial.map_dvd (w038842.comp x.v139867) h.w096180
  · intro Q hQx w398051
    rw [C.w209305] at hQx w398051
    rw [hn] at w398051
    unfold w038900.w767388
    rw [C.w209305, C.w793237, C.w476307]
    exact hr.w826018 C.w482450 hQx w398051
  · intro Q hQ
    rw [C.w209305, hn] at hQ
    unfold w038900.w767388
    rw [C.w209305, C.w793237, C.w476307]
    exact hr.w733816 C.w482450 he hQ
  · rw [C.w209305, C.w793237]
    obtain ⟨q, hq⟩ := hr.wronskian
    have hz := ((b.w560990 x.v711957).w717078 C.w482450 c).aeval_eq_zero
    have e1 := congrArg (aevalAeval ((b.w560990 x.v711957).w612997 C.w482450 c)
      ((b.w560990 x.v711957).w202729 C.w482450 c)) hq
    simp only [map_sub, map_mul, hz, zero_mul, sub_eq_zero, aevalAeval_C] at e1
    dsimp only [w001041.w041425]
    rw [w463867, w463867, w463867, x.w925993,
      ← w201712.w034425]
    rw [w001041.w740430] at e1
    simpa [w001041.w560990, Polynomial.map_pow, map_mul, aevalAeval_C] using e1

private theorem w685116 {K : Type} [Field K] {w233073 sj w706241 w887069 d gy u w733626 : K} {wi w685206 m r k : ℕ}
    (hd : d ≠ 0) (ha : w706241 * d ^ wi = w233073 * gy ^ (wi * k)) (hb : w887069 * d ^ w685206 = sj * gy ^ (w685206 * k))
    (w920755 : gy ^ k * u = w733626) (hm : wi * m + w685206 = r) :
    w233073 ^ m * sj / d ^ r * w733626 ^ r = w706241 ^ m * w887069 * u ^ r := by
  rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hd), ← w920755]
  calc w233073 ^ m * sj * (gy ^ k * u) ^ r = (w233073 * gy ^ (wi * k)) ^ m * (sj * gy ^ (w685206 * k)) * u ^ r := by
        rw [← hm]; ring
    _ = (w706241 * d ^ wi) ^ m * (w887069 * d ^ w685206) * u ^ r := by rw [ha, hb]
    _ = w706241 ^ m * w887069 * u ^ r * d ^ r := by rw [← hm]; ring

theorem w001041.w776169.w609014 (h : P.w776169 b c c' e) (he : 0 < e) (C : w574486 b x)
    {i j : w962455 s.σ.g} {m : ℕ} (hm : i.1.1 * m + j.1.1 = p + 1) :
    C.w309539 i j m = (P.w041425 b c e x.v139867).v080867
      ((P.w061338 b c i j m (p + 1)).map (mapRingHom x.v711957)) (p + 1) := by
  classical
  have hG : (b.w399135 c).Monic := v088177.w024196 b.core c
  have hB : (P.w061338 b c i j m (p + 1)).map (mapRingHom x.v711957) =
      ((b.w560990 x.v711957).w136368 c (s.basis i) %ₘ (b.w560990 x.v711957).w399135 c) ^ m *
        ((b.w560990 x.v711957).w136368 c (s.basis j) %ₘ (b.w560990 x.v711957).w399135 c) *
          (P.w560990 x.v711957).w826713 ^ (p + 1) := by
    simp only [w001041.w061338, Polynomial.map_mul, Polynomial.map_pow, map_modByMonic _ hG,
      w201712.w376797, w201712.w034425]
    rfl
  have hn : ∀ t : C.w482450.K, aeval t (P.w041425 b c e x.v139867).n = aeval t (P.w560990 x.v711957).n := by
    intro t
    show aeval t (P.n.map (w038842.comp x.v139867)) = aeval t (P.n.map x.v711957)
    rw [x.w925993]
  have hp2 := (Fact.out : p.Prime).two_le
  unfold w574486.w309539
  refine C.family.w812290 C.w608014.w346957 (h.w977875 he C) ?_ (by omega) ?_
  · rw [C.w068554]
    exact C.v014250 hm
  rw [C.w209305, C.w793237, C.w068554, hB, hn]
  obtain ⟨q, hq⟩ := (h.map x.v711957).polar
  have hsep := (b.w560990 x.v711957).w605801 C.w482450
  have hd := (w646193 hsep).1 (C.w482450.w630916.w667821 c).w346957
  have ha := (b.w560990 x.v711957).w092715 C.w482450 c i
  have hb := (b.w560990 x.v711957).w092715 C.w482450 c j
  have hz := ((b.w560990 x.v711957).w717078 C.w482450 c).aeval_eq_zero
  have w245098 : ∀ N : (w080701.w702044 p)[X][Y],
      aevalAeval ((b.w560990 x.v711957).w612997 C.w482450 c) ((b.w560990 x.v711957).w202729 C.w482450 c)
        (N %ₘ (b.w560990 x.v711957).w399135 c) =
      aevalAeval ((b.w560990 x.v711957).w612997 C.w482450 c) ((b.w560990 x.v711957).w202729 C.w482450 c) N := by
    intro N
    rw [modByMonic_eq_sub_mul_div N ((b.w560990 x.v711957).w399135 c), map_sub, map_mul, hz, zero_mul, sub_zero]
  have w920755 := congrArg
    (aevalAeval ((b.w560990 x.v711957).w612997 C.w482450 c) ((b.w560990 x.v711957).w202729 C.w482450 c)) hq
  simp only [map_sub, map_mul, map_pow, hz, zero_mul, sub_eq_zero, aevalAeval_C] at w920755
  simp only [map_mul, map_pow, w245098]
  exact w685116 hd ha hb w920755 hm

end w439130.w250134
