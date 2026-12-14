module
public import P.M58130
public import P.M00009
public import P.M06574

@[expose] public section

noncomputable section

open w439130.V.w618655 Polynomial
open scoped Polynomial.Bivariate

namespace w439130.w250134

private theorem w998010 {T : Type} [CommRing T] {n : ℕ} {q : T[X]} (h : w829881 n q) (e : ℕ) :
    w829881 (n * e) (q ^ e) := by
  refine ⟨?_, ?_⟩
  · rw [mul_comm, coeff_pow_of_natDegree_le h.2, h.1, one_pow]
  · exact natDegree_pow_le.trans ((Nat.mul_le_mul_left e h.2).trans_eq (mul_comm e n))

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {ν : v100803 R} {π : R →+* A} {ρ : R →+* B}
  {G : ℕ → ℕ} (hG : w767388 G) {i b : ℕ} {s : w119141}
include hG

theorem w405588.w561992 (h : w405588 ν (G^[i + 60] b) π ρ) (hs : s.w841495 (G^[i] b)) {u : w201712 s R}
    (hu : u.w841495 ν (G^[i] b)) {P : w001041 R} (hP : P.w841495 ν (G^[i] b)) {c c' : s.σ.Γ} {e : ℕ}
    (he : e ≤ G^[i] b) (H : (P.w560990 ρ).w776169 (u.w560990 ρ) c c' e) :
    (P.w560990 π).w776169 (u.w560990 π) c c' e := by
  have hpd : s.σ.w095456 ≤ G^[i + 3] b := hs.model.w292778 hG
  have hE (d : s.σ.Γ) : ν.w284285.size (u.w399135 d) ≤ G^[i + 10] b := hu.w101137 hG hs d
  have hN (t : s.σ.w380327) : ν.w284285.size (u.w136368 c t) ≤ G^[i + 10] b := hu.w220935 hG hs c t
  have hnorm : ν.v185148.size P.w474787 ≤ G^[i + 2] b := hP.w020725 hG
  have hm : (u.w399135 c).Monic := v088177.w024196 u.core c
  have w214820 {T : Type} [CommRing T] (f : R →+* T) :
      (u.w560990 f).w399135 = fun d => (u.w399135 d).map (mapRingHom f) :=
    funext (w201712.w034425 u f)
  have w854262 {T : Type} [CommRing T] (f : R →+* T) :
      (u.w560990 f).w136368 c = fun t => (u.w136368 c t).map (mapRingHom f) :=
    funext (w201712.w376797 u f c)
  have hD {x : R[X][Y]} (hx : ν.w284285.size x ≤ G^[i + 40] b)
      (hd : (u.w399135 c).map (mapRingHom ρ) ∣ x.map (mapRingHom ρ)) :
      (u.w399135 c).map (mapRingHom π) ∣ x.map (mapRingHom π) :=
    (h.v105279 hG (i := i + 50) (by omega)).w097793 hG (i := i + 40) hm (hG.up (hE c) (by omega)) hx hd
  refine ⟨?_, ?_, ?_, ?_, ?_, fun j => ?_, ?_, ?_, ?_⟩
  ·
    have hx : ν.w284285.size (u.w136368 c (s.σ.s c' 1) * P.den - u.w136368 c (s.σ.s c' 0) * P.num) ≤
        G^[i + 12] b :=
      ν.w284285.v796781 hG (ν.w284285.v904578 hG (hN _) (hG.up hP.den (by omega)))
        (ν.w284285.v904578 hG (hN _) (hG.up hP.num (by omega)))
    have h1 := H.fraction
    rw [w214820, w854262] at h1
    have h2 := hD (hG.up hx (by omega)) (by simpa [w001041.w560990] using h1)
    rw [w214820, w854262]
    simpa [w001041.w560990] using h2
  ·
    have h2 := (h.v105279 hG (i := i + 3) (by omega)).w730560 hG hP.w517729 hP.poly
      (by simpa [w001041.w560990] using H.nonzero)
    simpa [w001041.w560990] using h2
  ·
    have w197245 : ν.w284285.size (derivative (u.w399135 c)) ≤ G^[i + 14] b := ν.v185148.w264976 hG (hE c)
    have hx : ν.w284285.size (derivative (u.w399135 c) ^ s.σ.w095456 * P.w826713 - C P.n) ≤
        G^[i + 17] b :=
      ν.w284285.v796781 hG (ν.w284285.v904578 hG (ν.w284285.v049081 hG w197245 (hG.up hpd (by omega)))
        (hG.up hP.w826713 (by omega))) (ν.v185148.w655083 hG (hG.up hP.poly (by omega)))
    have h1 := H.polar
    rw [w214820] at h1
    have h2 := hD (hG.up hx (by omega)) (by simpa [w001041.w560990, derivative_map] using h1)
    rw [w214820]
    simpa [w001041.w560990, derivative_map] using h2
  ·
    have hw : ν.w284285.size (w134753 (u.w399135 c) P.den P.num) ≤ G^[i + 30] b :=
      ν.w327486 hG (hE c) (hG.up hP.den (by omega)) (hG.up hP.num (by omega))
    have hp : ν.v185148.size (P.n * P.w474787 ^ e) ≤ G^[i + 4] b :=
      ν.v185148.v904578 hG (hG.up hP.poly (by omega)) (ν.v185148.v049081 hG hnorm (hG.up he (by omega)))
    have hx : ν.w284285.size (w134753 (u.w399135 c) P.den P.num * P.w294514 -
        C (P.n * P.w474787 ^ e)) ≤ G^[i + 32] b :=
      ν.w284285.v796781 hG (ν.w284285.v904578 hG hw (hG.up hP.w294514 (by omega)))
        (ν.v185148.w655083 hG (hG.up hp (by omega)))
    have h1 := H.wronskian
    rw [w214820, w001041.w740430] at h1
    have h2 := hD (hG.up hx (by omega)) (by simpa [w001041.w560990, w206193] using h1)
    rw [w214820, w001041.w740430]
    simpa [w001041.w560990, w206193] using h2
  ·
    have h2 := ((h.v105279 hG (i := i + 3) (by omega)).v185148 hG (i := i + 2)).w961559 hG (i := i) hP.eqn
      (by simpa [w001041.w560990] using H.w942209)
    simpa [w001041.w560990] using h2
  ·
    have h2 := (h.v105279 hG (i := i + 2) (by omega)).v951357 hG (i := i + 1) (ν.v185148.w940624 hG hP.eqn j)
      (by simpa [w001041.w560990, coeff_map] using H.w281910 j)
    simpa [w001041.w560990, coeff_map] using h2
  ·
    have w920755 : ν.w284285.size (s.σ.w673880 u.w399135 (u.w136368 c) c') ≤ G^[i + 24] b :=
      (hs.model.mono (hG.w324033 (by omega) le_rfl)).w595977 hG hE hN c'
    have hx : ν.w284285.size (∑ j ∈ Finset.range (s.σ.w095456 + 1), C (P.χ.coeff j) *
        (u.w136368 c (s.σ.s c' 0) * s.σ.w673880 u.w399135 (u.w136368 c) c') ^ j *
          u.w136368 c (s.σ.s c 0) ^ (s.σ.w095456 * (s.σ.w095456 - j))) ≤ G^[i + 29] b := by
      refine ν.w284285.v812981 hG (hG.v637231 (hG.up (hG.v749740 hpd) (by omega))) fun j hj => ?_
      have hj' : j ≤ G^[i + 25] b := hG.up (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj) |>.trans hpd) (by omega)
      have hk : s.σ.w095456 * (s.σ.w095456 - j) ≤ G^[i + 10] b :=
        hG.up ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (hG.v904578 hpd hpd)) (by omega)
      have hC : ν.w284285.size (C (P.χ.coeff j)) ≤ G^[i + 26] b :=
        hG.up (ν.v185148.w655083 hG (ν.v185148.w940624 hG hP.eqn j)) (by omega)
      have w683248 := ν.w284285.v049081 hG (ν.w284285.v904578 hG (hG.up (hN (s.σ.s c' 0)) (by omega)) w920755) hj'
      have w004207 := ν.w284285.v049081 hG (hN (s.σ.s c 0)) hk
      exact ν.w284285.v904578 hG (ν.w284285.v904578 hG hC w683248) (hG.up w004207 (by omega))
    have h1 := H.eqn
    rw [w214820, w854262] at h1
    have h2 := hD (hG.up hx (by omega))
      (by simpa [w001041.w560990, Polynomial.map_sum, v088177.w894855] using h1)
    rw [w214820, w854262]
    simpa [w001041.w560990, Polynomial.map_sum, v088177.w894855] using h2
  ·
    have h1 := H.w880696
    rw [w001041.w740430] at h1
    rw [w001041.w740430]
    exact (h.v105279 hG (i := i + 4) (by omega)).w961559 hG (i := i + 2) hnorm h1
  ·
    have h1 := H.w096180
    have hmn := H.w880696
    rw [w001041.w740430] at h1 hmn
    have hn : s.σ.w095456 * s.σ.w095456 * e ≤ G^[i + 5] b :=
      hG.v904578 (hG.v904578 hpd hpd) (hG.up he (by omega))
    have hq : ν.v185148.size (P.w474787 ^ e) ≤ G^[i + 5] b :=
      hG.up (ν.v185148.v049081 hG hnorm (hG.up he (by omega))) (by omega)
    have hr : ν.v185148.size (1 - P.a * P.n) ≤ G^[i + 5] b :=
      hG.up (ν.v185148.v796781 hG (ν.v185148.v207317 hG) (ν.v185148.v904578 hG hP.inverse hP.poly)) (by omega)
    have h2 := (h.v105279 hG (i := i + 19) (by omega)).w543020 hG (i := i + 5)
      (by rw [Polynomial.map_pow]; exact w998010 hmn e) hn hq hr
      (by simpa [w001041.w560990] using h1)
    rw [w001041.w740430]
    simpa [w001041.w560990] using h2

end w439130.w250134
