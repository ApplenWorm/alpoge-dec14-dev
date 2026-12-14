module
public import P.M89147
public import P.M57647
public import P.M84485
public import P.M14239
public import P.M37002
public import P.M31713
import all P.M37002

@[expose] public section

noncomputable section

open NumberField Polynomial
open w439130.V.w618655
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {J : ℝ} {G : ℕ → ℕ} (hG : w767388 G)
  {i b : ℕ}
include hG

theorem w390194.w841495.w845760 {κ : Type} {L : w390194 κ F} (hL : L.w841495 (w438057 F J) (G^[i] b))
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (w800729 : L.w169095 n m) {x y : K} (hxy : w309741 x y L.G)
    {η : Frame F K} (hη : η.T = L.v724479 x) {u : K} (hu : w698571 F J x y (G^[i] b) u)
    (hreg : η.v024771 u) : (w438057 F J).v185148.size (η.w021049 u) ≤ G^[i + 120] b := by
  obtain ⟨P, Q, hP, hQ, w307765, hPQ⟩ := hu
  have w396298 : n ≤ G^[i] b := by
    rw [← w800729.w116226.v416253]
    exact (w438057 F J).v185148.v951357 hG hL.w399135
  have w281712 : m ≤ G^[i] b := by
    rw [← w800729.w209693.v416253]
    exact (w438057 F J).v951357 hG hL.poly
  obtain ⟨U, D, hU, hD, hdvd, hD0⟩ := (w438057 F J).w508572 hG hn hm w800729.w116226 w800729.w209693 w800729.unit
    w396298 w281712 hL.w399135 hQ hL.poly hL.centre hL.radius hL.w774887
  have hxy' : w309741 x y (L.G.map (mapRingHom (RingHom.id F))) := by simpa using hxy
  have w085620 : aevalAeval x y (Q.map (mapRingHom (RingHom.id F))) ≠ 0 := by simpa using w307765
  have w564942 : D ≠ 0 := by simpa using hD0 F K (RingHom.id F) x y hxy' w085620
  have w970510 : aevalAeval x y (U * Q) = aeval (L.v724479 x) D := by
    obtain ⟨W, hW⟩ := hdvd
    have h := congrArg (aevalAeval x y) hW
    rw [map_sub, map_mul, map_mul, hxy.aeval_eq_zero, zero_mul, aevalAeval_C, sub_eq_zero] at h
    rw [map_mul, h, w390194.v724479, w390194.w393044, aeval_comp]
  have hmul : aeval η.T D * u = aevalAeval x y (P * U) := by
    rw [hη, ← w970510, map_mul, map_mul, ← hPQ]
    ring
  have w592256 := Frame.w102434 hreg D
  rw [hmul, w948006 w800729 hn hm hxy _ hη] at w592256
  have w654338 : (w438057 F J).w284285.size (P * U) ≤ G^[i + 51] b :=
    (w438057 F J).w284285.v904578 hG (hG.up hP (by omega)) hU
  have hT : (w438057 F J).v185148.size (w109326 n m L.G L.π (P * U)) ≤ G^[i + 77] b :=
    (w438057 F J).w406507 hG (hG.up w396298 (by omega)) (hG.up w281712 (by omega))
      (hG.up hL.w399135 (by omega)) (hG.up hL.poly (by omega)) w654338
  have w745081 : (w438057 F J).v185148.size (C L.ρ * X + C L.b) ≤ G^[i + 3] b :=
    (w438057 F J).v185148.v707039 hG
      ((w438057 F J).v185148.v904578 hG (hG.up ((w438057 F J).w655083 hG hL.radius) (by omega))
        ((w438057 F J).w610292 hG))
      (hG.up ((w438057 F J).w655083 hG hL.centre) (by omega))
  have hcomp : (w438057 F J).v185148.size ((w109326 n m L.G L.π (P * U)).comp (C L.ρ * X + C L.b)) ≤
      G^[i + 81] b :=
    (w438057 F J).w702655 hG hT (hG.up w745081 (by omega))
  exact hG.up (w431809 hG w564942 (by rw [mul_comm]; exact w592256.symm) hcomp
    (hG.up hD (by omega))) (by omega)

end w439130.w250134
