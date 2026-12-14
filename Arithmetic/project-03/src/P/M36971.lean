module
public import P.M64471
public import P.M21124
public import P.M58130
public import P.M28838
import all P.M28838

@[expose] public section

noncomputable section

open w439130.V.w618655 Polynomial
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {ν : v100803 R} {π : R →+* A} {ρ : R →+* B}
  {G : ℕ → ℕ} (hG : w767388 G) {i b : ℕ} {s : w119141}
include hG

private theorem w405588.v791575 (h : w405588 ν (G^[i + 2] b) π ρ) {u v : R} (hu : ν.size u ≤ G^[i] b)
    (w573381 : ν.size v ≤ G^[i] b) (H : ρ u * ρ v = 1) : π u * π v = 1 := by
  have hk := h.eq hG (i := i + 1) (ν.v904578 hG hu w573381) (ν.v207317 hG) (by rw [map_mul, map_one]; exact H)
  rwa [map_mul, map_one] at hk

theorem w405588.w561930 (h : w405588 ν (G^[i + 60] b) π ρ) (hs : s.w841495 (G^[i] b)) {t : w201712 s R}
    (ht : t.w841495 ν (G^[i] b)) (H : (t.w560990 ρ).w776169) : (t.w560990 π).w776169 := by
  have hp := hs.model.w292778 hG
  have hp2 : s.σ.w095456 ^ 2 ≤ G^[i + 4] b := by
    rw [pow_two]
    exact hG.v904578 hp hp
  refine ⟨h.v537254 hG hs.model ht.core H.core,
    (h.v105279 hG (i := i + 40) (by omega)).v248312 hG hs.model hs.branch ht.core ht.branch H.branch, fun k => ?_,
    (h.v105279 hG (by omega)).v791575 hG ht.U ht.w622650 H.w640317, (h.v105279 hG (by omega)).v791575 hG ht.q ht.w389306 H.w673934,
    fun η => (h.v105279 hG (i := i + 3) (by omega)).w730560 hG (ht.w647359 η) (ht.denom η) (H.nonzero η),
    fun η => ?_⟩
  · have hd : k.1 * s.σ.w095456 ^ 2 ≤ G^[i + 6] b :=
      hG.v904578 (hG.up (w112956 hG hs.model.w236986 k) (by omega)) (hG.up hp2 (by omega))
    exact (h.v105279 hG (i := i + 6 + 30) (by omega)).v457027 hG (hs.model.mono (hG.w324033 (by omega) le_rfl))
      (fun l => hG.up (ht.core l) (by omega)) hd (fun a q => hG.up (ht.left k a q) (by omega)) (H.independent k)
  · have hm := v088177.w024196 t.core (s.w702092 η)
    have hP : ν.w284285.size (t.w399135 (s.w702092 η)) ≤ G^[i + 19] b := hG.up (ht.w101137 hG hs _) (by omega)
    have hE : ν.w284285.size (t.w810337 η * (derivative (t.w399135 (s.w702092 η)) ^ s.σ.w095456 *
        C (derivative (t.w418377 η))) - C (C (t.v200100 η)) * t.w611455 η * C ((t.denom η).comp (t.w393044 η))) ≤
        G^[i + 19] b := by
      have hD := ν.v185148.w264976 hG (ht.w101137 hG hs (s.w702092 η))
      have hL := ν.v185148.w655083 hG (ν.w264976 hG (ht.w833268 hG hs η))
      have hK := ν.v185148.w655083 hG (ν.w702655 hG (hG.up (ht.denom η) (by omega)) (ht.w178897 hG hs η))
      have hR := ν.v185148.w655083 hG (ν.w655083 hG (ht.w545146 hG η))
      refine ν.w284285.v796781 hG (hG.up (ν.w284285.v904578 hG (hG.up (ht.w810337 η) (by omega))
        (ν.w284285.v904578 hG (ν.w284285.v049081 hG hD (hG.up hp (by omega))) (hG.up hL (by omega)))) (by omega))
        (ν.w284285.v904578 hG (ν.w284285.v904578 hG (hG.up hR (by omega)) (ht.w273022 hG hs η)) (hG.up hK (by omega)))
    have hc := H.w810337 η
    rw [← w201712.w338217, w201712.w034425] at hc
    have hd := (h.v105279 hG (i := i + 19 + 10) (by omega)).w097793 hG hm hP hE hc
    rwa [w201712.w338217, ← w201712.w034425] at hd

end w439130.w250134
