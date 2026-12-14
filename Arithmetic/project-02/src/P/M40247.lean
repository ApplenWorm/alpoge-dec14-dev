module
public import P.M58130
public import P.M00009
public import P.M49545
import all P.M98814

@[expose] public section

noncomputable section

open w439130.V.w618655 Polynomial
open scoped Polynomial.Bivariate

namespace w439130.w250134

private theorem w102990 {R S κ : Type} [CommRing R] [CommRing S] [Fintype κ] {N n m : ℕ}
    {L : w390194 κ R} (hm : 0 < m) (w406982 : L.G.Monic) (w404400 : w829881 m L.π) (t : w130153 κ N R)
    (f : R →+* S) (γ : κ → Fin N) :
    (t.τ γ * L.D ^ (∑ c, L.wt c * γ c)).map f =
      (t.w560990 f).τ γ * (L.w560990 f).D ^ (∑ c, (L.w560990 f).wt c * γ c) ∧
    ((w109326 n m L.G L.π (∏ c, L.num c ^ (γ c : ℕ))).comp (C L.ρ * X + C L.b)).map f =
      (w109326 n m (L.w560990 f).G (L.w560990 f).π (∏ c, (L.w560990 f).num c ^ (γ c : ℕ))).comp
        (C (L.w560990 f).ρ * X + C (L.w560990 f).b) := by
  refine ⟨by simp only [Polynomial.map_mul, Polynomial.map_pow, w130153.w560990, w390194.w560990], ?_⟩
  have hP : (∏ c, (L.w560990 f).num c ^ (γ c : ℕ)) = (∏ c, L.num c ^ (γ c : ℕ)).map (mapRingHom f) := by
    simp only [Polynomial.map_prod, Polynomial.map_pow, w390194.w560990]
  rw [hP, show (L.w560990 f).G = L.G.map (mapRingHom f) from rfl, show (L.w560990 f).π = L.π.map f from rfl,
    w744016 f hm w406982 w404400, Polynomial.map_comp]
  simp [w390194.w560990]


variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {ν : v100803 R} {π : R →+* A} {ρ : R →+* B}
  {G : ℕ → ℕ} (hG : w767388 G) {i b : ℕ}
include hG

theorem w405588.w391654 (h : w405588 ν (G^[i + 50] b) π ρ) {κ : Type} [Fintype κ] {N n m : ℕ}
    (hκ : Nat.card κ ≤ G^[i] b) (hN : N ≤ G^[i] b) (hn : n ≤ G^[i] b) (hm : m ≤ G^[i] b) (hm₀ : 0 < m)
    {L : w390194 κ R} (hL : L.w841495 ν (G^[i] b)) (w406982 : L.G.Monic) (w404400 : w829881 m L.π)
    {t : w130153 κ N R} (ht : t.w841495 ν (G^[i] b)) (H : (t.w560990 ρ).w009652 (L.w560990 ρ) n m) :
    (t.w560990 π).w009652 (L.w560990 π) n m := by
  have hnm : n * m ≤ G^[i + 1] b := hG.v904578 hn hm
  have hcp : ν.v185148.size L.w393044 ≤ G^[i + 2] b := hL.w178897 hG
  have hcard : (Finset.univ : Finset κ).card ≤ G^[i] b := hG.w877672 hκ
  refine ⟨fun c => ?_, fun c => ?_, fun γ => ?_⟩
  · exact ((h.v105279 hG (i := i + 3) (by omega)).v185148 hG (i := i + 2)).w961559 hG (ht.eqn c) (H.monic c)
  · have hE : ν.w284285.size (∑ j ∈ Finset.range (n * m + 1), C (((t.χ c).coeff j).comp L.w393044) *
        L.num c ^ j * C (L.D.comp L.w393044) ^ (L.wt c * (n * m - j))) ≤ G^[i + 10] b := by
      refine ν.w284285.v812981 hG (i := i + 9) (hG.v637231 (hG.up (hG.v749740 hnm) (by omega))) fun j hj => ?_
      have hj : j ≤ G^[i + 1] b := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans hnm
      have h1 : ν.w284285.size (C (((t.χ c).coeff j).comp L.w393044)) ≤ G^[i + 6] b :=
        ν.v185148.w655083 hG (ν.w702655 hG (hG.up (ν.v185148.w940624 hG (ht.eqn c) j) (by omega)) hcp)
      have h2 : ν.w284285.size (L.num c ^ j) ≤ G^[i + 2] b := ν.w284285.v049081 hG (hG.up (hL.num c) (by omega)) hj
      have h3 : ν.w284285.size (C (L.D.comp L.w393044)) ≤ G^[i + 6] b :=
        ν.v185148.w655083 hG (ν.w702655 hG (hG.up hL.denom (by omega)) hcp)
      have hw : L.wt c * (n * m - j) ≤ G^[i + 6] b :=
        hG.up (hG.v904578 (hG.up (hL.weight c) (by omega)) (hG.v796781 hnm)) (by omega)
      have h4 := ν.w284285.v049081 hG h3 hw
      have h5 := ν.w284285.v904578 hG (i := i + 7) (hG.up h1 (by omega)) (hG.up h2 (by omega))
      exact ν.w284285.v904578 hG (i := i + 8) (hG.up h5 (by omega)) (hG.up h4 (by omega))
    have hd := H.eqn c
    rw [← w773809] at hd
    rw [← w773809]
    exact (h.v105279 hG (i := i + 20) (by omega)).w097793 hG (i := i + 10) w406982 (hG.up hL.w399135 (by omega)) hE hd
  · obtain ⟨h1, h2⟩ := w102990 (n := n) hm₀ w406982 w404400 t ρ γ
    obtain ⟨h3, h4⟩ := w102990 (n := n) hm₀ w406982 w404400 t π γ
    rw [← h3, ← h4]
    refine (h.v105279 hG (i := i + 34) (by omega)).w275045 hG (i := i + 32) ?_ ?_ (by rw [h1, h2]; exact H.trace γ)
    · have he : ∑ c, L.wt c * (γ c : ℕ) ≤ G^[i + 2] b :=
        hG.v812981 (i := i + 1) (hG.up hcard (by omega)) fun c _ =>
          hG.v904578 (hL.weight c) ((γ c).2.le.trans hN)
      have hD := ν.v185148.v049081 hG (hG.up hL.denom (by omega)) he
      exact hG.up (ν.v185148.v904578 hG (hG.up (ht.trace γ) (by omega)) hD) (by omega)
    · have hP : ν.w284285.size (∏ c, L.num c ^ (γ c : ℕ)) ≤ G^[i + 2] b :=
        ν.w284285.v094816 hG (i := i + 1) (hG.up hcard (by omega)) fun c _ =>
          ν.w284285.v049081 hG (hL.num c) ((γ c).2.le.trans hN)
      have hT := ν.w406507 hG (i := i + 2) (hG.up hn (by omega)) (hG.up hm (by omega))
        (hG.up hL.w399135 (by omega)) (hG.up hL.poly (by omega)) hP
      have w745081 : ν.v185148.size (C L.ρ * X + C L.b) ≤ G^[i + 28] b :=
        hG.up (ν.v185148.v707039 hG (ν.v185148.v904578 hG (ν.w655083 hG (hG.up hL.radius (by omega))) (ν.w610292 hG (i := i)))
          (ν.w655083 hG (hG.up hL.centre (by omega)))) (by omega)
      exact ν.w702655 hG hT w745081

theorem w405588.w505140 (h : w405588 ν (G^[i + 80] b) π ρ) {s : w119141} (hs : s.w841495 (G^[i] b)) {φ : Type}
    {c : w405116 s φ} {u : w201712 s R} (hu : u.w841495 ν (G^[i] b)) {t : w950109 s φ R}
    (ht : t.w841495 ν (G^[i] b)) (H : (t.w560990 ρ).w776169 c (u.w560990 ρ)) :
    (t.w560990 π).w776169 c (u.w560990 π) := by
  intro f η hη
  have hH := H f η hη
  have w890153 : ∀ c, ν.size (t.scale f c) ≤ G^[i] b := ht.scale f
  change ((t.table f η).w560990 ρ).w009652 ((u.w560990 ρ).v761929 (fun c => ρ (t.scale f c)) η) _ _ at hH
  change ((t.table f η).w560990 π).w009652 ((u.w560990 π).v761929 (fun c => π (t.scale f c)) η) _ _
  rw [w201712.w797512] at hH ⊢
  exact (h.v105279 hG (i := i + 80) le_rfl).w391654 hG (i := i + 30)
    (hG.up (w611590 hG hs.model.w236986) (by omega)) (hG.up (hs.w880978 hG) (by omega))
    (hG.up (hs.model.w292778 hG) (by omega)) (hG.up (hs.w365779 hG η) (by omega)) (s.w640541 η)
    ((hu.v761929 hG hs w890153 η).mono (hG.w324033 (by omega) le_rfl)) (u.w941847 _).v730958
    (u.w593839 η) ((ht.table f η).mono (hG.w324033 (by omega) le_rfl)) hH

end w439130.w250134
