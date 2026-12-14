module
public import P.M58130
public import P.M77105

@[expose] public section

noncomputable section

open w439130.V.w618655 Polynomial
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {R : Type} [CommRing R] {ν : v100803 R} {G : ℕ → ℕ} (hG : w767388 G) {i b : ℕ} {s : w119141} {ψ φ : Type}
include hG

theorem w130153.w841495.w997008 {t : w130153 (w852238 s.σ.g) s.w252263 R}
    (ht : t.w841495 ν (G^[i] b)) (hs : s.w841495 (G^[i] b)) : t.v716576.encard ≤ (G^[i + 15] b : ℕ) := by
  have hκ : Nat.card (w852238 s.σ.g) ≤ G^[i + 12] b := hG.up (w611590 hG hs.model.w236986) (by omega)
  have hχ : (⋃ c, w344380 (t.χ c)).encard ≤ (G^[i + 13] b : ℕ) :=
    hG.w557650 hκ fun c => hG.w535839 (ν.w064766 hG (ht.eqn c)) (by omega)
  have hτ : (⋃ γ, w270035 (t.τ γ)).encard ≤ (G^[i + 13] b : ℕ) :=
    hG.w557650 (w119141.w841495.w537088 hG hs) fun γ =>
      hG.w535839 (ν.w994108 hG (ht.trace γ)) (by omega)
  exact hG.w535839 (hG.v685523 hχ hτ) (by omega)

theorem w950109.w841495.w798687 {t : w950109 s φ R} (ht : t.w841495 ν (G^[i] b))
    (hs : s.w841495 (G^[i] b)) (c : w405116 s φ) (u : w201712 s R) (f : φ) :
    (t.v135461 c u f).encard ≤ (G^[i + 18] b : ℕ) := by
  have hL : Nat.card s.w114624 ≤ G^[i + 16] b := hG.up (w119141.w841495.w895229 hG hs) (by omega)
  have hU : (⋃ η ∈ c.lines f, (t.table f η).v716576).encard ≤ (G^[i + 17] b : ℕ) :=
    hG.v237381 hL _ fun η =>
      hG.w535839 (w130153.w841495.w997008 hG (ht.table f η) hs) (by omega)
  exact hG.v015612 _ hU

theorem w001041.w841495.w798687 {P : w001041 R} {u : w201712 s R} (hP : P.w841495 ν (G^[i] b))
    (hu : u.w841495 ν (G^[i] b)) (hs : s.w841495 (G^[i] b)) (A : s.σ.Γ) {e : ℕ} (he : e ≤ G^[i] b) :
    (P.v135461 u A e).encard ≤ (G^[i + 36] b : ℕ) := by
  have hE := w201712.w841495.w101137 hG hu hs A
  have hN := ν.v185148.v049081 hG (i := i + 2) (w001041.w841495.w020725 hG hP) (hG.up he (by omega))
  have hB : Nat.card (w962455 s.σ.g) ≤ G^[i + 23] b := hG.up (w846311 hG hs.model.w236986) (by omega)
  have hI : (⋃ k, w344380 (u.w136368 A (s.basis k) %ₘ u.w399135 A)).encard ≤ (G^[i + 24] b : ℕ) :=
    hG.w557650 hB fun k =>
      ν.w064766 hG (ν.v185148.w653387 hG (w201712.w841495.w220935 hG hu hs A (s.basis k)) hE)
  have h₁ := ν.w064766 hG hE
  have h₂ := hG.v685523 h₁ (hG.w535839 (ν.w064766 hG hP.num) (by omega))
  have h₃ := hG.v685523 h₂ (hG.w535839 (ν.w064766 hG hP.den) (by omega))
  have h₄ := hG.v685523 h₃ (hG.w535839 (ν.w064766 hG hP.w826713) (by omega))
  have h₅ := hG.v685523 h₄ (hG.w535839 (ν.w064766 hG hP.w294514) (by omega))
  have h₆ := hG.v685523 h₅ (hG.w535839 (ν.w994108 hG hP.poly) (by omega))
  have h₇ := hG.v685523 h₆ (hG.w535839 (ν.w994108 hG hP.inverse) (by omega))
  have h₈ := hG.v685523 h₇ (hG.w535839 (ν.w994108 hG hN) (by omega))
  have h₉ := hG.v685523 (hG.w535839 h₈ (by omega)) hI
  exact hG.w535839 (hG.v015612 _ h₉) (by omega)

theorem w189896.w841495.w798687 {t : w189896 s φ R} (ht : t.w841495 ν (G^[i] b))
    (hs : s.w841495 (G^[i] b)) (c : w972627 s φ) (f : φ) : (t.v135461 c f).encard ≤ (G^[i + 40] b : ℕ) := by
  have hd : Nat.card (Fin (w406514 s.σ.g 4)) ≤ G^[i + 18] b :=
    hG.w623132 (hG.up (w953198 hG (i := i + 2) (hG.up hs.model.w236986 (by omega))
      (hG.v764192 (by norm_num))) (by omega))
  have h₁ := hG.v685523 (w950109.w841495.w798687 hG ht.classes hs c.tow405116 t.base f)
    (hG.w789448 hd (t.θ f))
  have h₂ := hG.v685523 h₁ (hG.w535839 (hG.w789448 hd (t.M f)) (by omega))
  exact hG.w535839 h₂ (by omega)

theorem w577912.w841495.w798687 {t : w577912 s ψ φ R} (ht : t.w841495 ν (G^[i] b))
    (hs : s.w841495 (G^[i] b)) {c : w695717 s ψ φ} (hc : c.w841495 (G^[i] b)) (f : ψ ⊕ φ) :
    (t.v135461 c f).encard ≤ (G^[i + 40] b : ℕ) := by
  rcases f with f | f
  · exact hG.w535839 (w001041.w841495.w798687 hG (ht.pair f) ht.base hs (c.first f) hc.power) (by omega)
  · have hr : Nat.card (Fin s.β.r) ≤ G^[i] b := hG.w623132 hs.branch.values
    have hq : Nat.card (w483981 (Fin s.β.r)) ≤ G^[i + 18] b :=
      hG.up (w119141.w841495.w849248 hG hs) (by omega)
    have w227885 : Nat.card (Fin s.β.r × Fin s.β.r) ≤ G^[i + 19] b := hG.up (hG.w375862 hr hr) (by omega)
    have h₁ := hG.v685523 (w950109.w841495.w798687 hG ht.classes hs c.tow405116 t.base f)
      (hG.v843787 hq t.base.v455516 (c.w123202 f))
    have h₂ := hG.v685523 h₁ (hG.w789448 w227885 fun w842588 => t.part f w842588.1 w842588.2)
    have h₃ := hG.v685523 h₂ (hG.w535839 (hG.w789448 w227885 fun w842588 => t.w633405 f w842588.1 w842588.2) (by omega))
    exact hG.w535839 (hG.v015612 (t.small c f) h₃) (by omega)

end w439130.w250134
