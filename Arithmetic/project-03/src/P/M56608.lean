module
public import P.M58130

@[expose] public section

noncomputable section

open w439130.V.w618655 Polynomial
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {R : Type} [CommRing R] {ν : v100803 R} {G : ℕ → ℕ} (hG : w767388 G) {i b : ℕ} {s : w119141} {ψ φ : Type}
include hG

theorem v100803.w891809 {q : R[X]} (hq : ν.v185148.size q ≤ G^[i] b) {z : R} (hz : z ∈ w270035 q) :
    ν.size z ≤ G^[i + 1] b := by
  obtain ⟨k, rfl⟩ := hz
  exact ν.w940624 hG hq k

theorem v100803.w838223 {q : R[X][Y]} (hq : ν.w284285.size q ≤ G^[i] b) {z : R} (hz : z ∈ w344380 q) :
    ν.size z ≤ G^[i + 2] b := by
  obtain ⟨⟨k, l⟩, rfl⟩ := hz
  exact ν.w940624 hG (ν.v185148.w940624 hG hq l) k

private theorem w989641 {x : R} {n : ℕ} (hx : ν.size x ≤ G^[i] b) (hn : n ≤ 1) :
    ν.size (x ^ n) ≤ G^[i + 2] b :=
  ν.v049081 hG (i := i + 1) (hG.up hx (by omega)) (hn.trans hG.v207317)

theorem w950109.w841495.w408324 {t : w950109 s φ R} {u : w201712 s R} (ht : t.w841495 ν (G^[i] b))
    (hu : u.w841495 ν (G^[i] b)) (c : w405116 s φ) (f : φ) : ∀ z ∈ t.v135461 c u f, ν.size z ≤ G^[i + 3] b := by
  intro z hz
  simp only [w950109.v135461, w130153.v716576, Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion] at hz
  rcases hz with rfl | ⟨η, -, ⟨c', hz⟩ | ⟨γ, hz⟩⟩
  · exact hG.up (w989641 hG hu.w389306 (c.w421817 f)) (by omega)
  · exact hG.up (v100803.w838223 hG ((ht.table f η).eqn c') hz) (by omega)
  · exact hG.up (v100803.w891809 hG ((ht.table f η).trace γ) hz) (by omega)

theorem w001041.w841495.w408324 {P : w001041 R} {u : w201712 s R} (hP : P.w841495 ν (G^[i] b))
    (hu : u.w841495 ν (G^[i] b)) (hs : s.w841495 (G^[i] b)) (A : s.σ.Γ) {e : ℕ} (he : e ≤ G^[i] b) :
    ∀ z ∈ P.v135461 u A e, ν.size z ≤ G^[i + 22] b := by
  intro z hz
  have hE := w201712.w841495.w101137 hG hu hs A
  simp only [w001041.v135461, Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion, or_assoc] at hz
  rcases hz with rfl | h | h | h | h | h | h | h | h | ⟨k, h⟩
  · exact hG.up hu.U (by omega)
  · exact hG.up (v100803.w838223 hG hE h) (by omega)
  · exact hG.up (v100803.w838223 hG hP.num h) (by omega)
  · exact hG.up (v100803.w838223 hG hP.den h) (by omega)
  · exact hG.up (v100803.w838223 hG hP.w826713 h) (by omega)
  · exact hG.up (v100803.w838223 hG hP.w294514 h) (by omega)
  · exact hG.up (v100803.w891809 hG hP.poly h) (by omega)
  · exact hG.up (v100803.w891809 hG hP.inverse h) (by omega)
  · have hN := ν.v185148.v049081 hG (i := i + 2) (w001041.w841495.w020725 hG hP) (hG.up he (by omega))
    exact hG.up (v100803.w891809 hG hN h) (by omega)
  · have hM := ν.v185148.w653387 hG (w201712.w841495.w220935 hG hu hs A (s.basis k)) hE
    exact hG.up (v100803.w838223 hG hM h) (by omega)

theorem w189896.w841495.w408324 {t : w189896 s φ R} (ht : t.w841495 ν (G^[i] b)) (c : w972627 s φ) (f : φ) :
    ∀ z ∈ t.v135461 c f, ν.size z ≤ G^[i + 3] b := by
  intro z hz
  simp only [w189896.v135461, Set.mem_union, Set.mem_range] at hz
  rcases hz with (hz | ⟨a, rfl⟩) | ⟨a, rfl⟩
  · exact w950109.w841495.w408324 hG ht.classes ht.base c.tow405116 f z hz
  · exact hG.up (ht.quotient f a) (by omega)
  · exact hG.up (ht.matrix f a) (by omega)

theorem w189896.w841495.w831814 {t : w189896 s φ R} (ht : t.w841495 ν (G^[i] b)) (c : w972627 s φ) (f : φ) :
    ν.size (t.v490912 c f) ≤ G^[i + 3] b :=
  ν.v904578 hG (i := i + 2) (hG.up ht.base.w622650 (by omega)) (w989641 hG ht.base.w389306 (c.w421817 f))

theorem w577912.w841495.w608361 {t : w577912 s ψ φ R} (ht : t.w841495 ν (G^[i] b)) (c : w695717 s ψ φ) (f : φ) :
    ν.size (t.small c f) ≤ G^[i] b :=
  ν.w634057 hG ht.base.U ht.base.w622650

theorem w577912.w841495.w408324 {t : w577912 s ψ φ R} (ht : t.w841495 ν (G^[i] b)) (hs : s.w841495 (G^[i] b))
    {c : w695717 s ψ φ} (hc : c.w841495 (G^[i] b)) (f : ψ ⊕ φ) : ∀ z ∈ t.v135461 c f, ν.size z ≤ G^[i + 22] b := by
  intro z hz
  rcases f with f | f
  · exact w001041.w841495.w408324 hG (ht.pair f) ht.base hs (c.first f) hc.power z hz
  · simp only [w577912.v135461, Set.mem_insert_iff, Set.mem_union, Set.mem_image, Set.mem_range, or_assoc] at hz
    rcases hz with rfl | h | ⟨q, -, rfl⟩ | ⟨⟨k, l⟩, rfl⟩ | ⟨⟨k, l⟩, rfl⟩
    · exact hG.up (w577912.w841495.w608361 hG ht c f) (by omega)
    · exact hG.up (w950109.w841495.w408324 hG ht.classes ht.base c.tow405116 f z h) (by omega)
    · exact hG.up (w201712.w841495.w611502 hG ht.base q) (by omega)
    · exact hG.up (ht.part f k l) (by omega)
    · exact hG.up (ht.w633405 f k l) (by omega)

theorem w577912.w841495.w831814 {t : w577912 s ψ φ R} (ht : t.w841495 ν (G^[i] b)) (c : w695717 s ψ φ)
    (f : ψ ⊕ φ) : ν.size (t.v490912 c f) ≤ G^[i + 3] b := by
  rcases f with f | f
  · exact hG.up ht.base.w622650 (by omega)
  · have h₁ : ν.size (t.w363970 c f) ≤ G^[i + 2] b := hG.up (ν.w634057 hG ht.base.w622650 ht.base.U) (by omega)
    exact ν.v904578 hG (i := i + 2) h₁ (w989641 hG ht.base.w389306 (c.w421817 f))

end w439130.w250134
