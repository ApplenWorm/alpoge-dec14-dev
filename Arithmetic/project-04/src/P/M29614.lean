module
public import P.M68380

@[expose] public section

noncomputable section
namespace w439130.w056610.w794688
open w351061 MvPolynomial w439130.V w439130.V.w618655

theorem w586498 {σ : Type} {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : g ≤ g') (hp : v992012 g p) :
    v992012 g' p :=
  ⟨hp.1.trans h, hp.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem w387994 {σ : Type} (p : MvPolynomial σ ℤ) : ∃ g, v992012 g p := by
  set s := ∑ a ∈ p.support, (p.coeff a).natAbs
  refine ⟨p.totalDegree + s, Nat.le_add_right _ _, ?_⟩
  calc s ≤ 2 ^ s := (Nat.lt_two_pow_self).le
    _ ≤ 2 ^ (p.totalDegree + s) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _)

theorem w326829 {τ K : Type} [CommRing K] {w : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w913216 g w x) : w913216 g' w x := by
  obtain ⟨a, b, ha, hb, w713276, heq⟩ := hx
  exact ⟨a, b, w586498 h ha, w586498 h hb, w713276, heq⟩

theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, w586498 h hb, hz⟩

end w439130.w056610.w794688
