import P.M84806

namespace w595962.w544855

open w242173.K w123946 Matrix

variable {g k g' k' g'' k'' : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : w544855 g k Γ} {Y : w544855 g' k' Γ}
  {W : w544855 g'' k'' Γ}

theorem w030019 {x : V (Fin g)} : x ∈ X.v610481 ↔ ∃ a ∈ X.lattice, v382633 a = x := Iff.rfl

theorem Hom.w786240 (φ : Hom Y X) {x : V (Fin g')} (h : x ∈ Y.v610481) : φ.real x ∈ X.v610481 := by
  obtain ⟨a, ha, rfl⟩ := w030019.1 h
  exact ⟨_, φ.lattice a ha, (φ.w871221 a).symm⟩

def Hom.comp (χ : Hom X W) (φ : Hom Y X) : Hom Y W where
  w129731 := χ.w129731 ∘ₗ φ.w129731
  real := χ.real ∘ₗ φ.real
  w871221 a := by simp [φ.w871221, χ.w871221]
  linear := by
    obtain ⟨M, hM⟩ := χ.linear
    obtain ⟨N, hN⟩ := φ.linear
    exact ⟨M * N, fun a => by rw [LinearMap.comp_apply, hM, hN, mulVec_mulVec]⟩
  lattice a h := χ.lattice _ (φ.lattice a h)
  action σ a a' h := χ.action σ _ _ (φ.action σ a a' h)

theorem Hom.v917309.comp {χ : Hom X W} {φ : Hom Y X} (h : χ.v917309) (h' : φ.v917309) :
    (χ.comp φ).v917309 :=
  ⟨fun a b => (h.isometry _ _).trans (h'.isometry a b), fun a o => h'.reflects a (h.reflects _ o)⟩

variable (X) in
def Hom.v011996 : Hom X X := ⟨.id, .id, fun _ => rfl, ⟨1, fun _ => (one_mulVec _).symm⟩, fun _ h => h, fun _ _ _ h => h⟩

theorem Hom.w539934 : (Hom.v011996 X).v917309 := ⟨fun _ _ => rfl, fun _ h => h⟩

end w595962.w544855
