import Mathlib
set_option autoImplicit false

namespace w249175.P.w231548
open CategoryTheory Additive MonObj

theorem mul {G : Type} [AddCommGroup G] {T : Set G} {M : AddSubgroup G} {N : ℕ} (h : ∀ Q ∈ T, N • Q ∈ M) {Q : G} (m : Q ∈ AddSubgroup.closure T) : N • Q ∈ M :=
  AddSubgroup.closure_induction (p := fun Q _ => N • Q ∈ M) h (by rw [nsmul_zero]; exact zero_mem M) (fun _ _ _ _ a b => by rw [nsmul_add]; exact add_mem a b)
    (fun _ _ a => by rw [neg_nsmul]; exact neg_mem a) m
theorem w373349 {G : Type} [AddGroup G] {S : Set G} {M : AddSubgroup G} {N : ℕ} (φ : G →+ G) (h : ∀ P ∈ S, φ P ∈ M) {P : G} (m : N • P ∈ AddSubgroup.closure S) : N • φ P ∈ M :=
  map_nsmul φ N P ▸ (AddSubgroup.closure_le (M.comap φ)).2 h m
theorem hom {C : Type 1} [Category.{0} C] [CartesianMonoidalCategory C] {X Y : C} [MonObj Y] (f : Y ⟶ Y) (h : IsMonHom f) :
    ∃ φ : Additive (X ⟶ Y) →+ Additive (X ⟶ Y), ∀ P, φ P = ofMul (toMul P ≫ f) := ⟨(IsMonHom.monoidHom f X).toAdditive, fun _ => rfl⟩

end w249175.P.w231548
