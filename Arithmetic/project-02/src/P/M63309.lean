module
public import P.M84485

@[expose] public section

noncomputable section

namespace w439130.w250134
open w439130.V.w618655 NumberField Polynomial w563048.V w655421
open scoped Polynomial.Bivariate

private theorem w999356 : w767388 fun b => (b + 2) ^ (b + 2) :=
  ⟨fun _ _ hab => (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)),
    fun _ => le_rfl⟩

theorem w632136 {Ω : Type*} {F : Ω → Type} [∀ o, Field (F o)]
    [∀ o, NumberField (F o)] {H : Ω → ℝ} {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)]
    {x y w : ∀ o, K o} {n : ℕ} (h : ∀ o, w698571 (F o) (H o) (x o) (y o) n (w o)) :
    w ∈ w179269 F H x y := by
  choose P Q hP hQ w713276 hw using h
  obtain ⟨p, hp, -⟩ := w943866.w126647 w999356 (i := 0) (b := n) P hP
  obtain ⟨q, hq, -⟩ := w943866.w126647 w999356 (i := 0) (b := n) Q hQ
  refine ⟨p, q, fun o => ?_⟩
  rw [w576631, w576631, hp o, hq o]
  exact ⟨w713276 o, hw o⟩

theorem w545802 {g d c k n : ℕ} {Ω : Type} {X : Ω → w194980 g d} {J : Ω → ℝ}
    {e : ∀ o, Fin (w738265 g d) → (X o).K} {la : Fin 3 → Fin (w738265 g d) → Fin (c + 1)}
    {t : ∀ o, (X o).K} (h : ∀ o, (X o).w854440 (J o) (e o) la k n (t o)) :
    w030277 X J e la k t :=
  ⟨fun o => (h o).mem, w632136 fun o => (h o).small⟩

end w439130.w250134
