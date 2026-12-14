module
public import P.M68006
public import P.M10850
public import P.M74792
public import P.M59972

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w883580.Field.v690086.w993584.w022412.w083308

open w357961 w357961.w080701 w357961.w080701.w063112 w903466 w904492 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584
  w883580.Field.v690086.w993584.w323032

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : w178017 L} {c cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : w446630 w c cF sc g w465045 σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {w257478 : ℝ} {Λ : w.w889322 sc ν w340002 a w257478}
  {X : ∀ γ, w131897 → w778835 w.D (w340002 γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : w413662 K w340002 a w257478 Λ X x y lo hi pos α₀ lo' hi'} {w788604 : L ≃ₐ[ℚ] L} (w488775 : w022412 I w788604)

theorem w379506 (v : w488775.C) : ∃ g : w328301, ∀ γ, w205776 g (X γ) = Function.update X x (w488775.D.w248530 v) γ := by
  obtain ⟨-, -, hXD, -, -, hUy, -, -⟩ := w488775.hD
  obtain ⟨g, hg1, hg2⟩ := w336399.w738202 w X I.w405995 I.hxy (w488775.D.ul v)
  refine ⟨g, fun γ => ?_⟩
  rcases eq_or_ne γ x with rfl | hγ
  · rw [Function.update_self, hg1]
    (simp only [w196957.w248530, w196957.Y, hXD, hUy]) <;> rfl
  · rw [Function.update_of_ne hγ, hg2 γ hγ]

theorem w287994 (v : w488775.C) : w369767 (w488775.D.w248530 v) := by
  obtain ⟨g, hg⟩ := w379506 w488775 v
  have h := w369767.w205776 (w336399.w613329 w X I.w405995 x) g
  rwa [hg, Function.update_self] at h

theorem w695527 (v : w488775.C) : Loc (w.w623945 1 (w488775.D.w248530 v)) := (w287994 w488775 v).1.comp (w136914 (w.v072991 1))

theorem w493381 (v : w488775.C) : ∃ g : w328301, w488775.v756376 v = g • Λ.v749107 X ∧ w488775.v184954 v = g • w488775.w910697.v749107 X := by
  obtain ⟨g, hg⟩ := w379506 w488775 v
  exact ⟨g, (w864223.w827110 Λ X _ (w336399.w613329 w X I.w405995) g hg).symm,
    (w864223.w827110 w488775.w910697 X _ (w336399.w613329 w X I.w405995) g hg).symm⟩

theorem w682334 : w488775.D.w248530 w488775.D.c₀ = X x := by
  obtain ⟨-, -, hXD, -⟩ := w488775.hD
  funext o
  simp [w196957.w248530, w488775.D.w486850, hXD, w251105, w883580.Field.w757679]

theorem w165485 : w488775.v756376 w488775.D.c₀ = Λ.v749107 X := by
  unfold w022412.v756376
  rw [w682334, Function.update_eq_self]

theorem w759812 : w488775.v184954 w488775.D.c₀ = w488775.w910697.v749107 X := by
  unfold w022412.v184954
  rw [w682334, Function.update_eq_self]

theorem w218509 (hpos : Function.Injective pos) (hy : y ∉ Set.range pos) :
    Function.Injective (Function.update pos α₀ y) := by
  intro a b hab
  by_cases ha : a = α₀ <;> by_cases hb : b = α₀
  · rw [ha, hb]
  · rw [ha, Function.update_self, Function.update_of_ne hb] at hab
    exact absurd ⟨b, hab.symm⟩ hy
  · rw [hb, Function.update_of_ne ha, Function.update_self] at hab
    exact absurd ⟨a, hab⟩ hy
  · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
    exact hpos hab

end w883580.Field.v690086.w993584.w022412.w083308
