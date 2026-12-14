import P.M50454

noncomputable section

namespace w439130.w705092.v028199

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open w772194 (v506607 w142498)

theorem w311330 (l : v602443) (X : Type) [TopologicalSpace X]
    (C : w166840 X 1) (hC : C.w169128) : C.v838020 0 = 0 := by
  set f : X → ℂ := fun x => MvPolynomial.eval (C.p x) (1 : MvPolynomial (Fin 1) ℂ) with hf
  have w245098 : C.w418478 f := (l.w998366 1 X C hC).1 1
  have w713276 : ∀ x ∈ C.Ω, f x ≠ 0 := fun x _ => by simp [f]
  have h := (l.degree X C hC).2.2.1 f w245098 w713276
  have w990265 : (fun x => Real.log (‖f x‖ ^ 2)) = (0 : X → ℝ) := by
    funext x
    simp [f]
  rwa [w990265] at h

theorem w338143 : w349308 := by
  intro l hE X _ C B m hC hB hm
  obtain ⟨k, β, e, σ, r, w234761⟩ := l.w076362 X C hC
  have h1 := hE X C k β e σ r B m hC w234761 hB hm
  have h0 := hE X C k β e σ r 0 1 hC w234761 (l.w998366 1 X C hC).2.2.2.2.2.1 le_rfl
  have hz := w311330 l X C hC
  have hα : (0 : X → ℝ) + ((1 : ℕ) : ℝ) • C.α = C.α := by simp
  rw [hα, hz] at h0
  simp only [w166840.w236986]
  push_cast at h0 ⊢
  linarith

end w439130.w705092.v028199
