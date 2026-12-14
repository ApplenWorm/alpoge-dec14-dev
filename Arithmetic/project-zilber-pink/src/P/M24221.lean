module
public import P.M91323

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086.w993584.w128946
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : w178017 L} {c cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

theorem w331669 {q q' : ℕ} (h : q = q') {A : w131897 → w778835 w.D q} {B : w131897 → w778835 w.D q'} (hAB : HEq A B) :
    w.w623945 1 A = w.w623945 1 B := by
  subst h
  rw [eq_of_heq hAB]

open w883580.Field.v690086.w993584.w323032 in
theorem w167434 {ν : Type} [Fintype ν] [DecidableEq ν] {c₂ : ℕ} {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)]
    (K : w446630 w c₂ cF sc g w465045 σ p κ) {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hK : K.w702867 w340002 a)
    {X : ∀ γ, w131897 → w778835 w.D (w340002 γ)} (hX : w369767 fun o γ => X γ o) {x y : ν} {hxy : x ≠ y} {τ : L ≃ₐ[ℚ] L}
    {w056814 : ℝ} {w696289 : w646399 w sc g c (w130799 x y) Unit (w378841 w w340002 x y) (w778835 w.D (w340002 y)) (w340002 x) (w510497 w340002 x y)}
    (w886503 : w750388 x y hxy X a τ w056814 w696289) {w740071 : ν → ℕ} [∀ γ, NeZero (w740071 γ)] (hK' : K.w702867 w740071 a)
    (hQ : ∀ γ, γ ≠ x → w740071 γ = w340002 γ) {o : ℝ} (Λ' : w.w889322 sc ν w740071 a o) (X' : ∀ γ, w131897 → w778835 w.D (w740071 γ))
    (hX' : ∀ γ, w369767 (X' γ)) (w477127 : ∀ γ, γ ≠ x → HEq (X' γ) (X γ)) :
    w.w937997 sc w696289.a (fun α => α.elim (w.w623945 1 (X' x)) fun γ => w.w623945 1 (w696289.U γ)) (Λ'.v749107 X') := by
  have hω : w.w231743 sc.ω := K.w654594.2.2.1.2.1
  have h := w178017.w937997.v182645 w hω (w585325 x y hxy).symm (fun i => (hK'.1 i).1) (Λ'.w657814 hX')
  obtain ⟨-, -, -, -, -, hUy, w378539, ha⟩ := w886503
  have ha' : w696289.a = fun i => a ((w585325 x y hxy).symm.symm i.1, i.2) := funext ha
  have hV : (fun α : Option (w130799 x y ⊕ Unit) => α.elim (w.w623945 1 (X' x)) fun γ => w.w623945 1 (w696289.U γ)) =
      fun β => w.w623945 1 (X' ((w585325 x y hxy).symm.symm β)) := by
    funext β
    rcases β with _ | (γ | ⟨⟩)
    · rfl
    · show w.w623945 1 (w696289.U (.inl γ)) = w.w623945 1 (X' γ.1)
      rw [w378539]
      exact (w331669 (hQ γ.1 γ.2.1) (w477127 γ.1 γ.2.1)).symm
    · show w.w623945 1 (w696289.U (.inr ())) = w.w623945 1 (X' y)
      rw [hUy]
      exact (w331669 (hQ y hxy.symm) (w477127 y hxy.symm)).symm
  rw [ha', hV]
  exact h

end w883580.Field.v690086.w993584.w128946
