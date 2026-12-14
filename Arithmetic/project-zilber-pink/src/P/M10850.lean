module
public import P.M07382

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w883580.Field.v690086.w993584.w022412.w336399

open w357961 w357961.w080701 w357961.w080701.w063112 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w738202 (w : w178017 L) {ν : Type} [Fintype ν] [DecidableEq ν] {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)]
    (X : ∀ γ, w131897 → w778835 w.D (w340002 γ)) (hX : w369767 fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) (u : 𝓞 L) :
    ∃ g : w328301, w205776 g (X x) = w.w425505 1 (X x) (fun o => u * w.w623945 1 (X y) o) ∧
      ∀ γ, γ ≠ x → w205776 g (X γ) = X γ := by
  let Z : w131897 → (∀ γ : {γ // γ ≠ x}, w778835 w.D (w340002 γ)) := fun o γ => X γ o
  have hsplit : w369767 (v908891 (X x) Z) := w523873 hX (Equiv.piSplitAt x fun γ => w778835 w.D (w340002 γ))
  obtain ⟨w495200, -, hind⟩ := w250976.1 hsplit
  let e : (∀ γ : {γ // γ ≠ x}, w778835 w.D (w340002 γ)) → w778835 w.D (w340002 x) ≃ w778835 w.D (w340002 x) := fun z =>
    Equiv.addRight (w909024 (w.v072991 1) (w340002 x) (u * w136914 (w.v072991 1) (z ⟨y, hxy.symm⟩)))
  obtain ⟨g, hg1, hg2⟩ := w707265 w495200 hind e
  refine ⟨g, by rw [hg1]; rfl, fun γ hγ => ?_⟩
  funext o
  exact congrFun (congrFun hg2 o) ⟨γ, hγ⟩

theorem w613329 (w : w178017 L) {ν : Type} [Fintype ν] [DecidableEq ν] {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)]
    (X : ∀ γ, w131897 → w778835 w.D (w340002 γ)) (hX : w369767 fun o γ => X γ o) (x : ν) : w369767 (X x) :=
  (w250976.1 (w523873 hX (Equiv.piSplitAt x fun γ => w778835 w.D (w340002 γ)))).1

theorem w358143 {w : w178017 L} (g : w328301) (y : w.W.M.F) : w225675 (g • y) = w225675 y := by
  have h := w446982 g y y
  rw [w206583, w206583] at h
  exact (pow_left_inj₀ (w603083 _) (w603083 _) two_ne_zero).1 h

end w883580.Field.v690086.w993584.w022412.w336399
