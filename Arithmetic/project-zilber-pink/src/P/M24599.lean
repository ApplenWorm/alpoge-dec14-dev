module
public import P.M92117
public import P.M70893
public import P.M74183

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w495985
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : w178017 L} {c c₂ cF : ℕ} {sc : w816080} {g : w566519} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
  {iA w563421 : κ → ℕ} {S : κ → v088177 g} {q : κ → ℕ} [∀ α, NeZero (q α)]
  {J : ∀ α, w.w464112 sc (q α) (fun τ' => (w148808 σ (g.w368565 (iA α) (w563421 α)) (S α) τ').w321324)}
  {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] {X : ∀ α, w131897 → w778835 w.D (q α)}
  {V : ∀ α, w131897 → Θ α} {Ps : Finset (v921748 L)}

theorem w702349 {ι : Type} [Fintype ι] [DecidableEq ι] {C : ι → Type} [∀ γ, Fintype (C γ)]
    {w046264 : ∀ γ, w131897 → C γ} (h : w369767 fun o γ => w046264 γ o) {f : κ → ι} (hf : Function.Injective f) :
    w369767 fun o α => w046264 (f α) o := by
  classical
  have h₀ := w063112.w523873 h (Equiv.piEquivPiSubtypeProd (fun γ => γ ∈ Set.range f) C)
  have h₁ := w063112.w812984 h₀
  exact w063112.w523873 h₁ (Equiv.piCongrLeft' (fun b : Set.range f => C b.1) (Equiv.ofInjective f hf).symm)

open Classical in
theorem w602893 (U : w202108 w c c₂ cF sc g σ iA w563421 S q J X V Ps) :
    letI := U.lv.w536504; w369767 (fun o γ => U.lv.w117843 γ o) := by
  letI := U.lv.w536504
  exact w063112.w812984 U.lv.w802675

open Classical in
theorem w031342 (U : w202108 w c c₂ cF sc g σ iA w563421 S q J X V Ps) {f : κ → w820567 κ Ps sc.n}
    (hf : Function.Injective f) : letI := U.lv.w536504; w369767 (fun o α => U.lv.w117843 (f α) o) := by
  letI := U.lv.w536504
  exact w702349 (w046264 := fun γ => U.lv.w117843 γ) (w602893 U) hf

open Classical in
theorem w945056 (U : w202108 w c c₂ cF sc g σ iA w563421 S q J X V Ps) (ω : ℕ) [NeZero ω] :
    letI := U.lv.w536504; ∃ W : κ → w131897 → w778835 w.D ω, w369767 (fun o => ((fun γ => U.lv.w117843 γ o), (fun α => W α o))) := by
  letI := U.lv.w536504
  obtain ⟨E, hE, hI⟩ := w357961.w080701.w264918 (κ → w778835 w.D ω) (w602893 U).1
  exact ⟨fun α o => E o α, w250976.2 ⟨w602893 U, hE, hI.symm⟩⟩

end w883580.Field.v690086.w993584.w495985
