module

public import P.M97387
public import P.M36795
public import P.M13429

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace w920300.w379801
open w357961 w903466 v767560 w080701 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L}

theorem w640158 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {T : w131897 → Γ} {T' : w131897 → Δ}
    (hT : w369767 (v908891 T T')) {A B : Set h.W.M.F} (hA : ∀ y ∈ A, v050344 T y) (hB : ∀ z ∈ B, v050344 T' z) :
    w355524 h A B := by
  obtain ⟨g, I, I', hd, hI, hI'⟩ := w894829.w731748 (w115140.w882778 hT)
  exact ⟨g, I, I', hd, fun y hy => ((hA y hy).smul g).w658189 hI, fun z hz => ((hB z hz).smul g).w658189 hI'⟩

end w920300.w379801
