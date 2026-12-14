module
public import P.M81092
public import P.M79256
public import P.M44888
public import P.M62551
public import P.M74183

@[expose] public section

noncomputable section
namespace w920300.v850939.w416829

open w883580 w883580.Field.v690086
open w357961 w357961.w080701 w357961.w080701.w063112 w903466 w883580.Field
open scoped NNReal

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w489257 {w : w178017 L} {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (e : σ ≃ τ) {sc : w816080} {q : τ → ℕ} [∀ β, NeZero (q β)] {a : τ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : ∀ β, w.w464112 sc (q β) (a β)) {R D ε : ℝ} (h : w089674 w (fun α => J (e α)) R D ε) :
    w089674 w J R D ε := by
  classical
  intro X hX
  have hX' : w369767 fun o (α : σ) => X (e α) o :=
    w523873 hX (Equiv.piCongrLeft' (fun β => w778835 w.D (q β)) e.symm)
  have w363308 : w.w551967 J X = w.w551967 (fun α => J (e α)) (fun α => X (e α)) := by
    have : w.W.IsDense := w.toExt.w175832
    obtain ⟨w815779, hXI⟩ := (w834876 (E := X)).mp hX
    have w362383 := w178017.w805598 w J X w815779
    obtain ⟨K, hK, hmem, -⟩ := w525773 hXI (x := fun β => w.w713064 (J β) (X β))
      fun β => ⟨(w362383.1 β).2, (w362383.1 β).1⟩
    have w428092 := w900014 hK e.toEmbedding Finset.univ
      (u := fun β => w.w713064 (J β) (X β)) fun i _ => hmem i
    rw [Finset.map_univ_equiv] at w428092
    unfold w178017.w551967
    exact w428092
  rw [w363308, ← Fintype.card_congr e]
  exact h _ hX'

end w920300.v850939.w416829
