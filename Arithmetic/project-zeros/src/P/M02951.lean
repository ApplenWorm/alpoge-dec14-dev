module

public import P.M22798
import P.M34807
import P.M62551
import P.M73837
import P.M74183
import P.M01722
import P.M52599

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373
open w357961 w357961.w080701 w903466 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w883580.Field.v690086.w178017 L}

theorem w222469 {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, w131897 → Γ i} (hX : w369767 (fun o i => X i o)) (y : ν → w.W.M.F) (hy : ∀ i, w521195 (y i)) (hf : ∀ i, v050344 (X i) (y i))
    {ν' : Type} [Fintype ν'] (e : ν' ≃ ν) : w381257 Finset.univ (y ∘ e) = w381257 Finset.univ y := by
  have hI : w380137 X := (w834876.mp hX).2
  haveI := w.toExt.w175832
  obtain ⟨K, hK, w275887, -⟩ := w525773 (W := w.W) hI (x := y) (fun i => ⟨hy i, hf i⟩)
  have hm := hK.w200271 e.toEmbedding (t := Finset.univ) (u := y) (fun i _ => w275887 (e i))
  rw [Finset.map_univ_equiv] at hm
  exact hm.symm


theorem w862793 {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, w131897 → Γ i} (hX : w369767 (fun o i => X i o)) (y y' : ν → w.W.M.F) (hy : ∀ i, w521195 (y i)) (hy' : ∀ i, w521195 (y' i))
    (hf : ∀ i, v050344 (X i) (y i)) (hf' : ∀ i, v050344 (X i) (y' i)) :
    w530770 (w381257 Finset.univ y) (w381257 Finset.univ y') = ∑ i, w530770 (y i) (y' i) := by
  have hI : w380137 X := (w834876.mp hX).2
  haveI := w.toExt.w175832
  obtain ⟨-, -, hip, -⟩ := w890687 (W := w.W) (Z' := fun _ : w131897 => ()) hI
    (v724198.w873154 (Loc.v361912 hI.1)) (fun i => w883580.Field.v690086.w763190.w150268 w.tov166225 (X i))
    (fun i x hx => ⟨hx.2, hx.1⟩) (x := y) (x' := y') (fun i => ⟨hf i, hy i⟩) (fun i => ⟨hf' i, hy' i⟩)
    (y := 0) (y' := 0) (v887503.w918122 _) (v887503.w918122 _)
  simpa [w530770] using hip


theorem w527373 {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, w131897 → Γ i} (hX : w369767 (fun o i => X i o)) (y y' : ν → w.W.M.F) (hy : ∀ i, w521195 (y i)) (hy' : ∀ i, w521195 (y' i))
    (hf : ∀ i, v050344 (X i) (y i)) (hf' : ∀ i, v050344 (X i) (y' i)) :
    dist (w381257 Finset.univ y) (w381257 Finset.univ y') ^ 2 = ∑ i, dist (y i) (y' i) ^ 2 :=
  w883580.Field.v690086.w780726 w.tov166225 (w834876.mp hX).2 y y' (fun i => ⟨hf i, hy i⟩) (fun i => ⟨hf' i, hy' i⟩)


end w920300.v476373
