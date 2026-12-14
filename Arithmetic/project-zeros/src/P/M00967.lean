module

public import P.M22798
import P.M34807
import P.M62551
import P.M73837
import P.M74183
import P.M01722
import P.M97326
import P.M81169
import P.M10674
import P.M94857

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373
open w357961 w357961.w080701 w903466 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w883580.Field.v690086.w178017 L}

theorem w665105 {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, w131897 → Γ i} (hX : w369767 (fun o i => X i o)) (y : ν → w.W.M.F) (hy : ∀ i, w521195 (y i)) (hf : ∀ i, v050344 (X i) (y i))
    {s : Finset ν} {i : ν} (hi : i ∉ s) : w381257 (insert i s) y = y i ⊞₂ w381257 s y := by
  have hI : w380137 X := (w834876.mp hX).2
  haveI := w.toExt.w175832
  obtain ⟨K, hK, w275887, -⟩ := w525773 (W := w.W) hI (x := y) (fun i => ⟨hy i, hf i⟩)
  unfold w381257
  rw [w046331.w092999 hK (List.Perm.map y (Finset.toList_insert hi))
    (fun x hx => by obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx; exact w275887 j)]
  rfl

theorem w352778 {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : Option ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, w131897 → Γ i} (hX : w369767 (fun o i => X i o)) (y : Option ν → w.W.M.F) (hy : ∀ i, w521195 (y i))
    (hf : ∀ i, v050344 (X i) (y i)) :
    w381257 Finset.univ y = y none ⊞₂ w381257 Finset.univ fun i => y (some i) := by
  have hI : w380137 X := (w834876.mp hX).2
  haveI := w.toExt.w175832
  obtain ⟨K, hK, w275887, -⟩ := w525773 (W := w.W) hI (x := y) (fun i => ⟨hy i, hf i⟩)
  have hu : (Finset.univ : Finset (Option ν)) = insert none (Finset.univ.map Function.Embedding.some) := by
    ext i; cases i <;> simp
  rw [hu, w665105 hX y hy hf (by simp), w368836.w200271 hK Function.Embedding.some
    (fun i _ => w275887 _)]
  rfl

theorem w490051 {ν ν' : Type} [Fintype ν] [DecidableEq ν] [Fintype ν'] [DecidableEq ν']
    {Γ : ν ⊕ ν' → Type} [∀ i, Fintype (Γ i)] {X : ∀ i, w131897 → Γ i} (hX : w369767 (fun o i => X i o))
    (y : ν ⊕ ν' → w.W.M.F) (hy : ∀ i, w521195 (y i)) (hf : ∀ i, v050344 (X i) (y i)) :
    w381257 Finset.univ y = (w381257 Finset.univ fun i => y (Sum.inl i)) ⊞₂ w381257 Finset.univ fun i => y (Sum.inr i) := by
  have hI : w380137 X := (w834876.mp hX).2
  haveI := w.toExt.w175832
  obtain ⟨K, hK, w275887, -⟩ := w525773 (W := w.W) hI (x := y) (fun i => ⟨hy i, hf i⟩)
  have hmem : ∀ l : List (ν ⊕ ν'), (l.map y).foldr (· ⊞₂ ·) 0 ∈ K := by
    intro l
    induction l with
    | nil => exact hK.zero
    | cons a l ih => exact hK.box _ (w275887 a) _ ih
  have w424023 : ∀ (l : List (ν ⊕ ν')) (B : w.W.M.F), B ∈ K →
      (l.map y).foldr (· ⊞₂ ·) B = (l.map y).foldr (· ⊞₂ ·) 0 ⊞₂ B := by
    intro l B hB
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons, ih]
      exact (w903466.w062227.v084743 hK (w275887 a) (hmem l) hB).symm
  have w063764 : (Finset.univ : Finset (ν ⊕ ν')).toList.Perm
      ((Finset.univ : Finset ν).toList.map Sum.inl ++ (Finset.univ : Finset ν').toList.map Sum.inr) := by
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ?_).mpr ?_
    · refine List.Nodup.append ((Finset.nodup_toList _).map Sum.inl_injective)
        ((Finset.nodup_toList _).map Sum.inr_injective) ?_
      simp [List.Disjoint]
    · intro i; cases i <;> simp
  unfold w381257
  rw [w046331.w092999 hK (List.Perm.map y w063764)
    (fun x hx => by obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx; exact w275887 j)]
  rw [List.map_append, List.foldr_append, w424023 _ _ (hmem _)]
  simp [List.map_map, Function.comp_def]

theorem w398724 {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, w131897 → Γ i} (hX : w369767 (fun o i => X i o)) (y : ν → w.W.M.F) (hy : ∀ i, w521195 (y i)) (hf : ∀ i, v050344 (X i) (y i)) :
    w521195 (w381257 Finset.univ y) := by
  have hI : w380137 X := (w834876.mp hX).2
  haveI := w.toExt.w175832
  obtain ⟨hN, -, -, -⟩ := w890687 (W := w.W) (Z' := fun _ : w131897 => ()) hI
    (v724198.w873154 (Loc.v361912 hI.1)) (fun i => w883580.Field.v690086.w763190.w150268 w.tov166225 (X i))
    (fun i x hx => ⟨hx.2, hx.1⟩) (x := y) (x' := y) (fun i => ⟨hf i, hy i⟩) (fun i => ⟨hf i, hy i⟩)
    (y := 0) (y' := 0) (v887503.w918122 _) (v887503.w918122 _)
  exact hN

theorem w185167 {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, w131897 → Γ i} (hX : w369767 (fun o i => X i o)) (y : ν → w.W.M.F) (hy : ∀ i, w521195 (y i)) (hf : ∀ i, v050344 (X i) (y i)) :
    v050344 (fun o i => X i o) (w381257 Finset.univ y) := by
  intro g hg
  rw [w093033]
  refine w660159 fun i _ => ?_
  have key : w205776 g (X i) = X i :=
    congrArg (fun W : w131897 → (∀ j, Γ j) => (fun v : (∀ j, Γ j) => v i) ∘ W) hg
  exact hf i g key

end w920300.v476373
