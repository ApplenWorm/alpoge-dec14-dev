module

public import P.M02951
public import P.M00967

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w928864
open w357961 w357961.w080701 w903466 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w883580.Field.v690086.w178017 L}

theorem w613329 {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, w131897 → Γ i} (hX : w369767 (fun o i => X i o)) (i : ν) : w369767 (X i) :=
  (w834876.mp hX).1 i

theorem w352778 {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : Option ι → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, w131897 → Γ i} (hX : w369767 (fun o i => X i o)) (y : Option ι → w.W.M.F) (hy : ∀ i, w521195 (y i))
    (hf : ∀ i, v050344 (X i) (y i)) :
    w381257 Finset.univ y = y none ⊞₂ w381257 Finset.univ (fun i => y (some i)) :=
  w920300.v476373.w352778 hX y hy hf

theorem w582259 {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : Option ι → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, w131897 → Γ i} (hX : w369767 (fun o i => X i o)) (y y' : Option ι → w.W.M.F) (hy : ∀ i, w521195 (y i))
    (hy' : ∀ i, w521195 (y' i)) (hf : ∀ i, v050344 (X i) (y i)) (hf' : ∀ i, v050344 (X i) (y' i)) :
    w530770 (y none) (w381257 Finset.univ fun i => y' (some i)) = 0 := by
  have h0 : w521195 (0 : w.W.M.F) := fun p _ => by simp
  let u : Option ι → w.W.M.F := fun i => Option.elim i (y none) fun _ => 0
  let u' : Option ι → w.W.M.F := fun i => Option.elim i 0 fun j => y' (some j)
  have w506213 : ∀ i, w521195 (u i) := by
    intro i; rcases i with _ | j
    · exact hy none
    · exact h0
  have w909123 : ∀ i, w521195 (u' i) := by
    intro i; rcases i with _ | j
    · exact h0
    · exact hy' (some j)
  have huf : ∀ i, v050344 (X i) (u i) := by
    intro i; rcases i with _ | j
    · exact hf none
    · exact fun g _ => w834850 g
  have w879824 : ∀ i, v050344 (X i) (u' i) := by
    intro i; rcases i with _ | j
    · exact fun g _ => w834850 g
    · exact hf' (some j)
  have hb : w381257 Finset.univ u = y none :=
    w352282.w191323 (Finset.mem_univ none) fun i _ hi => by
      rcases i with _ | j
      · exact absurd rfl hi
      · rfl
  have hb' : w381257 Finset.univ u' = w381257 Finset.univ fun i => y' (some i) := by
    rw [w920300.v476373.w352778 hX u' w909123 w879824]
    show (0 : w.W.M.F) ⊞₂ w381257 Finset.univ (fun i => y' (some i)) = _
    simp
  have key := w920300.v476373.w862793 hX u u' w506213 w909123 huf w879824
  rw [hb, hb'] at key
  rw [key]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases i with _ | j
  · show w530770 (y none) 0 = 0
    simp
  · show w530770 0 (y' (some j)) = 0
    simp

end w920300.w541013.w928864

end
