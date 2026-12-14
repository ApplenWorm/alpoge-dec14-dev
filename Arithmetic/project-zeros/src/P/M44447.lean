module
public import P.M91504
public import P.M28661
public import P.M81169
public import P.M10674
public import P.M44888

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace w920300.w541013.w134786
open w357961 w903466 v767560 w357961.w080701

variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {K : Set X}

theorem w787846 (h : w062227 K) {α : Type} [Fintype α] (u : Option α → X) (hu : ∀ i, u i ∈ K) :
    w381257 Finset.univ u = u none ⊞₂ w381257 Finset.univ fun a => u (some a) := by
  classical
  have hU : (Finset.univ : Finset (Option α)) = insert none (Finset.univ.map Function.Embedding.some) := by
    ext i; cases i <;> simp
  have hn : none ∉ (Finset.univ : Finset α).map Function.Embedding.some := by simp
  rw [hU, w665105 h hn (fun i _ => hu i),
    w368836.w200271 h Function.Embedding.some (fun i _ => hu _)]
  rfl

theorem w860291 (h : w062227 K) {ι : Type} [Fintype ι] (u : Option (Option ι) → X)
    (hu : ∀ i, u i ∈ K) :
    w381257 Finset.univ u = u none ⊞₂ u (some none) ⊞₂ w381257 Finset.univ fun z => u (some (some z)) := by
  rw [w787846 h u hu, w787846 h (fun a => u (some a)) (fun a => hu _),
    w062227.v084743 h (hu _) (hu _) (w883580.w517659 h _ fun i _ => hu _)]

end w920300.w541013.w134786

end
