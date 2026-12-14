module
public import P.M96460
public import P.M51577
public import P.M10057
public import P.M81169

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

section Flat
variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {𝒦 : Set X}

theorem w344417 (h : w062227 𝒦) {x y z : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (hz : z ∈ 𝒦) :
    x ⊞₂ (y ⊞₂ z) = (x ⊞₂ y) ⊞₂ z := by
  have h1 := w368836.w703333 h hy hz hx h.zero
  rw [w360789, w360789] at h1
  rw [w661912 x (y ⊞₂ z), h1, w661912 y x]

theorem w208950 (h : w062227 𝒦) {ι : Type} (s : Finset ι) {u : ι → X} (hu : ∀ i, u i ∈ 𝒦) :
    w381257 s u ∈ 𝒦 := by
  unfold w381257
  induction s.toList with
  | nil => exact h.zero
  | cons b l ih => exact h.box _ (hu b) _ ih

theorem w532483 (h : w062227 𝒦) {ι : Type} [DecidableEq ι] {s t : Finset ι} (hst : Disjoint s t)
    {u : ι → X} (hu : ∀ i, u i ∈ 𝒦) : w381257 (s ∪ t) u = w381257 s u ⊞₂ w381257 t u := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hat : a ∉ s ∪ t := by
      simp only [Finset.mem_union, not_or]
      exact ⟨ha, Finset.disjoint_left.1 hst (Finset.mem_insert_self a s)⟩
    rw [Finset.insert_union, w665105 h hat (fun i _ => hu i), w665105 h ha (fun i _ => hu i),
      ih (Finset.disjoint_of_subset_left (Finset.subset_insert a s) hst)]
    exact w344417 h (hu a) (w208950 h s hu) (w208950 h t hu)

theorem w534608 (h : w062227 𝒦) {σ τ : Type} [Fintype σ] [Fintype τ] [DecidableEq σ]
    [DecidableEq τ] {u : σ ⊕ τ → X} (hu : ∀ i, u i ∈ 𝒦) :
    w381257 Finset.univ u = w381257 Finset.univ (fun α => u (Sum.inl α)) ⊞₂ w381257 Finset.univ (fun β => u (Sum.inr β)) := by
  have huniv : (Finset.univ : Finset (σ ⊕ τ)) =
      Finset.univ.map Function.Embedding.inl ∪ Finset.univ.map Function.Embedding.inr := by
    ext x
    cases x <;> simp
  have hd : Disjoint (Finset.univ.map (Function.Embedding.inl : σ ↪ σ ⊕ τ))
      (Finset.univ.map (Function.Embedding.inr : τ ↪ σ ⊕ τ)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_map, Finset.mem_univ, true_and] at hx hx'
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, hb⟩ := hx'
    cases hb
  rw [huniv, w532483 h hd hu, w368836.w200271 h _ (fun i _ => hu _),
    w368836.w200271 h _ (fun i _ => hu _)]
  rfl

end Flat

end w883580
