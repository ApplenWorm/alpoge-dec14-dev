module

public import P.M28661

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 w357961.w080701

variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {K : Set X}

theorem w517659 (h : w062227 K) {σ : Type} (s : Finset σ) {u : σ → X} (hu : ∀ i ∈ s, u i ∈ K) :
    w381257 s u ∈ K := by
  have hl : ∀ l : List X, (∀ x ∈ l, x ∈ K) → l.foldr (· ⊞₂ ·) 0 ∈ K := by
    intro l
    induction l with
    | nil => intro _; exact h.zero
    | cons a l ih =>
      intro w789970
      exact h.box _ (w789970 a (List.mem_cons_self ..)) _ (ih fun x hx => w789970 x (List.mem_cons_of_mem _ hx))
  unfold w381257
  apply hl
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact hu i (Finset.mem_toList.mp hi)

theorem w199003 {σ : Type} (u : σ → X) : w381257 (∅ : Finset σ) u = 0 := by
  unfold w381257
  simp

theorem w036471 (h : w062227 K) {σ : Type} [DecidableEq σ] {s s' : Finset σ} (hd : Disjoint s s')
    {u : σ → X} (hu : ∀ i ∈ s ∪ s', u i ∈ K) : w381257 (s ∪ s') u = w381257 s u ⊞₂ w381257 s' u := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.empty_union, w199003, w305512]
  | @insert a s ha ih =>
    have hd' : Disjoint s s' := Finset.disjoint_of_subset_left (Finset.subset_insert a s) hd
    have w715274 : a ∉ s' := Finset.disjoint_left.mp hd (Finset.mem_insert_self a s)
    have hu' : ∀ i ∈ s ∪ s', u i ∈ K := fun i hi => hu i (by
      rcases Finset.mem_union.mp hi with hi | hi
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hi)
      · exact Finset.mem_union_right _ hi)
    have hna : a ∉ s ∪ s' := by
      intro hm
      rcases Finset.mem_union.mp hm with hm | hm
      · exact ha hm
      · exact w715274 hm
    rw [Finset.insert_union, w665105 h hna (fun i hi => hu i (by rw [Finset.insert_union]; exact hi)),
      ih hd' hu', w665105 h ha (fun i hi => hu i (Finset.mem_union_left _ hi))]
    have hua : u a ∈ K := hu a (Finset.mem_union_left _ (Finset.mem_insert_self a s))
    have hs : w381257 s u ∈ K := w517659 h s fun i hi => hu' i (Finset.mem_union_left _ hi)
    have hs' : w381257 s' u ∈ K := w517659 h s' fun i hi => hu' i (Finset.mem_union_right _ hi)
    exact (h.v084743 hua hs hs').symm

theorem w900014 (h : w062227 K) {σ τ : Type} [DecidableEq σ] [DecidableEq τ] (e : σ ↪ τ) (s : Finset σ)
    {u : τ → X} (hu : ∀ i ∈ s.map e, u i ∈ K) : w381257 (s.map e) u = w381257 s (u ∘ e) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.map_empty, w199003, w199003]
  | @insert a s ha ih =>
    have w284325 : e a ∉ s.map e := by simpa using ha
    rw [Finset.map_insert, w665105 h w284325 (fun i hi => hu i (by rwa [Finset.map_insert])),
      ih (fun i hi => hu i (by rw [Finset.map_insert]; exact Finset.mem_insert_of_mem hi)),
      w665105 h ha (fun i hi => by
        obtain rfl | hi := Finset.mem_insert.mp hi
        · exact hu (e i) (by rw [Finset.map_insert]; exact Finset.mem_insert_self _ _)
        · exact hu (e i) (by rw [Finset.map_insert]; exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem e hi)))]
    rfl

theorem w279415 (h : w062227 K) {σ ι : Type} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]
    (u : σ × ι → X) (hu : ∀ k, u k ∈ K) :
    w381257 Finset.univ u = w381257 Finset.univ fun i => w381257 Finset.univ fun α => u (α, i) := by
  have key : ∀ t : Finset ι, w381257 (Finset.univ ×ˢ t) u = w381257 t fun i => w381257 Finset.univ fun α => u (α, i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => rw [Finset.product_empty, w199003, w199003]
    | @insert i t hi ih =>
      have hsplit : (Finset.univ : Finset σ) ×ˢ insert i t = (Finset.univ ×ˢ {i}) ∪ (Finset.univ ×ˢ t) := by
        rw [Finset.insert_eq, Finset.product_union]
      have hd : Disjoint ((Finset.univ : Finset σ) ×ˢ {i}) (Finset.univ ×ˢ t) := by
        rw [Finset.disjoint_product]
        right
        exact Finset.disjoint_singleton_left.mpr hi
      rw [hsplit, w036471 h hd (fun k _ => hu k), ih, Finset.product_singleton, w900014 h _ _ (fun k _ => hu k),
        w665105 h hi (fun j _ => w517659 h _ fun α _ => hu (α, j))]
      rfl
  rw [← key Finset.univ, Finset.univ_product_univ]

end w883580
