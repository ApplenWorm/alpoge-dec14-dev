module

public import P.M44888

@[expose] public section

noncomputable section
namespace w920300.v850939.w987104
open w357961 w903466 w357961.w080701 w883580

variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {K : Set X}

theorem w139326 (h : w062227 K) {β : Type} [Fintype β] [DecidableEq β] {σ : β → Type}
    [∀ b, Fintype (σ b)] [∀ b, DecidableEq (σ b)] (u : (Σ b, σ b) → X) (hu : ∀ k, u k ∈ K) :
    w381257 Finset.univ u = w381257 Finset.univ fun b => w381257 Finset.univ fun α => u ⟨b, α⟩ := by
  have key : ∀ t : Finset β, w381257 (t.sigma fun _ => Finset.univ) u =
      w381257 t fun b => w381257 Finset.univ fun α => u ⟨b, α⟩ := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      have he : (∅ : Finset β).sigma (fun b => (Finset.univ : Finset (σ b))) = ∅ := by ext x; simp
      rw [he, w199003, w199003]
    | @insert b t hb ih =>
      have hsplit : (insert b t).sigma (fun _ => (Finset.univ : Finset (σ _))) =
          (Finset.univ : Finset (σ b)).map (Function.Embedding.sigmaMk b) ∪
            t.sigma fun _ => Finset.univ := by
        ext ⟨a, α⟩
        simp only [Finset.mem_union, Finset.mem_sigma, Finset.mem_insert, Finset.mem_univ, and_true,
          Finset.mem_map, Function.Embedding.sigmaMk_apply, true_and]
        constructor
        · rintro (rfl | ha)
          · exact Or.inl ⟨α, rfl⟩
          · exact Or.inr ha
        · rintro (⟨x, hx⟩ | ha)
          · exact Or.inl (congrArg Sigma.fst hx).symm
          · exact Or.inr ha
      have hd : Disjoint ((Finset.univ : Finset (σ b)).map (Function.Embedding.sigmaMk b))
          (t.sigma fun _ => Finset.univ) := by
        rw [Finset.disjoint_left]
        rintro ⟨a, α⟩ h1 h2
        obtain ⟨x, -, hx⟩ := Finset.mem_map.mp h1
        have hab : b = a := congrArg Sigma.fst hx
        rw [Finset.mem_sigma] at h2
        exact hb (hab ▸ h2.1)
      rw [hsplit, w036471 h hd (fun k _ => hu k), ih,
        w900014 h _ _ (fun k _ => hu k),
        w665105 h hb (fun j _ => w517659 h _ fun α _ => hu ⟨j, α⟩)]
      rfl
  rw [← key Finset.univ, Finset.univ_sigma_univ]

end w920300.v850939.w987104
