module
public import P.M79652
public import P.M62924

@[expose] public section

noncomputable section
namespace w439130.v875870.w066109
open NumberField Module TopologicalSpace w439130.V w439130.V.w618655 w439130.V.w052580 w439130.v875870 w667230

theorem w369102 {k : Type} [Field k] [NumberField k] {V : w667230 k} {q s : ℕ} (𝒜 : V.v420879 q s)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.v294081 F) (hP : ∃ i, P.pt ∈ (𝒜.U i).1) (w : w877358 F) :
    ∃ i, 𝒜.w912014 P w i := by
  classical
  obtain ⟨i, hi, w159613⟩ := Finset.exists_min_image (Finset.univ.filter fun i => P.pt ∈ (𝒜.U i).1)
    (fun i => Finset.univ.fold max 1 fun j => w.norm (P.v080867 (𝒜.t i j)))
    (by obtain ⟨i, h⟩ := hP; exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩)
  refine ⟨i, (Finset.mem_filter.1 hi).2, fun i' hi' B hB hb j => ?_⟩
  have h1 : w.norm (P.v080867 (𝒜.t i j)) ≤ Finset.univ.fold max 1 fun j => w.norm (P.v080867 (𝒜.t i j)) :=
    (Finset.le_fold_max _).2 (Or.inr ⟨j, Finset.mem_univ _, le_rfl⟩)
  have h2 := w159613 i' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi'⟩)
  have h3 : (Finset.univ.fold max 1 fun j => w.norm (P.v080867 (𝒜.t i' j))) ≤ B :=
    (Finset.fold_max_le _).2 ⟨hB, fun j _ => hb j⟩
  linarith

end w439130.v875870.w066109
