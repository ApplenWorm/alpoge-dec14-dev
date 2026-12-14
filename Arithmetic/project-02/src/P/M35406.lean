module
public import P.M62110
import P.M62924

@[expose] public section

noncomputable section

namespace w439130.v875870
open NumberField

namespace w123210
variable {k : Type} [Field k] [NumberField k] {V : w667230 k} {q s : ℕ}

private def w988167 (𝒜 : V.v420879 q s) {F : Type} [Field F] [NumberField F] [Algebra k F]
    (P : V.v294081 F) (w : w877358 F) (i : Fin (q + 1)) : ℝ :=
  (insert 1 (Finset.univ.image fun j => w.norm (P.v080867 (𝒜.t i j)))).max'
    (Finset.insert_nonempty _ _)

private theorem w345236 (𝒜 : V.v420879 q s) {F : Type} [Field F] [NumberField F]
    [Algebra k F] (P : V.v294081 F) (w : w877358 F) (i : Fin (q + 1)) (j : Fin s) :
    w.norm (P.v080867 (𝒜.t i j)) ≤ w988167 𝒜 P w i := by
  unfold w988167
  apply Finset.le_max'
  exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩)

private theorem w448514 (𝒜 : V.v420879 q s) {F : Type} [Field F] [NumberField F] [Algebra k F]
    (P : V.v294081 F) (w : w877358 F) (i : Fin (q + 1)) {B : ℝ} (hB : 1 ≤ B)
    (h : ∀ j, w.norm (P.v080867 (𝒜.t i j)) ≤ B) : w988167 𝒜 P w i ≤ B := by
  unfold w988167
  refine Finset.max'_le _ _ _ fun y hy => ?_
  rcases Finset.mem_insert.1 hy with rfl | hy
  · exact hB
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    exact h j

private theorem w369102 (𝒜 : V.v420879 q s) {F : Type} [Field F] [NumberField F] [Algebra k F]
    (P : V.v294081 F) (w : w877358 F) : ∃ i, 𝒜.w912014 P w i := by
  classical
  obtain ⟨i₀, hi₀⟩ := 𝒜.covers P.pt
  obtain ⟨i, hi, w159613⟩ := (Finset.univ.filter fun i => P.pt ∈ (𝒜.U i).1).exists_min_image
    (w988167 𝒜 P w) ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀⟩⟩
  refine ⟨i, (Finset.mem_filter.1 hi).2, fun i' hi' B hB h j => ?_⟩
  exact (w345236 𝒜 P w i j).trans
    ((w159613 i' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi'⟩)).trans (w448514 𝒜 P w i' hB h))

end w123210

open w123210 in
theorem w105703 : w123210 := by
  intro w759689 w577424 k _ _ V D
  obtain ⟨q, s, 𝒜, -, hf⟩ := w759689 k V Unit fun _ => D
  choose f hf using hf ()
  refine ⟨fun F _ _ _ P w => -Real.log (w.norm (P.v080867 (f (w369102 𝒜 P w).choose))),
    ?_⟩
  exact w577424 k V q s 𝒜 D f _ hf fun F _ _ _ P w =>
    ⟨_, (w369102 𝒜 P w).choose_spec, rfl⟩

end w439130.v875870
