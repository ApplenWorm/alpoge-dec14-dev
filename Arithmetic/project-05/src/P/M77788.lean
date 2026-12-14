module
public import P.M79652
public import P.M62924

@[expose] public section

noncomputable section
namespace w439130.v875870.w066109
open NumberField Module TopologicalSpace w439130.V w439130.V.w618655 w439130.V.w052580 w439130.v875870 w667230

private theorem w317131 (hL : w110534) {F : Type} [Field F] [NumberField F] (w : w877358 F) {ι : Type}
    [Fintype ι] [DecidableEq ι] (M : ι → ℕ+) (i : ι) : w.bound (M i) ≤ w.bound (∏ j, M j) := by
  have hB := (hL F).2.1 w
  rw [← Finset.mul_prod_erase Finset.univ M (Finset.mem_univ i), (hB _ _).2.1]
  have h1 := (hB (M i) 1).1
  have h2 := (hB (∏ j ∈ Finset.univ.erase i, M j) 1).1
  nlinarith

theorem w716970 (hL : w110534) (hW : w128115) {k : Type} [Field k] [NumberField k] {V : w667230 k}
    {q s : ℕ} (𝒜 : V.v420879 q s) (D : V.v211053) (l : V.w793149) (f : Fin (q + 1) → V.K)
    (hl : D.w722998 l) (hf : ∀ i, D.w660656 (𝒜.U i) (f i)) (N : ℕ+) :
    ∃ N' : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.v294081 F) (w : w877358 F) (i : Fin (q + 1)),
      P.pt ∈ (𝒜.U i).1 → P.pt ∉ D.v843634 → (∀ j, w.norm (P.v080867 (𝒜.t i j)) ≤ w.bound N) →
        |l F P w + Real.log (w.norm (P.v080867 (f i)))| ≤ Real.log (w.bound N') := by
  classical
  choose M hM using fun i => hW k V D l (𝒜.U i) (f i) s (𝒜.t i) hl (hf i) (𝒜.w817967 i) N
  refine ⟨∏ i, M i, fun F _ _ _ P w i hU hD hb => ?_⟩
  refine (hM i F P w hU hD hb).trans (Real.log_le_log ?_ (w317131 hL w M i))
  exact lt_of_lt_of_le one_pos ((hL F).2.1 w (M i) 1).1

end w439130.v875870.w066109
