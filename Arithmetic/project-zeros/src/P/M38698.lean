module
public import P.M41085

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace w357961.w080701
open v747052
variable {K : Type} [Field K] {M : w322504.{0} K}

private theorem w218374 {J : Type} (s : Finset J) (A : J → M.Sub Unit) {c : ℝ}
    (h : ∀ j, w322504.w553964 (A j) ≤ c) : w322504.w553964 (s.sup A) ≤ s.card * c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w322504.w629957]
  | insert j s hj ih =>
    rw [Finset.sup_insert, Finset.card_insert_of_notMem hj]
    push_cast
    linarith [w322504.w617414 (A j) (s.sup A), h j]

namespace w968921
variable (S : w968921 M) (N : ℕ)

def v440542 : M.Sub Unit := ⨆ i, ((S.tow067741.v494659 N).v945542 (S.u 1)).v945542 (S.π i)

theorem w259476 : S.v440542 N = ⨆ l ∈ Set.Ici (N : ℤ), ⨆ m, v825352 (S.U m * S.π l) := by
  rw [v440542, S.tow067741.w269472, S.w326896.w443793]

theorem w214579 : S.v440542 N = ⨆ l ∈ Set.Iio (-N : ℤ), ⨆ m, v825352 (S.V m * S.π l) := by
  rw [v440542, S.join, S.tow067741.w094789, S.w263446.w443793]

theorem w745442 [Infinite K] : S.v240138 (S.v440542 N) := by
  have hU := S.w326896.w336366 (Set.Ici (N : ℤ))
  have hV := (S.w263446.w336366 (Set.Iio (-N : ℤ))).2
  exact ⟨fun i => S.w259476 N ▸ hU.1 i, fun l => ⟨S.w259476 N ▸ hU.2 l, S.w214579 N ▸ hV l⟩⟩

theorem w110941 : S.tow067741.v494659 N ≤ S.v440542 N := by
  rw [w259476]
  refine iSup₂_le fun l hl => le_iSup₂_of_le l (Set.mem_Ici.2 hl) (le_iSup_of_le 0 ?_)
  rw [S.U_zero, one_mul]

theorem w356843 : S.tow067741.v269580 (-N) ≤ S.v440542 N := by
  rw [w214579]
  refine iSup₂_le fun l hl => le_iSup₂_of_le l (Set.mem_Iio.2 hl) (le_iSup_of_le 0 ?_)
  rw [S.w912828, one_mul]

theorem w417531 (i : ℤ) : w322504.w553964 (S.tow067741.v269580 (-i)) = w322504.w553964 (S.tow067741.v494659 i) := by
  rw [← w221558 (S.w263446.v791575 1), ← w221558 (S.w326896.v791575 1) (S.tow067741.v494659 i)]
  exact congrArg w322504.w553964 (S.join i).symm

theorem w223484 : w322504.w553964 (S.v440542 N) ≤ (2 * N + 2) * w322504.w553964 (S.tow067741.v494659 N) := by
  set P := (S.tow067741.v494659 N).v945542 (S.u 1)
  have hP : ∀ i, w322504.w553964 (P.v945542 (S.π i)) ≤ w322504.w553964 (S.tow067741.v494659 N) := fun i =>
    (w322504.w047163 _ _).trans (w322504.w047163 _ _)
  have le : S.v440542 N ≤ S.tow067741.v494659 N ⊔ S.tow067741.v269580 (-N) ⊔
      (Finset.Ico (-N : ℤ) N).sup fun i => P.v945542 (S.π i) := by
    refine iSup_le fun i => ?_
    by_cases h₁ : (N : ℤ) ≤ i
    · exact le_sup_of_le_left (le_sup_of_le_left ((w291878 _ _).trans (S.tow067741.w773080 h₁)))
    by_cases h₂ : i < -N
    · exact le_sup_of_le_left
        (le_sup_of_le_right ((w291878 _ _).trans (S.tow067741.w746417 h₂)))
    exact le_sup_of_le_right
      (Finset.le_sup (f := fun i => P.v945542 (S.π i)) (Finset.mem_Ico.2 ⟨by omega, by omega⟩))
  have card : ((Finset.Ico (-N : ℤ) N).card : ℝ) = 2 * N := by
    rw [Int.card_Ico, show ((N : ℤ) - -N).toNat = 2 * N by omega]
    push_cast
    ring
  calc w322504.w553964 (S.v440542 N) ≤ _ := w322504.w168669 le
    _ ≤ w322504.w553964 (S.tow067741.v494659 N) + w322504.w553964 (S.tow067741.v269580 (-N)) +
        (Finset.Ico (-N : ℤ) N).card * w322504.w553964 (S.tow067741.v494659 N) :=
      (w322504.w617414 _ _).trans (add_le_add (w322504.w617414 _ _) (w218374 _ _ hP))
    _ = _ := by rw [card, S.w417531]; ring

theorem w124604 {ε : ℝ} (hε : 0 < ε) : ∃ N, w322504.w553964 (S.v440542 N) ≤ ε := by
  obtain ⟨N, h₁, h₂⟩ := ((eventually_ge_atTop 1).and
    ((S.tow067741.w765423.const_mul 4).eventually (ge_mem_nhds (by rwa [mul_zero])))).exists
  refine ⟨N, (S.w223484 N).trans (le_trans ?_ h₂)⟩
  have : (1 : ℝ) ≤ N := by exact_mod_cast h₁
  nlinarith [mul_nonneg (sub_nonneg.2 this) (w322504.w847496 (S.tow067741.v494659 N))]
end w968921
end w357961.w080701
