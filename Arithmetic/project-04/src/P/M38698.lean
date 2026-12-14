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

theorem w259476 : S.v440542 N = ⨆ l ∈ Set.Ici (N : ℤ), ⨆ m, v825352 (S.U m * S.π l) := S.w326896.w443793 _

theorem w214579 : S.v440542 N = ⨆ l ∈ Set.Iio (-N : ℤ), ⨆ m, v825352 (S.V m * S.π l) := by
  rw [v440542, S.join]
  exact S.w263446.w443793 _

theorem w745442 [Infinite K] : S.v240138 (S.v440542 N) := by
  refine ⟨fun i => ?_, fun l => ⟨?_, ?_⟩⟩
  · rw [w259476]
    exact (S.w326896.w336366 _).1 i
  · rw [w259476]
    exact (S.w326896.w336366 _).2 l
  · rw [w214579]
    exact (S.w263446.w336366 _).2 l

theorem w110941 : S.tow067741.v494659 N ≤ S.v440542 N := by
  rw [w259476]
  exact iSup₂_mono fun l _ => le_iSup_of_le 0 (by rw [S.U_zero, one_mul])

theorem w356843 : S.tow067741.v269580 (-N) ≤ S.v440542 N := by
  rw [w214579]
  exact iSup₂_mono fun l _ => le_iSup_of_le 0 (by rw [S.w912828, one_mul])

theorem w417531 (i : ℤ) : w322504.w553964 (S.tow067741.v269580 (-i)) = w322504.w553964 (S.tow067741.v494659 i) := by
  rw [← w221558 (S.w263446.v791575 1), ← w221558 (S.w326896.v791575 1) (S.tow067741.v494659 i)]
  exact congrArg w322504.w553964 (S.join i).symm

theorem w223484 : w322504.w553964 (S.v440542 N) ≤ (2 * N + 2) * w322504.w553964 (S.tow067741.v494659 N) := by
  let P : ℤ → M.Sub Unit := fun i => ((S.tow067741.v494659 N).v945542 (S.u 1)).v945542 (S.π i)
  have le : S.v440542 N ≤ S.tow067741.v494659 N ⊔ S.tow067741.v269580 (-N) ⊔ (Finset.Ico (-N : ℤ) N).sup P := by
    refine iSup_le fun i => ?_
    have im : P i ≤ v825352 (S.π i) := Sub.w316784 _ le_top
    rcases le_or_gt (N : ℤ) i with h | h
    · exact le_sup_of_le_left (le_sup_of_le_left (im.trans (S.tow067741.w537744 (s := Set.Ici _) h)))
    rcases lt_or_ge i (-N : ℤ) with h' | h'
    · exact le_sup_of_le_left (le_sup_of_le_right (im.trans (S.tow067741.w537744 (s := Set.Iio _) h')))
    · exact le_sup_of_le_right (Finset.le_sup (f := P) (Finset.mem_Ico.2 ⟨h', h⟩))
  have h₁ := w218374 (Finset.Ico (-N : ℤ) N) P fun i =>
    (w322504.w047163 _ _).trans (w322504.w047163 _ _)
  rw [Int.card_Ico, show (N - -N : ℤ).toNat = 2 * N by omega] at h₁
  push_cast at h₁
  linarith [w322504.w168669 le, w322504.w617414 (S.tow067741.v494659 N ⊔ S.tow067741.v269580 (-N)) ((Finset.Ico (-N : ℤ) N).sup P),
    w322504.w617414 (S.tow067741.v494659 N) (S.tow067741.v269580 (-N)), S.w417531 N]

theorem w124604 {ε : ℝ} (hε : 0 < ε) : ∃ N, w322504.w553964 (S.v440542 N) ≤ ε := by
  obtain ⟨N, h₁, h₂⟩ := ((eventually_ge_atTop 1).and
    (S.tow067741.w765423.eventually (eventually_le_nhds (show (0 : ℝ) < ε / 4 by positivity)))).exists
  have h₃ : (1 : ℝ) ≤ N := by exact_mod_cast h₁
  have h₄ := w322504.w847496 (S.tow067741.v494659 N)
  exact ⟨N, by nlinarith [S.w223484 N]⟩
end w968921
end w357961.w080701
