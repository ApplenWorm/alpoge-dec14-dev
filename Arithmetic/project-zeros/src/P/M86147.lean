module
public import P.M05742
public import P.M41928
public import P.M44948
public import P.M90789
public import P.M39815

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w546466
open w357961 w357961.w080701 w357961.w560388 w903466 Matrix w920300.w296662

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)

variable {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : w672285 W (m + 1)} {Z : Fin (r + 1) → w131897 → ZMod (p ^ (m + 1))}

theorem w299629 (u : Fin (r + 1) → v608917 p) :
    ∑ k, u k • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p)) k = u := by
  funext l
  simp [Finset.sum_apply, Matrix.one_apply]

theorem w527144 (i : Fin (r + 1)) (u : Fin (r + 1) → v608917 p) (hu : u i = 1) :
    w012146 ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p)).updateRow i u) := by
  apply w920300.w296662.w565755.v249888.w413537.w008069
  have h := Matrix.det_updateRow_sum (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p)) i u
  rw [w299629] at h
  rw [h, hu, Matrix.det_one, one_smul]
  exact isUnit_one

theorem w159851 (hξ : w092834 S U lam m ξ) (w512847 : w369767 fun ω α => Z α ω) (i : Fin (r + 1))
    (v : Fin (r + 1) → v608917 p) (w573381 : v i = 1) (a : Fin (r + 1) × Fin (m + 1) → ℝ≥0)
    (ha : ∀ l j, a (l, j) = a (i, j)) :
    ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p)).updateRow i v) a = ξ Z 1 a ∧
      w012146 ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p)).updateRow i v) := by
  have key : ∀ s : Finset (Fin (r + 1)), i ∉ s →
      ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p)).updateRow i ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p)) i + ∑ γ ∈ s, v γ • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p)) γ)) a = ξ Z 1 a := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp [Matrix.updateRow_eq_self]
    | @insert γ s hγs ih =>
      intro hi
      have w183926 : γ ≠ i := fun h => hi (h ▸ Finset.mem_insert_self γ s)
      have his : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
      obtain ⟨M, hM⟩ : ∃ M, M = (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p)).updateRow i ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p)) i + ∑ γ ∈ s, v γ • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p)) γ) := ⟨_, rfl⟩
      have hframe : w012146 M := by
        rw [hM]
        refine w527144 i _ ?_
        simp [Finset.sum_apply, Matrix.one_apply, his]
      have w378092 : (fun j => a (γ, j)) = fun j => a (i, j) := funext (ha γ)
      have w800729 := hξ.2.w381272 Z M a i γ 0 (v γ) w183926.symm w512847 hframe (fun m => by simp only [w378092, add_zero, le_refl])
      have w841431 : (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p)).updateRow i ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p)) i + ∑ x ∈ insert γ s, v x • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p)) x) =
          M.updateRow i (M i + ((p : v608917 p) ^ 0 * v γ) • M γ) := by
        rw [hM, Matrix.updateRow_idem, Matrix.updateRow_self, Matrix.updateRow_ne w183926,
          Finset.sum_insert hγs, pow_zero, one_mul]
        congr 1
        abel
      have h2 : ξ Z M a = ξ Z 1 a := by
        rw [hM]
        exact ih his
      rw [w841431]
      exact w800729.trans h2
  have hv' : (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p)) i + ∑ γ ∈ Finset.univ.erase i, v γ • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p)) γ = v := by
    conv_rhs => rw [← w299629 v]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), w573381, one_smul]
  refine ⟨?_, w527144 i v w573381⟩
  rw [← hv']
  exact key _ (by simp)

end w920300.w047857.w546466
