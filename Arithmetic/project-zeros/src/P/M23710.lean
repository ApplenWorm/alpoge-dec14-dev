module

public import P.M06834
public import P.M08206
public import P.M36539
public import P.M19472

@[expose] public section

noncomputable section

namespace w920300.w403676.w650365

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial

variable {A : v746865} {k : ℕ}

theorem w779624 (z : A.M.F) (R : ℕ) (U : Matrix (Fin (2 * R)) (Fin (2 * R)) ℚ)
    (hU : ∀ i j, i < j → U i j = 0) (x : Fin (2 * R) → A.M.W) (hx : x ∈ (w022620 z R).1) :
    v089970 A.M.W U x ∈ (w022620 z R).1 := by
  unfold w022620 at hx ⊢
  rw [w904492.w380618] at hx ⊢
  intro i
  have e : (fun _ : Unit => v089970 A.M.W U x i) = ∑ j, U i j • (fun _ : Unit => x j) := by
    funext _
    simp [w830422, Finset.sum_apply]
  rw [e]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hij : i < j
  · rw [hU i j hij, zero_smul]
    exact Submodule.zero_mem _
  · have hle : ((R : ℝ) - (i : ℕ)) ≤ (R : ℝ) - (j : ℕ) := by
      have : (j : ℕ) ≤ (i : ℕ) := not_lt.mp hij
      have : ((j : ℕ) : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    exact Submodule.smul_mem _ _ (v747052.Sub.w432579.mp (z.anti hle) _ (hx j))

theorem w362781 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (hM : ∀ i j, i < j → M i j = 0)
    (hd : ∀ i, M i i ≠ 0) : ∃ U : Matrix (Fin n) (Fin n) ℚ, (∀ i j, i < j → U i j = 0) ∧ U * M = 1 := by
  have hB : M.BlockTriangular OrderDual.toDual := fun i j h => hM i j (OrderDual.toDual_lt_toDual.mp h)
  have w557112 : IsUnit M.det := by
    rw [Matrix.det_of_lowerTriangular M hB]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hd i)
  letI := M.invertibleOfIsUnitDet w557112
  refine ⟨M⁻¹, fun i j hij => ?_, Matrix.nonsing_inv_mul M w557112⟩
  exact Matrix.blockTriangular_inv_of_blockTriangular hB (OrderDual.toDual_lt_toDual.mpr hij)

theorem w044780 (F : w831772 A k) :
    (F.S.map (w837720 ℚ F.v139598) : A.M.Sub (Fin (k * (2 * F.w669257)))) = F.E.w915440 (k * (2 * F.w669257)) := by
  have w073068 : ∀ {m n o : Type} [Fintype n] (P : Matrix m n ℤ) (Q : Matrix n o ℤ),
      w837720 ℚ (P * Q) = w837720 ℚ P * w837720 ℚ Q := fun P Q => by
    ext i j
    simp [w837720, Matrix.mul_apply]
  have w361061 : ∀ v : Fin k,
      w837720 ℚ (w996693 ℤ fun j : Fin (2 * F.w669257) => (j, v)) = w996693 ℚ fun j : Fin (2 * F.w669257) => (j, v) := by
    intro v
    ext i j
    simp only [w837720, Matrix.map_apply, w996693]
    split_ifs <;> simp
  have hs : ∀ c : ℤ, w837720 ℚ (w920300.w403676.w320320 c) = !![1, -(c : ℚ); 0, 1] := by
    intro c
    ext i j
    fin_cases i <;> fin_cases j <;> simp [w920300.w403676.w320320, w837720]
  have hG : F.E.w915440 (k * (2 * F.w669257)) = ⨅ v, (w022620 (F.E.z v) F.w669257).v663963
      (w837720 ℚ (w920300.w403676.w364719.w785500 (F.node v) (2 * F.w669257) (k * (2 * F.w669257)))) := by
    rw [w904492.v999155.w086221]
    refine iInf_congr fun v => ?_
    rw [F.w282092 v, F.E.cast v, F.w448376 v, hs, w920300.w403676.w364719.w036033]
  obtain ⟨L, hL⟩ := w920300.w403676.w186672.w826156 F
  have hR : w837720 ℚ F.v139598 * L = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv
      ((finCongr (Nat.mul_comm k (2 * F.w669257))).trans finProdFinEquiv.symm).symm).mp hL
  choose T w294159 w416322 w246785 using fun v => w920300.w403676.w072990.w401510 F v
  have w513829 : ∀ v, w837720 ℚ (w920300.w403676.w364719.w785500 (F.node v) (2 * F.w669257) (k * (2 * F.w669257))) *
      w837720 ℚ F.v139598 = w837720 ℚ (T v) * w996693 ℚ (fun j : Fin (2 * F.w669257) => (j, v)) := by
    intro v
    rw [← w073068, w246785 v, w073068, w361061]
  have w784928 : ∀ v (i j : Fin (2 * F.w669257)), i < j → w837720 ℚ (T v) i j = 0 := by
    intro v i j hij
    simp [w837720, w294159 v i j hij]
  rw [hG]
  apply le_antisymm
  · refine le_iInf fun v => ?_
    rw [v747052.Sub.w432579]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := v747052.Sub.v501117.mp hy
    rw [v747052.Sub.v205885, ← w963817, w513829 v, w963817, w491894]
    rw [w831772.S, v747052.Sub.v089462] at hx
    exact w779624 _ _ _ (w784928 v) _ (hx v)
  · rw [v747052.Sub.w432579]
    intro y hy
    refine v747052.Sub.v501117.mpr ⟨v089970 A.M.W L y, ?_, by rw [← w963817, hR, v834731]⟩
    rw [w831772.S, v747052.Sub.v089462]
    intro v
    have hyv := v747052.Sub.v205885.mp (v747052.Sub.w432579.mp (iInf_le _ v) y hy)
    have hy' : y = v089970 A.M.W (w837720 ℚ F.v139598) (v089970 A.M.W L y) := by rw [← w963817, hR, v834731]
    rw [hy', ← w963817, w513829 v, w963817, w491894] at hyv
    obtain ⟨U, w723382, w969483⟩ := w362781 (w837720 ℚ (T v)) (w784928 v) fun i => by
      simp only [w837720, Matrix.map_apply, w416322 v i]
      exact_mod_cast pow_ne_zero _ (w920300.w403676.w186672.w154907 F v)
    have h := w779624 _ _ U w723382 _ hyv
    rwa [← w963817, w969483, v834731] at h

end w920300.w403676.w650365
