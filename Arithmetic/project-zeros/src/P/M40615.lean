module
public import P.M37875
import P.M96269
import P.M80787
import P.M44585
import P.M64373
import P.M29584
import P.M17947
import P.M73053

@[expose] public section

noncomputable section

namespace w920300.w403676.v774328.w175802

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466

variable {K : Type} [Field K] {M : w322504.{0} K}

namespace w647649

theorem w278034 {ι : Type} [Fintype ι] (X Y : M.Sub ι) :
    w322504.w553964 (X ⊔ Y) + w322504.w553964 (X ⊓ Y) = w322504.w553964 X + w322504.w553964 Y := by
  have e := w919496.w391512 X Y
  rw [w322504.w230914, w322504.w230914, w322504.w230914, w322504.w230914] at e
  exact e

theorem w235049 {w669257 k q : ℕ} (x : Fin (2 * w669257) → M.W) (i : Fin (2 * w669257)) (hi : (i : ℕ) + k < q) :
    v089970 M.W (w165934 ((X : K[X]) ^ k) (2 * w669257) q) x ⟨(i : ℕ) + k, hi⟩ = x i := by
  rw [w830422]
  simp only [w165934, ← pow_add, coeff_X_pow]
  rw [Finset.sum_eq_single i]
  · rw [if_pos (by omega), one_smul]
  · intro b _ hb
    have : (i : ℕ) + k ≠ k + (b : ℕ) := fun e => hb (Fin.ext (by omega))
    rw [if_neg this, zero_smul]
  · simp

theorem w263060 {w669257 k q : ℕ} (x : Fin (2 * w669257) → M.W) (j : Fin q) (hj : k + 2 * w669257 ≤ (j : ℕ)) :
    v089970 M.W (w165934 ((X : K[X]) ^ k) (2 * w669257) q) x j = 0 := by
  rw [w830422]
  simp only [w165934, ← pow_add, coeff_X_pow]
  refine Finset.sum_eq_zero fun i _ => ?_
  have : (j : ℕ) ≠ k + (i : ℕ) := by have := i.isLt; omega
  rw [if_neg this, zero_smul]

theorem w216855 {w669257 k q : ℕ} (w649193 : k + 2 * w669257 ≤ q) :
    v747052.Sub.v663963 (w165934 ((X : K[X]) ^ k) (2 * w669257) q) (⊥ : M.Sub (Fin q)) = ⊥ := by
  ext x
  rw [v747052.Sub.v205885, v747052.Sub.v254729, v747052.Sub.v254729, Submodule.mem_bot, Submodule.mem_bot]
  constructor
  · intro h
    funext i
    have hi : (i : ℕ) + k < q := by have := i.isLt; omega
    rw [← w235049 x i hi, h]
    rfl
  · intro h
    rw [h]
    funext j
    rw [w830422]
    simp

theorem w969491 {w669257 k q : ℕ} :
    (⊤ : M.Sub (Fin (2 * w669257))).map (w165934 ((X : K[X]) ^ k) (2 * w669257) q) ⊓
      (w459726 (0 : M.F) q).step ((k + 2 * w669257 : ℕ) : ℝ) = ⊥ := by
  ext y
  rw [v747052.Sub.v105341, Submodule.mem_inf, v747052.Sub.v501117, v747052.Sub.v254729, Submodule.mem_bot, w894653,
    w883580.w360395]
  constructor
  · rintro ⟨⟨x, -, rfl⟩, hT⟩
    funext j
    by_cases hj : k + 2 * w669257 ≤ (j : ℕ)
    · exact w263060 x j hj
    · have hpos : ¬ (((k + 2 * w669257 : ℕ) : ℝ) - ((j : ℕ) : ℝ) ≤ 0) := by
        have : ((j : ℕ) : ℝ) < ((k + 2 * w669257 : ℕ) : ℝ) := by exact_mod_cast (show (j : ℕ) < k + 2 * w669257 by omega)
        linarith
      have h := hT j
      rw [w560912.w767154, if_neg hpos, v747052.Sub.v254729, Submodule.mem_bot] at h
      exact congrFun h ()
  · intro h
    subst h
    refine ⟨⟨0, Submodule.zero_mem _, ?_⟩, fun j => ?_⟩
    · funext j
      rw [w830422]
      simp
    · exact Submodule.zero_mem _

theorem w316622 {w669257 k q : ℕ} {Y : M.Sub (Fin q)}
    (hY : Y ≤ (⊤ : M.Sub (Fin (2 * w669257))).map (w165934 ((X : K[X]) ^ k) (2 * w669257) q)) :
    w322504.w553964 (Y ⊔ (w459726 (0 : M.F) q).step ((k + 2 * w669257 : ℕ) : ℝ)) =
      w322504.w553964 Y + w322504.w553964 ((w459726 (0 : M.F) q).step ((k + 2 * w669257 : ℕ) : ℝ)) := by
  have e := w278034 Y ((w459726 (0 : M.F) q).step ((k + 2 * w669257 : ℕ) : ℝ))
  have hb : Y ⊓ (w459726 (0 : M.F) q).step ((k + 2 * w669257 : ℕ) : ℝ) = ⊥ :=
    eq_bot_iff.2 ((inf_le_inf_right _ hY).trans (w969491 (w669257 := w669257) (k := k) (q := q)).le)
  rw [hb, w322504.w629957] at e
  linarith

end w647649

theorem w399676 {w669257 k q : ℕ} (w649193 : k + 2 * w669257 ≤ q) (A B : M.Sub (Fin (2 * w669257))) :
    w322504.w553964 (w223023 q w669257 k A) - w322504.w553964 (w223023 q w669257 k A ⊓ w223023 q w669257 k B) =
      w322504.w553964 A - w322504.w553964 (A ⊓ B) := by
  set φ := w165934 ((X : K[X]) ^ k) (2 * w669257) q
  set T := (w459726 (0 : M.F) q).step ((k + 2 * w669257 : ℕ) : ℝ)
  have hU : ∀ C : M.Sub (Fin (2 * w669257)), C.map φ ≤ (⊤ : M.Sub (Fin (2 * w669257))).map φ :=
    fun C => v747052.Sub.v146988 φ le_top
  have w441061 := w647649.w216855 (M := M) w649193
  have e1 := w647649.w278034 (w223023 q w669257 k A) (w223023 q w669257 k B)
  have hsup : w223023 q w669257 k A ⊔ w223023 q w669257 k B = (A ⊔ B).map φ ⊔ T := by
    simp only [w223023]
    rw [v747052.Sub.v732127]
    rw [sup_sup_sup_comm, sup_idem]
  rw [hsup] at e1
  have e2 := w647649.w316622 (hU (A ⊔ B))
  have w694113 : w322504.w553964 (w223023 q w669257 k B) = w322504.w553964 (B.map φ) + w322504.w553964 T := w647649.w316622 (hU B)
  have w033666 := w647649.w278034 A B
  rw [w042289.w669972 w441061] at e2 w694113
  linarith

end w920300.w403676.v774328.w175802
