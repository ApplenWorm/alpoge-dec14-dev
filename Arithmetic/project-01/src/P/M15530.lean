module

public import P.M97218
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.Block

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace w606751.w153885

open Matrix Unitary

theorem w075496 {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsHermitian) (t : ℝ) (ht : ∀ i, t ≤ hA.eigenvalues i) (x : n → ℝ) :
    t * (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x := by
  have w790116 : (A - t • (1 : Matrix n n ℝ)).PosSemidef := by
    have e : A - t • (1 : Matrix n n ℝ) = Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
        (diagonal (fun i => hA.eigenvalues i - t)) := by
      have hd : diagonal (fun i => hA.eigenvalues i - t)
          = diagonal (RCLike.ofReal ∘ hA.eigenvalues) - t • (1 : Matrix n n ℝ) := by
        ext i j
        by_cases h : i = j
        · subst h; simp
        · simp [diagonal_apply_ne _ h, one_apply_ne h]
      rw [hd, map_sub, map_smul, map_one, ← hA.spectral_theorem]
    rw [e]
    simp only [Unitary.conjStarAlgAut_apply, isUnit_coe.posSemidef_star_right_conjugate_iff]
    refine posSemidef_diagonal_iff.mpr ?_
    intro i
    show (0 : ℝ) ≤ hA.eigenvalues i - t
    linarith [ht i]
  have h0 := w790116.dotProduct_mulVec_nonneg x
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at h0
  linarith

theorem w504706 {n : Type*} [Fintype n] (f : n → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, t ≤ f i := by
  have hs : 0 ≤ ∑ i, (f i)⁻¹ := Finset.sum_nonneg fun i _ => (inv_pos.2 (hf i)).le
  refine ⟨(1 + ∑ i, (f i)⁻¹)⁻¹, inv_pos.2 (by linarith), fun i => ?_⟩
  have hi : (f i)⁻¹ ≤ ∑ j, (f j)⁻¹ :=
    Finset.single_le_sum (f := fun j => (f j)⁻¹) (fun j _ => (inv_pos.2 (hf j)).le) (Finset.mem_univ i)
  rw [inv_le_comm₀ (by linarith) (hf i)]
  linarith

theorem w222929 {n : Type*} [Fintype n] [DecidableEq n] {Y : Matrix n n ℝ} (hY : Y.PosDef) :
    ∃ l : ℝ, 0 < l ∧ ∀ x : n → ℝ, l * (x ⬝ᵥ x) ≤ x ⬝ᵥ Y *ᵥ x := by
  obtain ⟨t, ht, hle⟩ := w504706 _ hY.eigenvalues_pos
  exact ⟨t, ht, w075496 hY.1 t hle⟩

def v345744 {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) (i : Fin g) : Fin g → ℝ := fun k => (U k i : ℝ)

theorem v914555 {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) (Y : Matrix (Fin g) (Fin g) ℝ) (i j : Fin g) :
    congr U Y i j = v345744 U i ⬝ᵥ Y *ᵥ v345744 U j := by
  simp only [congr, mul_apply, transpose_apply, map_apply, v345744, dotProduct, mulVec, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem w703975 {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.IsHermitian) (u v : Fin g → ℝ) :
    u ⬝ᵥ Y *ᵥ v = v ⬝ᵥ Y *ᵥ u := by
  have hT : Yᵀ = Y := by
    have := hY.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  rw [dotProduct_mulVec, ← mulVec_transpose, hT, dotProduct_comm]

def w654764 {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) (Y : Matrix (Fin g) (Fin g) ℝ) : ℝ :=
  ∏ i, congr U Y i i

theorem w681040 {g : ℕ} {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) (i : Fin g) :
    v345744 U i ≠ 0 := by
  intro h
  have h0 : U.det = 0 := det_eq_zero_of_column_eq_zero i fun k => by
    have := congrFun h k
    simpa [v345744] using this
  rw [h0] at hU
  exact not_isUnit_zero hU

theorem v926202 {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) {U : Matrix (Fin g) (Fin g) ℤ}
    (hU : IsUnit U.det) (i : Fin g) : 0 < congr U Y i i := by
  rw [v914555]
  simpa using hY.dotProduct_mulVec_pos (w681040 hU i)

theorem w267687 (n : ℤ) : |(n : ℝ)| ≤ (n : ℝ) ^ 2 := by
  rcases eq_or_ne n 0 with h | h
  · simp [h]
  · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      have := Int.one_le_abs h
      rw [← Int.cast_abs]
      exact_mod_cast this
    rw [← sq_abs]
    nlinarith

theorem w883938 {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) (i k : Fin g) :
    (v345744 U i k) ^ 2 ≤ v345744 U i ⬝ᵥ v345744 U i := by
  rw [dotProduct, sq]
  exact Finset.single_le_sum (f := fun j => v345744 U i j * v345744 U i j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ k)

theorem w012895 {g : ℕ} {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) (i : Fin g) :
    1 ≤ v345744 U i ⬝ᵥ v345744 U i := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp (w681040 hU i)
  have hk' : U k i ≠ 0 := by
    intro h; apply hk; simp [v345744, h]
  have h1 : (1 : ℝ) ≤ |(U k i : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk'
  have h2 := w883938 U i k
  have h3 := w267687 (U k i)
  simp only [v345744] at h2
  linarith

end w606751.w153885
