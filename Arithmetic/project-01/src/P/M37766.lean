module

public import P.M67329

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace w606751.w153885

open Matrix

theorem w893871 {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (C : ℝ)
    (hsym : ∀ i j, Y j i = Y i j) (hnn : ∀ m : Fin g → ℝ, 0 ≤ m ⬝ᵥ Y *ᵥ m) (hdiag : ∀ i, 0 < Y i i)
    (w557112 : 0 < Y.det) (hP : ∏ i, Y i i ≤ C * Y.det) (m : Fin g → ℝ) :
    1 / (C * ((g : ℝ) + 1) ^ g) * ∑ i, Y i i * m i ^ 2 ≤ m ⬝ᵥ Y *ᵥ m := by
  set s : Fin g → ℝ := fun i => Real.sqrt (Y i i) with hs
  have w533691 : ∀ i, 0 < s i := fun i => Real.sqrt_pos.2 (hdiag i)
  have hss : ∀ i, s i * s i = Y i i := fun i => Real.mul_self_sqrt (hdiag i).le
  set Z : Matrix (Fin g) (Fin g) ℝ := of fun i j => Y i j / (s i * s j) with w512847
  have w921384 : ∀ x : Fin g → ℝ, x ⬝ᵥ Z *ᵥ x = (fun i => x i / s i) ⬝ᵥ Y *ᵥ (fun i => x i / s i) := by
    intro x
    simp only [dotProduct, mulVec, w512847, of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hi := (w533691 i).ne'
    have hj := (w533691 j).ne'
    field_simp
  have w088749 : Z.IsHermitian := by
    refine IsHermitian.ext fun i j => ?_
    simp only [w512847, of_apply, star_trivial]
    rw [hsym, mul_comm (s j)]
  have w749334 : Z.PosSemidef :=
    PosSemidef.of_dotProduct_mulVec_nonneg w088749 fun x => by rw [star_trivial, w921384]; exact hnn _
  have w456894 : ∀ i, Z i i = 1 := fun i => by
    simp only [w512847, of_apply, hss]; exact div_self (hdiag i).ne'
  have w025614 : Z = diagonal (fun i => (s i)⁻¹) * Y * diagonal (fun i => (s i)⁻¹) := by
    ext i j
    simp only [w512847, of_apply, mul_diagonal, diagonal_mul]
    have hi := (w533691 i).ne'
    have hj := (w533691 j).ne'
    field_simp
  have w916038 : (∏ i, (s i)⁻¹) * (∏ i, (s i)⁻¹) * ∏ i, Y i i = 1 := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [← hss i]
    have hi := (w533691 i).ne'
    field_simp
  have w874786 : Z.det * ∏ i, Y i i = Y.det := by
    rw [w025614, det_mul, det_mul, det_diagonal]
    calc (∏ i, (s i)⁻¹) * Y.det * (∏ i, (s i)⁻¹) * ∏ i, Y i i
        = ((∏ i, (s i)⁻¹) * (∏ i, (s i)⁻¹) * ∏ i, Y i i) * Y.det := by ring
      _ = Y.det := by rw [w916038, one_mul]
  have w571477 : 0 ≤ Z.det := w749334.det_nonneg
  have w858106 : 1 ≤ C * Z.det := by
    have h1 : Y.det ≤ Z.det * (C * Y.det) := by
      calc Y.det = Z.det * ∏ i, Y i i := w874786.symm
        _ ≤ Z.det * (C * Y.det) := mul_le_mul_of_nonneg_left hP w571477
    have h2 : Y.det * 1 ≤ Y.det * (C * Z.det) := by nlinarith
    exact le_of_mul_le_mul_left h2 w557112
  set μ := w088749.eigenvalues with hμ
  have hμ0 : ∀ i, 0 ≤ μ i := fun i => w749334.eigenvalues_nonneg i
  have w732093 : Z.det = ∏ i, μ i := by
    have := w088749.det_eq_prod_eigenvalues
    simpa using this
  have w962145 : ∑ i, μ i = g := by
    have w592256 : Z.trace = ∑ i, μ i := by simpa using w088749.trace_eq_sum_eigenvalues
    rw [← w592256, trace]
    simp [w456894]
  have w014110 : ∀ j, μ j ≤ (g : ℝ) + 1 := by
    intro j
    have := Finset.single_le_sum (f := μ) (fun k _ => hμ0 k) (Finset.mem_univ j)
    linarith
  have w163632 : 0 < C := by
    have hp : 0 < ∏ i, Y i i := Finset.prod_pos fun i _ => hdiag i
    by_contra hc
    push_neg at hc
    nlinarith
  have w082376 : ∀ i, 1 / (C * ((g : ℝ) + 1) ^ g) ≤ μ i := by
    intro i
    have w220781 : ∏ j ∈ Finset.univ.erase i, μ j ≤ ((g : ℝ) + 1) ^ g := by
      calc ∏ j ∈ Finset.univ.erase i, μ j ≤ ∏ _j ∈ Finset.univ.erase i, ((g : ℝ) + 1) :=
            Finset.prod_le_prod₀ (fun j _ => hμ0 j) (fun j _ => w014110 j)
        _ = ((g : ℝ) + 1) ^ (Finset.univ.erase i).card := Finset.prod_const _
        _ ≤ ((g : ℝ) + 1) ^ g := by
            apply pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
            calc (Finset.univ.erase i).card ≤ Finset.univ.card := Finset.card_erase_le
              _ = g := by simp
    have hsplit : ∏ j, μ j = μ i * ∏ j ∈ Finset.univ.erase i, μ j :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    have w453817 : 0 < ((g : ℝ) + 1) ^ g := by positivity
    rw [div_le_iff₀ (mul_pos w163632 w453817)]
    have h1 : 1 ≤ C * (μ i * ∏ j ∈ Finset.univ.erase i, μ j) := by rw [← hsplit, ← w732093]; exact w858106
    have h2 : C * (μ i * ∏ j ∈ Finset.univ.erase i, μ j) ≤ C * (μ i * ((g : ℝ) + 1) ^ g) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w220781 (hμ0 i)) w163632.le
    linarith
  have key := w075496 w088749 _ w082376 (fun i => s i * m i)
  rw [w921384] at key
  have e1 : (fun i => s i * m i / s i) = m := by
    funext i; have := (w533691 i).ne'; field_simp
  have e2 : (fun i => s i * m i) ⬝ᵥ (fun i => s i * m i) = ∑ i, Y i i * m i ^ 2 := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hss i]; ring
  rw [e1, e2] at key
  exact key

theorem w597518 (h : w725713) : w453766 := by
  intro g
  set C : ℝ := (((g : ℝ) + 1) * 2 ^ g) ^ g with hC
  refine ⟨1 / (C * ((g : ℝ) + 1) ^ g), by positivity, fun Y hY => ?_⟩
  obtain ⟨w647341, w416294, w534593⟩ := v413367 hY
  set σ := Tuple.sort (fun i => congr w647341 Y i i) with hσ
  set U := w647341.submatrix id σ with w119769
  have hU : IsUnit U.det := w657863 w416294 σ
  have w159613 : ∀ V : Matrix (Fin g) (Fin g) ℤ, IsUnit V.det → w654764 U Y ≤ w654764 V Y := by
    intro V hV; rw [w119769, w647509]; exact w534593 V hV
  refine ⟨U, hU, ?_, ?_, ?_⟩
  · intro i j hij
    rw [w119769, w171348, w171348]
    exact Tuple.monotone_sort (fun i => congr w647341 Y i i) hij
  · intro i j hij
    exact w707591 hY hU w159613 i j (ne_of_lt hij)
  · intro m
    obtain ⟨V, hV, w525143⟩ := w645970 h hY
    have hP : ∏ i, congr U Y i i ≤ C * (congr U Y).det := by
      rw [w440007 hU]
      exact (w159613 V hV).trans w525143
    have hsym : ∀ i j, congr U Y j i = congr U Y i j := by
      intro i j; rw [v914555, v914555, w703975 hY.1]
    have hnn : ∀ x : Fin g → ℝ, 0 ≤ x ⬝ᵥ congr U Y *ᵥ x := by
      intro x
      have hcast : congr U Y = (U.map ((↑) : ℤ → ℝ))ᴴ * Y * U.map ((↑) : ℤ → ℝ) := by
        rw [congr, conjTranspose_eq_transpose_of_trivial]
      have := (hY.posSemidef.conjTranspose_mul_mul_same (U.map ((↑) : ℤ → ℝ))).dotProduct_mulVec_nonneg x
      rw [← hcast, star_trivial] at this
      exact this
    have w557112 : 0 < (congr U Y).det := by rw [w440007 hU]; exact hY.det_pos
    exact w893871 C hsym hnn (v926202 hY hU) w557112 hP m

end w606751.w153885
