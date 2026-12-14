import Mathlib
import P.M59757
set_option autoImplicit false

noncomputable section
namespace w810138.w468798
open Matrix

variable {g : ℕ}

private lemma w050243 (q : ℚ) (D : ℕ) (hD0 : 0 < D) (hD : q.den ∣ D) :
    ∃ z : ℤ, (q : ℂ) = z / D := by
  obtain ⟨m, rfl⟩ := hD
  have hm : (m : ℂ) ≠ 0 := by
    have : m ≠ 0 := by
      rintro rfl
      simp at hD0
    exact_mod_cast this
  refine ⟨q.num * m, ?_⟩
  rw [Rat.cast_def]
  push_cast
  rw [mul_div_mul_right _ _ hm]

private lemma w009987 (L : ℕ) (hL : 0 < L) (γ : w467740 g) (hγ : w217070 (4 * L ^ 2) γ.1 1)
    (y : w768082 g → ℤ) : ∃ k : w768082 g → ℤ,
      w154094 ℂ γ *ᵥ (fun i => (y i : ℂ) / L) = fun i => (y i : ℂ) / L + 2 * L * k i := by
  choose E hE using hγ
  refine ⟨fun i => 2 * ∑ j, E i j * y j, ?_⟩
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  funext i
  have w457136 : ∀ j, ((γ.1 i j : ℤ) : ℂ) = (1 : v460876 g ℂ) i j + 4 * (L : ℂ) ^ 2 * E i j := by
    intro j
    have h := hE i j
    rw [Matrix.sub_apply, sub_eq_iff_eq_add] at h
    rw [h, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> push_cast <;> ring
  simp only [w154094, Matrix.mulVec, dotProduct, Matrix.map_apply, w457136, add_mul, Finset.sum_add_distrib,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp
  ring

private lemma w852315 (w453613 : w585534) (τ : w300491 g) (L : ℕ) (hL : 0 < L) (γ : w467740 g)
    (hγ : w217070 (4 * L ^ 2) γ.1 1) (y : w768082 g → ℂ) (hy : ∀ i, ∃ z : ℤ, y i = z / L) :
    w864701 τ (w154094 ℂ γ *ᵥ y) = w864701 τ y ∧ w901389 τ (w154094 ℂ γ *ᵥ y) = w901389 τ y := by
  choose z hz using hy
  have hy' : y = fun i => (z i : ℂ) / L := funext hz
  obtain ⟨k, hk⟩ := w009987 L hL γ hγ z
  rw [hy', hk]
  exact w453613 g L τ z k hL

private def w299072 (γ : w467740 g) : w467740 g :=
  ⟨-γ.1, by
    rw [SymplecticGroup.mem_iff]
    simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    exact SymplecticGroup.mem_iff.mp γ.2⟩

private lemma w578847 (Y : w300491 g) : (-Y)⁻¹ = -Y⁻¹ := by
  by_cases h : IsUnit Y.det
  · apply Matrix.inv_eq_left_inv
    rw [neg_mul_neg, Matrix.nonsing_inv_mul Y h]
  · have h' : ¬IsUnit (-Y).det := by
      rw [Matrix.det_neg]
      intro hu
      exact h (isUnit_of_mul_isUnit_right hu)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h', Matrix.nonsing_inv_apply_not_isUnit _ h, neg_zero]

private lemma w908560 (γ : w467740 g) (τ : w300491 g) : den (w299072 γ).1 τ = -den γ.1 τ := by
  simp only [den, w299072]
  ext i j
  simp [Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.mul_apply, Finset.sum_neg_distrib]
  ring

private lemma w175416 (γ : w467740 g) (v : w541248 g) : w177209 (w299072 γ) v = w177209 γ v := by
  have hnum : ((w299072 γ).1.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * sym v +
      ((w299072 γ).1.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ =
      -((γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * sym v + (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) := by
    simp only [w299072]
    ext i j
    simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.mul_apply, Finset.sum_neg_distrib]
    ring
  simp only [w177209, v089970]
  rw [hnum, w908560, w578847, neg_mul_neg]

theorem w139790 : w285745 := by
  intro w493922 w513187 w453613 w900813 w246449 g y₀ v1 hv1 w125360
  obtain ⟨w660904, w336925⟩ := w246449 g v1 hv1 ⟨y₀, w125360⟩
  set L₀ : ℕ := (∏ i, (y₀ i).den) * ∏ a, ∏ i, (w660904 a i).den with w706792
  have w712505 : 0 < L₀ := Nat.mul_pos (Finset.prod_pos fun i _ => (y₀ i).den_pos)
    (Finset.prod_pos fun a _ => Finset.prod_pos fun i _ => (w660904 a i).den_pos)
  have hy₀ : ∀ i, ∃ z : ℤ, ((y₀ i : ℚ) : ℂ) = z / L₀ := fun i =>
    w050243 _ _ w712505
      (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun i => (y₀ i).den) (Finset.mem_univ i)) _)
  have w952550 : ∀ a i, ∃ z : ℤ, ((w660904 a i : ℚ) : ℂ) = z / L₀ := fun a i =>
    w050243 _ _ w712505 (dvd_mul_of_dvd_right
      ((Finset.dvd_prod_of_mem (fun i => (w660904 a i).den) (Finset.mem_univ i)).trans
        (Finset.dvd_prod_of_mem (fun a => ∏ i, (w660904 a i).den) (Finset.mem_univ a))) _)
  let W : w541248 g → w300491 g := fun v => of fun j a => w901389 (sym v) (fun i => (w660904 a i : ℂ)) j
  have core : ∀ γ : w467740 g, w217070 (4 * L₀ ^ 2) γ.1 1 → ∀ v ∈ w624951 g,
      w456816 (sym v) y₀ • W (w177209 γ v) = w456816 (sym (w177209 γ v)) y₀ • (den γ.1 (sym v) * W v) := by
    intro γ hγ v w573381
    have h4 : w217070 4 γ.1 1 := fun i j =>
      (Int.natCast_dvd_natCast.mpr (Dvd.intro (L₀ ^ 2) rfl)).trans (hγ i j)
    obtain ⟨κ, -, hκ⟩ := w900813 g γ h4 v w573381
    have hθ : w456816 (sym v) y₀ = κ * w456816 (sym (w177209 γ v)) y₀ := by
      rw [(w493922 g).1, (w493922 g).1, (hκ _).1, (w852315 w453613 _ L₀ w712505 γ hγ _ hy₀).1]
    have hW : den γ.1 (sym v) * W v = κ • W (w177209 γ v) := by
      ext j a
      have h := congrFun (hκ fun i => (w660904 a i : ℂ)).2 j
      rw [(w852315 w453613 _ L₀ w712505 γ hγ _ (w952550 a)).2] at h
      simpa [W, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
    rw [hW, hθ, smul_smul, mul_comm]
  refine ⟨2 * L₀ ^ 2, W, by positivity, fun i j => (w513187 g (w660904 j)).2 i, w336925, ?_⟩
  intro γ hγ
  have h2 : 2 * (2 * L₀ ^ 2) = 4 * L₀ ^ 2 := by ring
  rw [h2] at hγ
  rcases hγ with hγ | hγ
  · exact ⟨1, one_pow 2, fun v w573381 => by rw [one_mul]; exact core γ hγ v w573381⟩
  · refine ⟨-1, by norm_num, fun v w573381 => ?_⟩
    have hneg : w217070 (4 * L₀ ^ 2) (w299072 γ).1 1 := fun i j => by
      have h := dvd_neg.mpr (hγ i j)
      convert h using 1
      simp only [w299072, Matrix.sub_apply, Matrix.neg_apply]
      ring
    have h := core (w299072 γ) hneg v w573381
    rw [w175416, w908560] at h
    rw [h, Matrix.neg_mul, smul_neg, neg_one_mul, neg_smul]

end w810138.w468798
