import P.M90018

set_option autoImplicit false
noncomputable section
namespace w872523.P.w730902
open Matrix
open w810138.w645496 (w870640)
open Fintype (card)

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem w091259 {R : Type} [Ring R] (δ : ℕ) : v930430 R (δ • (1 : Matrix ι ι ℤ)) = (δ : R) • 1 := by
  ext i j; simp only [v930430, map_apply, Matrix.smul_apply, one_apply]; split_ifs <;> simp

theorem v193183 (w210557 : w023956) {m n : Type} {δ : ℕ} (hδ : 0 < δ) {A B : Matrix m n w603599}
    (h : (δ : w603599) • A = (δ : w603599) • B) : A = B := by
  refine Matrix.ext fun i j => ?_
  have h1 : (δ : w603599) * A i j = δ * B i j := congrFun (congrFun h i) j
  refine sub_eq_zero.1 (w210557.2.1 δ _ (by exact_mod_cast hδ.ne') ?_)
  rw [zsmul_eq_mul, Int.cast_natCast, mul_sub, h1, sub_self]

theorem v473848 {δ : ℕ} (hc : card κ = card ι) (hδ : 0 < δ) {T : Matrix ι κ ℤ} {T' : Matrix κ ι ℤ}
    (h : T' * T = δ • 1) : T * T' = δ • 1 := by
  have h0 : (δ : ℚ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hq : ((δ : ℚ)⁻¹ • v930430 ℚ T') * v930430 ℚ T = 1 := by
    rw [Matrix.smul_mul, ← w099627, h, w091259, smul_smul, inv_mul_cancel₀ h0, one_smul]
  have h2 := (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hc.symm)).2 hq
  rw [Matrix.mul_smul, ← w099627] at h2
  apply Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective
  change v930430 ℚ (T * T') = v930430 ℚ (δ • 1)
  rw [w091259]
  calc v930430 ℚ (T * T') = (δ : ℚ) • ((δ : ℚ)⁻¹ • v930430 ℚ (T * T')) := by
        rw [smul_smul, mul_inv_cancel₀ h0, one_smul]
    _ = (δ : ℚ) • 1 := by rw [h2]

theorem move {R : Type} [CommRing R] {δ : ℕ} {T : Matrix ι κ ℤ} {T' : Matrix κ ι ℤ} (h1 : T' * T = δ • 1)
    (h2 : T * T' = δ • 1) {A : Matrix ι ι R} {B : Matrix κ κ R} (h : v930430 R T * B = A * v930430 R T) :
    (δ : R) • (B * v930430 R T') = (δ : R) • (v930430 R T' * A) := by
  calc (δ : R) • (B * v930430 R T') = v930430 R (T' * T) * B * v930430 R T' := by
        rw [h1, w091259]; simp only [Matrix.smul_mul, Matrix.one_mul]
    _ = v930430 R T' * A * v930430 R (T * T') := by
        rw [w099627, w099627, Matrix.mul_assoc (v930430 R T'), h]; simp only [Matrix.mul_assoc]
    _ = (δ : R) • (v930430 R T' * A) := by rw [h2, w091259, Matrix.mul_smul, Matrix.mul_one]

theorem w199353 (w210557 : w023956) (k : w870640) (L : w911996 (w409063 k) ι) (L' : w911996 (w409063 k) κ) (hi : w571054 L' L) (hm : w704268 k L) :
    w704268 k L' := by
  obtain ⟨hc, T, hT, δ, hδ, T', hT'⟩ := hi
  have w944431 : v930430 ℝ T * L'.j = L.j * v930430 ℝ T ∧
      ∀ s ∈ (⊤ : Subgroup (w409063 k)), v930430 w603599 T * L'.ρ s = L.ρ s * v930430 w603599 T := hT
  have w414016 := v473848 hc hδ hT'
  have hj' : v930430 ℝ T' * L.j = L'.j * v930430 ℝ T' :=
    ((smul_right_injective _ (by exact_mod_cast hδ.ne' : (δ : ℝ) ≠ 0)) (move hT' w414016 w944431.1)).symm
  have w694965 : ∀ s, v930430 w603599 T' * L.ρ s = L'.ρ s * v930430 w603599 T' := fun s =>
    (v193183 w210557 hδ (move hT' w414016 (w944431.2 s (Subgroup.mem_top s)))).symm
  obtain ⟨h, τ, E, φ, hh, hs, hE, w513829, hj, hρ⟩ := hm
  have h0 : (δ : ℚ) ≠ 0 := by exact_mod_cast hδ.ne'
  have e2 : v930430 ℚ T * v930430 ℚ T' = (δ : ℚ) • 1 := by rw [← w099627, w414016, w091259]
  refine ⟨h, τ, ((δ : ℚ) ^ 2)⁻¹ • ((v930430 ℚ T)ᵀ * E * v930430 ℚ T), fun i => T' * φ i,
    hh.trans (by rw [hc]), hs, ?_, ?_, ?_, ?_⟩
  · rw [transpose_smul, transpose_mul, transpose_mul, transpose_transpose, hE]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, smul_neg]
  · rw [← w513829]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [w099627, transpose_mul]
    calc (v930430 ℚ (φ i))ᵀ * (v930430 ℚ T')ᵀ * (((δ : ℚ) ^ 2)⁻¹ • ((v930430 ℚ T)ᵀ * E * v930430 ℚ T)) * (v930430 ℚ T' * v930430 ℚ (φ i))
        = ((δ : ℚ) ^ 2)⁻¹ • ((v930430 ℚ (φ i))ᵀ * (v930430 ℚ T * v930430 ℚ T')ᵀ * E * (v930430 ℚ T * v930430 ℚ T') * v930430 ℚ (φ i)) := by
          simp only [transpose_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = _ := by
          rw [e2, transpose_smul, transpose_one]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_smul]
          rw [show ((δ : ℚ) ^ 2)⁻¹ * ((δ : ℚ) * (δ : ℚ)) = 1 by
            rw [← sq, inv_mul_cancel₀ (pow_ne_zero 2 h0)], one_smul]
  · intro i; dsimp only; rw [w099627, Matrix.mul_assoc, hj i, ← Matrix.mul_assoc, hj', Matrix.mul_assoc]
  · intro σ
    obtain ⟨u, hu, hu2⟩ := hρ σ
    exact ⟨u, hu, fun i => by dsimp only; rw [w099627, Matrix.mul_assoc, hu2 i, ← Matrix.mul_assoc, w694965, Matrix.mul_assoc]⟩

end w872523.P.w730902
