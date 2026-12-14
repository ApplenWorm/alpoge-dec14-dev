import Mathlib
import P.M90018

set_option autoImplicit false

namespace w872523.P.w615041
open w872523 Matrix
open scoped Kronecker

section
variable {Γ ι κ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem w964807 {L : w911996 Γ ι} {L' : w911996 Γ κ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ} :
    a ∈ Hom L L' Δ ↔ (v930430 ℝ a * L.j = L'.j * v930430 ℝ a ∧ ∀ s ∈ Δ, v930430 w603599 a * L.ρ s = L'.ρ s * v930430 w603599 a) := Iff.rfl

theorem w324006 {L : w911996 Γ ι} {L' : w911996 Γ κ} {a : Matrix κ ι ℤ} :
    a ∈ Hom L L' ⊥ ↔ v930430 ℝ a * L.j = L'.j * v930430 ℝ a := by
  rw [w964807]
  refine ⟨And.left, fun h => ⟨h, fun s hs => ?_⟩⟩
  rw [Subgroup.mem_bot.1 hs, map_one, map_one, Matrix.mul_one, Matrix.one_mul]

theorem w091259 {R : Type} [Ring R] (n : ℕ) (a : Matrix κ ι ℤ) : v930430 R (n • a) = n • v930430 R a := by
  ext; simp

theorem w856003 {R : Type} [Ring R] : v930430 R (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

theorem w356003 (L : w911996 Γ ι) (s : Γ) : L.ρ s * L.ρ s⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

theorem w660719 {m n : Type} (d : ℕ) (hd : 0 < d) (X Y : Matrix m n ℝ) (h : d • X = d • Y) : X = Y := by
  ext i j
  have := congr_fun (congr_fun h i) j
  simp only [Matrix.smul_apply, nsmul_eq_mul] at this
  exact mul_left_cancel₀ (by exact_mod_cast hd.ne') this

theorem w070254 (w210557 : w023956) {m n : Type} (d : ℕ) (hd : 0 < d) (X Y : Matrix m n w603599) (h : d • X = d • Y) :
    X = Y := by
  refine Matrix.ext fun i j => ?_
  have := congr_fun (congr_fun h i) j
  simp only [Matrix.smul_apply] at this
  refine sub_eq_zero.1 (w210557.2.1 (d : ℤ) (X i j - Y i j) (by exact_mod_cast hd.ne') ?_)
  rw [smul_sub, Nat.cast_smul_eq_nsmul ℤ, Nat.cast_smul_eq_nsmul ℤ, this, sub_self]

theorem w309430 (w210557 : w023956) {m n : Type} (d : ℕ) (a : Matrix m n ℤ) (M : Matrix m n w603599) (h : v930430 w603599 a = d • M) :
    ∃ c : Matrix m n ℤ, a = d • c := by
  have hd : ∀ i j, (d : ℤ) ∣ a i j := fun i j => w210557.2.2.2.1 d (a i j) (M i j) (by
    have := congr_fun (congr_fun h i) j
    simp only [v930430, Matrix.map_apply, Matrix.smul_apply] at this
    rw [Nat.cast_smul_eq_nsmul ℤ, ← this])
  choose c hc using hd
  exact ⟨of c, by ext i j; simp [hc i j]⟩

theorem w016529 (w210557 : w023956) (L : w911996 Γ ι) (L' : w911996 Γ κ) (hI : w571054 L L') (hN : w496948 L' L') : w496948 L L := by
  obtain ⟨hcard, T, hT, δ, hδ, T', hT'⟩ := hI
  have hTT' : T * T' = δ • 1 := by
    have w522544 : (δ : ℚ) ≠ 0 := by exact_mod_cast hδ.ne'
    have h1 : ((δ : ℚ)⁻¹ • v930430 ℚ T') * v930430 ℚ T = 1 := by
      rw [Matrix.smul_mul, ← w099627, hT', w091259, w856003, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
        inv_mul_cancel₀ w522544, one_smul]
    have h2 := (mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hcard)).1 h1
    rw [Matrix.mul_smul, ← w099627] at h2
    have h3 : v930430 ℚ (T * T') = v930430 ℚ (δ • (1 : Matrix κ κ ℤ)) := by
      rw [w091259, w856003, ← Nat.cast_smul_eq_nsmul ℚ, ← h2, smul_smul, mul_inv_cancel₀ w522544, one_smul]
    ext i j
    have := congr_fun (congr_fun h3 i) j
    exact Int.cast_injective (α := ℚ) (by simpa only [v930430, Matrix.map_apply] using this)
  have e1 : ∀ (R : Type) [Ring R], v930430 R T' * v930430 R T = δ • (1 : Matrix ι ι R) := fun R _ => by
    rw [← w099627, hT', w091259, w856003]
  have e2 : ∀ (R : Type) [Ring R], v930430 R T * v930430 R T' = δ • (1 : Matrix κ κ R) := fun R _ => by
    rw [← w099627, hTT', w091259, w856003]
  have w857782 : v930430 ℝ T * L.j = L'.j * v930430 ℝ T := (w964807.1 hT).1
  have w944431 : ∀ s, v930430 w603599 T * L.ρ s = L'.ρ s * v930430 w603599 T := fun s => (w964807.1 hT).2 s (Subgroup.mem_top s)
  have w902941 : v930430 ℝ T' * L'.j = L.j * v930430 ℝ T' := by
    apply w660719 δ hδ
    calc δ • (v930430 ℝ T' * L'.j) = v930430 ℝ T' * L'.j * (v930430 ℝ T * v930430 ℝ T') := by
          rw [e2, Matrix.mul_smul, Matrix.mul_one]
      _ = v930430 ℝ T' * (v930430 ℝ T * L.j) * v930430 ℝ T' := by rw [w857782]; simp only [Matrix.mul_assoc]
      _ = (v930430 ℝ T' * v930430 ℝ T) * L.j * v930430 ℝ T' := by simp only [Matrix.mul_assoc]
      _ = δ • (L.j * v930430 ℝ T') := by rw [e1, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
  intro s a ha
  rw [w324006] at ha
  have hb : T * a * T' ∈ Hom L' L' ⊥ := by
    rw [w324006, w099627, w099627]
    simp only [Matrix.mul_assoc]
    rw [w902941, ← Matrix.mul_assoc (v930430 ℝ a), ha]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (v930430 ℝ T) L.j, w857782]
    simp only [Matrix.mul_assoc]
  obtain ⟨b', hb', hbs⟩ := hN s _ hb
  have w941018 := w324006.1 hb'
  have key : v930430 w603599 (T' * b' * T) * L.ρ s = (δ * δ) • (L.ρ s * v930430 w603599 a) := by
    rw [w099627, w099627]
    calc v930430 w603599 T' * v930430 w603599 b' * v930430 w603599 T * L.ρ s = v930430 w603599 T' * (v930430 w603599 b' * L'.ρ s) * v930430 w603599 T := by
          simp only [Matrix.mul_assoc, w944431]
      _ = v930430 w603599 T' * (L'.ρ s * v930430 w603599 (T * a * T')) * v930430 w603599 T := by rw [hbs]
      _ = (v930430 w603599 T' * (L'.ρ s * v930430 w603599 T)) * v930430 w603599 a * (v930430 w603599 T' * v930430 w603599 T) := by
          rw [w099627, w099627]; simp only [Matrix.mul_assoc]
      _ = (δ * δ) • (L.ρ s * v930430 w603599 a) := by
          rw [← w944431, ← Matrix.mul_assoc (v930430 w603599 T'), e1 w603599]
          simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  have w362322 : v930430 w603599 (T' * b' * T) = (δ * δ) • (L.ρ s * v930430 w603599 a * L.ρ s⁻¹) := by
    calc v930430 w603599 (T' * b' * T) = v930430 w603599 (T' * b' * T) * (L.ρ s * L.ρ s⁻¹) := by rw [w356003, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, key, Matrix.smul_mul]
  obtain ⟨c, hc⟩ := w309430 w210557 (δ * δ) _ _ w362322
  have hc0 : v930430 ℝ (T' * b' * T) * L.j = L.j * v930430 ℝ (T' * b' * T) := by
    rw [w099627, w099627]
    simp only [Matrix.mul_assoc]
    rw [w857782, ← Matrix.mul_assoc (v930430 ℝ b'), w941018, Matrix.mul_assoc, ← Matrix.mul_assoc (v930430 ℝ T'), w902941]
    simp only [Matrix.mul_assoc]
  refine ⟨c, w324006.2 ?_, ?_⟩
  · apply w660719 (δ * δ) (Nat.mul_pos hδ hδ)
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← w091259, ← hc]
    exact hc0
  · apply w070254 w210557 (δ * δ) (Nat.mul_pos hδ hδ)
    rw [← key, hc, w091259, Matrix.smul_mul]

theorem w796673 (L : w911996 Γ ι) (L' : w911996 Γ κ) (h1 : w496948 L L) (h2 : w496948 L L') (h3 : w496948 L' L) (h4 : w496948 L' L') :
    w496948 (L.v078602 L') (L.v078602 L') := by
  intro s a ha
  obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, a = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks a).symm⟩
  have hj : (L.v078602 L').j = fromBlocks L.j 0 0 L'.j := rfl
  have hr : (L.v078602 L').ρ s = fromBlocks (L.ρ s) 0 0 (L'.ρ s) := rfl
  rw [w324006, hj] at ha
  simp only [v930430, fromBlocks_map, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add] at ha
  rw [fromBlocks_inj] at ha
  obtain ⟨hA, hB, hC, hD⟩ := ha
  obtain ⟨A', hA', eA⟩ := h1 s A (w324006.2 hA)
  obtain ⟨B', hB', eB⟩ := h3 s B (w324006.2 hB)
  obtain ⟨C', hC', w164545⟩ := h2 s C (w324006.2 hC)
  obtain ⟨D', hD', w121947⟩ := h4 s D (w324006.2 hD)
  refine ⟨fromBlocks A' B' C' D', w324006.2 ?_, ?_⟩
  · rw [hj]
    simp only [v930430, fromBlocks_map, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    exact fromBlocks_inj.2 ⟨w324006.1 hA', w324006.1 hB', w324006.1 hC', w324006.1 hD'⟩
  · rw [hr]
    simp only [v930430, fromBlocks_map, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    exact fromBlocks_inj.2 ⟨eA, eB, w164545, w121947⟩

section pow
variable {μ : Type} [Fintype μ] [DecidableEq μ]

def w683382 {R : Type} (X : Matrix (ι × μ) (ι × μ) R) (p q : μ) : Matrix ι ι R := of fun k k' => X (k, p) (k', q)

theorem w861673 {R : Type} {X Y : Matrix (ι × μ) (ι × μ) R} (h : ∀ p q, w683382 X p q = w683382 Y p q) : X = Y := by
  ext ⟨i, p⟩ ⟨i', q⟩
  exact congr_fun (congr_fun (h p q) i) i'

theorem w696894 {R : Type} [Semiring R] (B : μ → Matrix ι ι R) (X : Matrix (ι × μ) (ι × μ) R) (p q : μ) :
    w683382 (blockDiagonal B * X) p q = B p * w683382 X p q := by
  ext i i'
  simp only [w683382, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [ite_mul]

theorem w060460 {R : Type} [Semiring R] (B : μ → Matrix ι ι R) (X : Matrix (ι × μ) (ι × μ) R) (p q : μ) :
    w683382 (X * blockDiagonal B) p q = w683382 X p q * B q := by
  ext i i'
  simp only [w683382, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_ite]

theorem w686503 {R : Type} [Ring R] (X : Matrix (ι × μ) (ι × μ) ℤ) (p q : μ) :
    w683382 (v930430 R X) p q = v930430 R (w683382 X p q) := by
  ext; rfl

theorem w822886 (L : w911996 Γ ι) : (L.pow μ).j = blockDiagonal fun _ => L.j := rfl
theorem w213541 (L : w911996 Γ ι) (s : Γ) : (L.pow μ).ρ s = blockDiagonal fun _ => L.ρ s := rfl

theorem w767281 (L : w911996 Γ ι) (h : w496948 L L) : w496948 (L.pow μ) (L.pow μ) := by
  intro s a ha
  rw [w324006, w822886] at ha
  have hb : ∀ p q, ∃ b ∈ Hom L L ⊥, L.ρ s * v930430 w603599 (w683382 a p q) = v930430 w603599 b * L.ρ s := by
    intro p q
    refine h s _ (w324006.2 ?_)
    have := congrArg (fun X => w683382 X p q) ha
    simpa only [w060460, w696894, w686503] using this
  choose b hb hbs using hb
  let a' : Matrix (ι × μ) (ι × μ) ℤ := fun x y => b x.2 y.2 x.1 y.1
  have w465220 : ∀ p q, w683382 a' p q = b p q := fun p q => by ext; rfl
  refine ⟨a', w324006.2 ?_, ?_⟩
  · rw [w822886]
    refine w861673 fun p q => ?_
    rw [w060460, w696894, w686503, w465220]
    exact w324006.1 (hb p q)
  · rw [w213541]
    refine w861673 fun p q => ?_
    rw [w060460, w696894, w686503, w686503, w465220]
    exact hbs p q

theorem w975603 (χ : Γ → w603599) (L : w911996 Γ ι) (h : w704041 χ L) : w704041 χ (L.pow μ) := by
  obtain ⟨E, hj, ⟨hE, hpos⟩, hs⟩ := h
  refine ⟨blockDiagonal fun _ => E, ?_, ⟨?_, ?_⟩, fun s => ?_⟩
  · rw [w822886, ← blockDiagonal_mul, hj]
    ext ⟨i, p⟩ ⟨i', q⟩
    by_cases hp : p = q <;> by_cases hi : i = i' <;> simp [blockDiagonal_apply, Matrix.one_apply, hp, hi]
  · have w745764 : ∀ i i', E i' i = -E i i' := fun i i' => by
      simpa using congr_fun (congr_fun hE i) i'
    ext ⟨i, p⟩ ⟨i', q⟩
    by_cases hp : p = q
    · subst hp; simpa [blockDiagonal_apply] using w745764 i i'
    · simp [blockDiagonal_apply, hp, Ne.symm hp]
  · have e : (L.pow μ).jᵀ * (blockDiagonal fun _ : μ => E).map (Int.cast : ℤ → ℝ) =
        (L.jᵀ * E.map (Int.cast : ℤ → ℝ)) ⊗ₖ (1 : Matrix μ μ ℝ) := by
      rw [w822886, blockDiagonal_transpose, blockDiagonal_map _ _ Int.cast_zero, ← blockDiagonal_mul]
      ext ⟨i, p⟩ ⟨i', q⟩
      by_cases hp : p = q <;> simp [blockDiagonal_apply, kroneckerMap_apply, Matrix.one_apply, hp]
    rw [e]
    exact hpos.kronecker PosDef.one
  · have hm : v930430 w603599 (blockDiagonal fun _ : μ => E) = blockDiagonal fun _ => v930430 w603599 E :=
      blockDiagonal_map _ _ Int.cast_zero
    rw [hm, w213541, blockDiagonal_transpose, ← blockDiagonal_mul, ← blockDiagonal_mul, ← blockDiagonal_smul]
    congr 1
    funext p
    exact hs s

end pow
end
end w872523.P.w615041

theorem w872523.P.w030254 (w210557 : w872523.w023956) (w802744 : w872523.w733392) : w872523.w615041 := by
  intro Γ ι κ _ _ _ _ _ L L'
  exact ⟨w872523.P.w615041.w016529 w210557 L L', w872523.P.w615041.w796673 L L',
    fun μ _ _ => ⟨w872523.P.w615041.w767281 L, fun χ => w872523.P.w615041.w975603 χ L⟩⟩
