module
public import P.M33486

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem w263161 (τ : ℍ) {m k m' k' : ℤ} :
    (m : ℂ) + k * τ = m' + k' * τ ↔ m = m' ∧ k = k' := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩
  have w588651 := congrArg Complex.im h
  simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re, coe_im,
    coe_re, zero_mul, zero_add, add_zero] at w588651
  have hk : k = k' := by exact_mod_cast mul_right_cancel₀ τ.im_pos.ne' w588651
  subst hk
  exact ⟨by exact_mod_cast add_right_cancel h, rfl⟩

theorem w914315 {τ : ℍ} {ω : ℂ} :
    ω ∈ (w177084 τ).lattice ↔ ∃ m k : ℤ, ω = m + k * τ := by
  rw [PeriodPair.mem_lattice]
  exact ⟨fun ⟨m, k, h⟩ ↦ ⟨m, k, by rw [← h]; simp [w177084]⟩,
    fun ⟨m, k, h⟩ ↦ ⟨m, k, by rw [h]; simp [w177084]⟩⟩

theorem w730754 {Λ : PeriodPair} {c : ℂ} {τ : ℍ}
    (hΛ : ∀ z, z ∈ Λ.lattice ↔ ∃ ω ∈ (w177084 τ).lattice, z = c * ω) (z : ℂ) :
    z ∈ Λ.lattice ↔ ∃ m k : ℤ, z = c * (m + k * τ) := by
  rw [hΛ]
  constructor
  · rintro ⟨ω, hω, rfl⟩
    obtain ⟨m, k, rfl⟩ := w914315.mp hω
    exact ⟨m, k, rfl⟩
  · rintro ⟨m, k, rfl⟩
    exact ⟨_, w914315.mpr ⟨m, k, rfl⟩, rfl⟩

theorem w625579 {X : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ : ℍ} (hX : w891620 X τ₁ τ₂) :
    w668754 X τ₁ = X 0 0 - X 1 0 * τ₂ ∧ w668754 X τ₁ * τ₁ = X 1 1 * τ₂ - X 0 1 := by
  have hD : (X 1 0 : ℂ) * τ₁ + X 1 1 ≠ 0 := fun hD ↦
    w431307 hX (by rw [w668754, hD, div_zero])
  have w557112 : (X.det : ℂ) = X 0 0 * X 1 1 - X 0 1 * X 1 0 := by
    rw [det_fin_two]
    push_cast
    ring
  have h := hX.2
  constructor
  · rw [w668754, div_eq_iff hD, w557112]
    linear_combination (-(X 1 0 : ℂ)) * h
  · rw [w668754, div_mul_eq_mul_div, div_eq_iff hD, w557112]
    linear_combination (X 1 1 : ℂ) * h

theorem w651748 (k : ℤ) (X : Matrix (Fin 2) (Fin 2) ℤ) (τ : ℍ) :
    w668754 (k • X) τ = k * w668754 X τ := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [w668754]
  have hk' : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  simp only [w668754, det_smul, Fintype.card_fin, Matrix.smul_apply, smul_eq_mul,
    Int.cast_mul, Int.cast_pow]
  rw [show (k : ℂ) * X 1 0 * τ + k * X 1 1 = k * (X 1 0 * τ + X 1 1) by ring, pow_two, mul_assoc,
    mul_div_mul_left _ _ hk', mul_div_assoc]

theorem w790003 {τ₁ τ₂ : ℍ} {X₀ : Matrix (Fin 2) (Fin 2) ℤ}
    (w640087 : w891620 X₀ τ₁ τ₂) (hgen : ∀ X, w891620 X τ₁ τ₂ → ∃ k : ℤ, X = k • X₀) (d : ℤ)
    (hd : ∀ i j, d ∣ X₀ i j) : IsUnit d := by
  choose Y hY using hd
  set X' : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of Y with w628380
  have hX : X₀ = d • X' := by
    ext i j
    simp [X', hY i j]
  have w557112 : X₀.det = d ^ 2 * X'.det := by rw [hX, det_smul, Fintype.card_fin]
  have hpos : 0 < X'.det := pos_of_mul_pos_right (w557112 ▸ w640087.1) (sq_nonneg d)
  have w579870 : (d : ℂ) ≠ 0 := by
    rintro h0
    rw [Int.cast_eq_zero] at h0
    have h1 := w640087.1
    rw [w557112, h0] at h1
    simp at h1
  have hX' : w891620 X' τ₁ τ₂ := by
    refine ⟨hpos, mul_left_cancel₀ w579870 ?_⟩
    have h2 := w640087.2
    simp only [hY] at h2
    push_cast at h2
    simp only [X', of_apply]
    linear_combination h2
  obtain ⟨k, hk⟩ := hgen X' hX'
  have h3 : X'.det = (k * d) ^ 2 * X'.det := by
    conv_lhs => rw [hk, hX, smul_smul, det_smul, Fintype.card_fin]
  have h4 : (k * d) ^ 2 = 1 := mul_right_cancel₀ hpos.ne' (h3.symm.trans (one_mul _).symm)
  exact isUnit_of_dvd_one ⟨k ^ 2 * d, by linear_combination (-1 : ℤ) * h4⟩

end w387988.v622112
