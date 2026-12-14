import P.M90018

set_option autoImplicit false
noncomputable section
namespace w872523.P.v393366
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def w737465 (E a : Matrix ι ι ℤ) : Matrix ι ι ℤ := E.det • (E.adjugate * aᵀ * E)

section ring
variable {R : Type} [CommRing R]
theorem w679162 {E p q a : Matrix ι ι R} (hE : E * p = q * E) (ha : aᵀ * q = q * aᵀ) :
    E.det • (E.adjugate * aᵀ * E) * p = p * (E.det • (E.adjugate * aᵀ * E)) := by
  have k : E.det • (E.adjugate * q) = E.det • (p * E.adjugate) := by
    calc E.det • (E.adjugate * q) = E.adjugate * q * (E * E.adjugate) := by
          rw [mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
      _ = E.adjugate * (q * E) * E.adjugate := by simp only [Matrix.mul_assoc]
      _ = E.adjugate * (E * p) * E.adjugate := by rw [hE]
      _ = E.adjugate * E * p * E.adjugate := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
  calc E.det • (E.adjugate * aᵀ * E) * p = E.det • (E.adjugate * (aᵀ * q) * E) := by
        rw [Matrix.smul_mul]; simp only [Matrix.mul_assoc, hE]
    _ = E.det • (E.adjugate * q) * aᵀ * E := by rw [ha]; simp only [Matrix.smul_mul, Matrix.mul_assoc]
    _ = E.det • (p * E.adjugate) * aᵀ * E := by rw [k]
    _ = _ := by simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

theorem w146263 (E a : Matrix ι ι ℤ) :
    v930430 R (w737465 E a) = (v930430 R E).det • ((v930430 R E).adjugate * (v930430 R a)ᵀ * v930430 R E) := by
  have e : v930430 R E.adjugate = (v930430 R E).adjugate := (Int.castRingHom R).map_adjugate E
  have d : ((E.det : ℤ) : R) = (v930430 R E).det := (Int.castRingHom R).map_det E
  have t : v930430 R aᵀ = (v930430 R a)ᵀ := by ext; simp
  have s : ∀ (c : ℤ) (X : Matrix ι ι ℤ), v930430 R (c • X) = (c : R) • v930430 R X := fun c X => by
    ext; simp only [v930430, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
  rw [w737465, s, w099627, w099627, t, e, d]

theorem w422765 (a : Matrix ι ι ℤ) : ((a.trace : ℤ) : R) = (v930430 R a).trace :=
  AddMonoidHom.map_trace (Int.castRingHom R) a
end ring

def w731930 {R : Type} [CommRing R] (E a b : Matrix ι ι R) : R := E.det * (a * E.adjugate * bᵀ * E).trace

open scoped MatrixOrder in
theorem w060289 {E j a : Matrix ι ι ℝ} (hQ : (jᵀ * E).PosDef) (c : a * j = j * a) (a0 : a ≠ 0) : 0 < w731930 E a a := by
  obtain ⟨_, ⟨C, rfl⟩, e⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hQ.isStrictlyPositive
  obtain ⟨C, C', h2, h1⟩ := C
  replace e : jᵀ * E = Cᵀ * C := by simpa [star_eq_conjTranspose] using e
  have t : C'ᵀ * Cᵀ = 1 := by rw [← transpose_mul, h2, transpose_one]
  have i : C' * C'ᵀ * jᵀ * E = 1 := by
    rw [Matrix.mul_assoc, e, Matrix.mul_assoc, ← Matrix.mul_assoc C'ᵀ, t, Matrix.one_mul, h1]
  have d : E.det ≠ 0 := (isUnit_det_of_left_inverse i).ne_zero
  have ad : E.adjugate = E.det • (C' * C'ᵀ * jᵀ) := by
    rw [← Matrix.one_mul E.adjugate, ← i, Matrix.mul_assoc _ E, mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  have c' : jᵀ * aᵀ = aᵀ * jᵀ := by rw [← transpose_mul, c, transpose_mul]
  have k : (a * (C' * C'ᵀ * jᵀ) * aᵀ * E).trace = (C * a * C' * (C * a * C')ᴴ).trace := by
    calc _ = (a * C' * C'ᵀ * (jᵀ * aᵀ) * E).trace := by simp only [Matrix.mul_assoc]
      _ = (a * C' * C'ᵀ * aᵀ * Cᵀ * C).trace := by rw [c']; simp only [Matrix.mul_assoc, e]
      _ = _ := by rw [trace_mul_comm, conjTranspose_eq_transpose_of_trivial]; simp only [transpose_mul, Matrix.mul_assoc]
  have p : 0 < (C * a * C' * (C * a * C')ᴴ).trace := (posSemidef_self_mul_conjTranspose _).trace_nonneg.lt_of_ne' fun z => a0 (by
    have := congrArg (C' * · * C) (trace_mul_conjTranspose_self_eq_zero_iff.1 z)
    simp only [← Matrix.mul_assoc, h1, Matrix.one_mul] at this
    rwa [Matrix.mul_assoc, h1, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul] at this)
  rw [w731930, ad, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul, k, smul_eq_mul, ← mul_assoc]
  exact mul_pos (mul_self_pos.2 d) p

variable {Γ : Type} [Group Γ]

theorem w197341 {L : w911996 Γ ι} {χ : Γ → w603599} {E : Matrix ι ι ℤ} {Δ : Subgroup Γ} (hinv : v601406 χ L E)
    {a : Matrix ι ι ℤ} (ha : a ∈ Hom L L Δ) : w737465 E a ∈ Hom L L Δ := by
  obtain ⟨-, ⟨w313531, hQ⟩, hE⟩ := hinv
  refine ⟨?_, fun s hs => ?_⟩
  · have sym : (L.jᵀ * v930430 ℝ E)ᵀ = L.jᵀ * v930430 ℝ E := by
      have := hQ.1
      rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
    have sk : (v930430 ℝ E)ᵀ = -v930430 ℝ E := by
      rw [← w896819, ← w313531]; ext; simp
    rw [transpose_mul, transpose_transpose, sk] at sym
    have w074646 : v930430 ℝ E * L.j = -L.jᵀ * v930430 ℝ E := by rw [Matrix.neg_mul, ← sym, Matrix.neg_mul, neg_neg]
    have hc : (v930430 ℝ a)ᵀ * -L.jᵀ = -L.jᵀ * (v930430 ℝ a)ᵀ := by
      rw [Matrix.mul_neg, Matrix.neg_mul, ← transpose_mul, ← transpose_mul, ha.1]
    rw [w146263]
    exact w679162 w074646 hc
  · have m1 : L.ρ s * L.ρ s⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have t : (L.ρ s⁻¹)ᵀ * (L.ρ s)ᵀ = 1 := by rw [← transpose_mul, m1, transpose_one]
    have w939143 : v930430 w603599 E * L.ρ s = (χ s • (L.ρ s⁻¹)ᵀ) * v930430 w603599 E := by
      calc v930430 w603599 E * L.ρ s = (L.ρ s⁻¹)ᵀ * (L.ρ s)ᵀ * v930430 w603599 E * L.ρ s := by rw [t, Matrix.one_mul]
        _ = (L.ρ s⁻¹)ᵀ * ((L.ρ s)ᵀ * v930430 w603599 E * L.ρ s) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hE s, Matrix.mul_smul, Matrix.smul_mul]
    have hc : (v930430 w603599 a)ᵀ * (χ s • (L.ρ s⁻¹)ᵀ) = (χ s • (L.ρ s⁻¹)ᵀ) * (v930430 w603599 a)ᵀ := by
      rw [Matrix.mul_smul, Matrix.smul_mul, ← transpose_mul, ← transpose_mul, ha.2 _ (inv_mem hs)]
    rw [w146263]
    exact w679162 w939143 hc
end w872523.P.v393366

open Matrix w872523.P.v393366 in
theorem w872523.P.v179057 (w814006 : w872523.w023956) : w872523.w243231 := by
  intro Γ ι _ _ _ L χ E Δ hinv
  have hinv' := hinv
  obtain ⟨-, ⟨-, hQ⟩, -⟩ := hinv'
  have d : ((E.det : ℤ) : ℝ) = (v930430 ℝ E).det := (Int.castRingHom ℝ).map_det E
  have w795163 : (v930430 ℝ E).det ≠ 0 := fun h => by
    have := hQ.det_pos
    rw [det_mul, h, mul_zero] at this
    exact lt_irrefl _ this
  refine ⟨fun a ha => ⟨E.det.natAbs ^ 2, w737465 E a, ?_, w197341 hinv ha, ?_⟩, fun y hy h0 => ?_⟩
  · have : E.det ≠ 0 := fun h => w795163 (by rw [← d, h, Int.cast_zero])
    exact pow_pos (Int.natAbs_pos.2 this) 2
  · have hm : ((E.det.natAbs ^ 2 : ℕ) : ℝ) = (v930430 ℝ E).det ^ 2 := by
      rw [← d]; first | simp [sq_abs] | (push_cast; simp [sq_abs])
    have hc : L.jᵀ * (v930430 ℝ a)ᵀ = (v930430 ℝ a)ᵀ * L.jᵀ := by rw [← transpose_mul, ← transpose_mul, ha.1]
    rw [w146263, ← Nat.cast_smul_eq_nsmul ℝ, hm]
    calc L.jᵀ * v930430 ℝ E * ((v930430 ℝ E).det • ((v930430 ℝ E).adjugate * (v930430 ℝ a)ᵀ * v930430 ℝ E))
        = (v930430 ℝ E).det • (L.jᵀ * (v930430 ℝ E * (v930430 ℝ E).adjugate) * (v930430 ℝ a)ᵀ * v930430 ℝ E) := by
          rw [Matrix.mul_smul]; simp only [Matrix.mul_assoc]
      _ = (v930430 ℝ E).det ^ 2 • (L.jᵀ * (v930430 ℝ a)ᵀ * v930430 ℝ E) := by
          rw [mul_adjugate]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, sq]
      _ = _ := by rw [hc, Matrix.mul_assoc]
  · by_contra w059136
    have w279962 : v930430 ℝ y ≠ 0 := fun e => w059136 (by ext i k; simpa using congrFun (congrFun e i) k)
    have p := w060289 hQ hy.1 w279962
    have e : (((y * w737465 E y).trace : ℤ) : ℝ) = w731930 (v930430 ℝ E) (v930430 ℝ y) (v930430 ℝ y) := by
      rw [w422765, w099627, w146263]
      simp only [w731930, Matrix.mul_smul, trace_smul, smul_eq_mul, Matrix.mul_assoc]
    rw [h0 _ (w197341 hinv hy), Int.cast_zero] at e
    rw [← e] at p
    exact lt_irrefl _ p
