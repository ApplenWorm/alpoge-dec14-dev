module
public import P.M84517

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

private lemma w792304 {X Y : Matrix (Fin g) (Fin g) ℂ}
    (h : ∀ j, X *ᵥ Pi.single j 1 = Y *ᵥ Pi.single j 1) : X = Y := by
  ext i j
  have := congrFun (h j) i
  simpa [mulVec_single_one] using this

private lemma w674714 {X Y : Matrix (Fin g) (Fin g) ℤ}
    (h : X.map (Int.cast : ℤ → ℂ) = Y.map Int.cast) : X = Y :=
  Matrix.map_injective Int.cast_injective h

private lemma v146168 (X Y : Matrix (Fin g) (Fin g) ℤ) :
    (X * Y).map (Int.cast : ℤ → ℂ) = X.map Int.cast * Y.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom ℂ)

private lemma v367423 (X Y : Matrix (Fin g) (Fin g) ℤ) :
    (X - Y).map (Int.cast : ℤ → ℂ) = X.map Int.cast - Y.map Int.cast := by
  ext; simp

private lemma v719688 : (1 : Matrix (Fin g) (Fin g) ℤ).map (Int.cast : ℤ → ℂ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [one_apply, h]

private lemma w606578 (τ τ' R B : Matrix (Fin g) (Fin g) ℂ)
    (P Q S T : Matrix (Fin g) (Fin g) ℤ) (hτ : τ.IsSymm) (hτ' : τ'.IsSymm) (hB : B.IsSymm)
    (hBS : B = -(Rᵀ * S.map (Int.cast : ℤ → ℂ)))
    (w638418 : B * τ = 1 - Rᵀ * P.map (Int.cast : ℤ → ℂ))
    (w536646 : R * τ = τ' * P.map (Int.cast : ℤ → ℂ) + Q.map (Int.cast : ℤ → ℂ))
    (hR : R = τ' * S.map (Int.cast : ℤ → ℂ) + T.map (Int.cast : ℤ → ℂ)) :
    fromBlocks T (-Q) (-S) P ∈ symplecticGroup (Fin g) ℤ ∧
      τ' = w004090 (fromBlocks T (-Q) (-S) P) τ := by
  set w719490 := P.map (Int.cast : ℤ → ℂ) with hPc
  set w993658 := Q.map (Int.cast : ℤ → ℂ) with w894379
  set Sc := S.map (Int.cast : ℤ → ℂ) with hSc
  set w268332 := T.map (Int.cast : ℤ → ℂ) with w236722
  have w307251 : Rᵀ = Scᵀ * τ' + w268332ᵀ := by rw [hR, transpose_add, transpose_mul, hτ'.eq]
  have e1 : Rᵀ * Sc = Scᵀ * R := by
    have h := congrArg transpose hBS
    rw [hB.eq, transpose_neg, transpose_mul, transpose_transpose, hBS] at h
    exact neg_inj.mp h
  have h1 : w268332ᵀ * Sc = Scᵀ * w268332 := by
    rw [w307251, hR, add_mul, mul_add, Matrix.mul_assoc] at e1
    exact add_left_cancel e1
  have h2 : Rᵀ * (w719490 - Sc * τ) = 1 := by
    rw [hBS, neg_mul, neg_eq_iff_eq_neg, neg_sub] at w638418
    rw [mul_sub, ← Matrix.mul_assoc, w638418, sub_sub_cancel]
  have h3 : τ' * (w719490 - Sc * τ) = w268332 * τ - w993658 := by
    rw [mul_sub, ← Matrix.mul_assoc, eq_sub_of_add_eq w536646.symm, eq_sub_of_add_eq hR.symm, sub_mul]
    abel
  have h4 : w268332ᵀ * w719490 - Scᵀ * w993658 = 1 := by
    calc w268332ᵀ * w719490 - Scᵀ * w993658 = Scᵀ * (w268332 * τ - w993658) + w268332ᵀ * (w719490 - Sc * τ) := by
          rw [mul_sub, mul_sub, ← Matrix.mul_assoc w268332ᵀ Sc τ, h1, ← Matrix.mul_assoc]
          abel
      _ = Rᵀ * (w719490 - Sc * τ) := by rw [← h3, w307251, add_mul, Matrix.mul_assoc]
      _ = 1 := h2
  have w110434 : w719490ᵀ * w268332 - w993658ᵀ * Sc = 1 := by
    have := congrArg transpose h4
    rwa [transpose_sub, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose,
      transpose_one] at this
  have hsym : (w719490 - Sc * τ)ᵀ * (w268332 * τ - w993658) = (w268332 * τ - w993658)ᵀ * (w719490 - Sc * τ) := by
    rw [← h3, transpose_mul, hτ'.eq, Matrix.mul_assoc]
  have w354342 : (w719490 - Sc * τ)ᵀ * (w268332 * τ - w993658) - (w268332 * τ - w993658)ᵀ * (w719490 - Sc * τ) =
      (w993658ᵀ * w719490 - w719490ᵀ * w993658) + (w719490ᵀ * w268332 - w993658ᵀ * Sc - 1) * τ - τ * (w268332ᵀ * w719490 - Scᵀ * w993658 - 1) -
        τ * (Scᵀ * w268332 - w268332ᵀ * Sc) * τ := by
    rw [transpose_sub, transpose_sub, transpose_mul, transpose_mul, hτ.eq]
    noncomm_ring
  rw [hsym, h4, w110434, h1] at w354342
  simp only [sub_self, zero_mul, mul_zero, add_zero, sub_zero] at w354342
  rw [eq_comm, sub_eq_zero] at w354342
  have w617143 : Tᵀ * S = Sᵀ * T := w674714 (by
    rw [v146168, v146168, transpose_map, transpose_map]; exact h1)
  have w574720 : Tᵀ * P - Sᵀ * Q = 1 := w674714 (by
    rw [v367423, v146168, v146168, transpose_map, transpose_map, v719688]; exact h4)
  have w251368 : Qᵀ * P = Pᵀ * Q := w674714 (by
    rw [v146168, v146168, transpose_map, transpose_map]; exact w354342)
  refine ⟨SymplecticGroup.fromBlocks_mem_iff.2 ⟨?_, ?_, ?_⟩, ?_⟩
  · simp [transpose_neg, w617143]
  · simp [transpose_neg, w251368]
  · simpa [transpose_neg] using w574720
  · have hXR : (w719490 - Sc * τ) * Rᵀ = 1 := mul_eq_one_comm.mp h2
    simp only [w004090, w105714, fromBlocks_map, toBlocks_fromBlocks₁₁,
      toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
    have hn : ∀ X : Matrix (Fin g) (Fin g) ℤ, (-X).map (Int.cast : ℤ → ℂ) = -X.map Int.cast := by
      intro X; ext; simp
    rw [hn, hn, neg_mul, neg_add_eq_sub, ← hPc, ← hSc, ← w894379, ← w236722, ← sub_eq_add_neg,
      inv_eq_right_inv hXR, ← h3, Matrix.mul_assoc, hXR, mul_one]

private lemma w205226 (p r : Fin g → ℤ) :
    (fun j => (((p + r) j : ℤ) : ℂ)) = (fun j => (p j : ℂ)) + fun j => (r j : ℂ) := by
  ext; simp

private lemma w020750 (k : ℤ) (p : Fin g → ℤ) :
    (fun j => (((k • p) j : ℤ) : ℂ)) = (k : ℂ) • fun j => (p j : ℂ) := by
  ext; simp

private lemma w237283 (p r : Fin g → ℤ) :
    (fun j => (((p - r) j : ℤ) : ℂ)) = (fun j => (p j : ℂ)) - fun j => (r j : ℂ) := by
  ext; simp

private lemma w771872 (j : Fin g) :
    (fun i => (((Pi.single j (1 : ℤ) : Fin g → ℤ) i : ℤ) : ℂ)) = Pi.single j 1 := by
  ext i; by_cases h : i = j <;> simp [h]

private lemma w394095 : (fun j => (((0 : Fin g → ℤ) j : ℤ) : ℂ)) = 0 := by
  ext; simp

private lemma w867205 (τ : Matrix (Fin g) (Fin g) ℂ) : w778996 τ 0 0 = 0 := by
  rw [w778996, w394095, mulVec_zero, add_zero]

private lemma w078145 (τ : Matrix (Fin g) (Fin g) ℂ) (p q r s : Fin g → ℤ) :
    w778996 τ (p + r) (q + s) = w778996 τ p q + w778996 τ r s := by
  simp only [w778996, w205226, mulVec_add]
  abel

private lemma w632875 (τ : Matrix (Fin g) (Fin g) ℂ) (p q r s : Fin g → ℤ) :
    w778996 τ (p - r) (q - s) = w778996 τ p q - w778996 τ r s := by
  simp only [w778996, w237283, mulVec_sub]
  abel

private lemma w013425 (τ : Matrix (Fin g) (Fin g) ℂ) (k : ℤ) (p q : Fin g → ℤ) :
    w778996 τ (k • p) (k • q) = (k : ℂ) • w778996 τ p q := by
  simp only [w778996, w020750, mulVec_smul, smul_add]

private lemma w516731 {N M : ℕ} (hM : 0 < M) (τ τ' R : Matrix (Fin g) (Fin g) ℂ)
    (b : Fin g → ℂ)
    (w537724 : ∀ p q, ∃ p' q' : Fin g → ℤ,
      R *ᵥ w030968 τ M p q + b = w030968 τ' M p q + (N : ℂ) • w778996 τ' p' q')
    (p q : Fin g → ℤ) : ∃ p'' q'' : Fin g → ℤ, R *ᵥ w778996 τ p q =
      w778996 τ' (p + ((M : ℤ) * N) • p'') (q + ((M : ℤ) * N) • q'') := by
  obtain ⟨p0, q0, h0⟩ := w537724 0 0
  have hb : b = (N : ℂ) • w778996 τ' p0 q0 := by
    rwa [w030968, w030968, w867205, w867205, smul_zero, mulVec_zero,
      zero_add, zero_add] at h0
  obtain ⟨p', q', h⟩ := w537724 p q
  refine ⟨p' - p0, q' - q0, ?_⟩
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [w030968, mulVec_smul, hb] at h
  have h' : (M : ℂ)⁻¹ • (R *ᵥ w778996 τ p q) = (M : ℂ)⁻¹ • w778996 τ' p q +
      (N : ℂ) • (w778996 τ' p' q' - w778996 τ' p0 q0) := by
    rw [eq_sub_of_add_eq h, smul_sub]
    abel
  have h'' := congrArg (fun v => (M : ℂ) • v) h'
  simp only [smul_add, smul_smul, mul_inv_cancel₀ hM', one_smul] at h''
  rw [h'', w078145, w013425, w632875]
  push_cast
  rfl

private def w613269 (v : Fin g → Fin g → ℤ) : Matrix (Fin g) (Fin g) ℤ :=
  Matrix.of fun i j => v j i

private lemma w674520 (v : Fin g → Fin g → ℤ) (j : Fin g) :
    (w613269 v).map (Int.cast : ℤ → ℂ) *ᵥ Pi.single j 1 = fun i => (v j i : ℂ) := by
  ext i; simp [w613269]

private lemma w063867 {N M : ℕ} (hM : 0 < M)
    (τ τ' R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ)
    (w537724 : ∀ p q, ∃ p' q' : Fin g → ℤ,
      R *ᵥ w030968 τ M p q + b = w030968 τ' M p q + (N : ℂ) • w778996 τ' p' q') :
    ∃ P Q S T : Matrix (Fin g) (Fin g) ℤ, w823174 (M * N) (fromBlocks T (-Q) (-S) P) ∧
      R * τ = τ' * P.map (Int.cast : ℤ → ℂ) + Q.map (Int.cast : ℤ → ℂ) ∧
      R = τ' * S.map (Int.cast : ℤ → ℂ) + T.map (Int.cast : ℤ → ℂ) := by
  choose w548667 w733864 hf using w516731 hM τ τ' R b w537724
  set k : ℤ := (M : ℤ) * N with hk
  refine ⟨w613269 fun j => Pi.single j 1 + k • w548667 (Pi.single j 1) 0,
    w613269 fun j => 0 + k • w733864 (Pi.single j 1) 0,
    w613269 fun j => 0 + k • w548667 0 (Pi.single j 1),
    w613269 fun j => Pi.single j 1 + k • w733864 0 (Pi.single j 1), ?_, ?_, ?_⟩
  · have hdvd : ((M * N : ℕ) : ℤ) = k := by rw [hk]; push_cast; rfl
    intro i j
    rw [hdvd]
    rcases i with i | i <;> rcases j with j | j <;> by_cases h : i = j <;>
      simp [h, w613269, Pi.single_apply,     one_apply, fromBlocks, Matrix.sub_apply]
  · refine w792304 fun j => ?_
    rw [← mulVec_mulVec, add_mulVec, ← mulVec_mulVec, w674520,
      w674520]
    have := hf (Pi.single j 1) 0
    unfold w778996 at this
    rw [w771872, w394095, add_zero] at this
    exact this
  · refine w792304 fun j => ?_
    rw [add_mulVec, ← mulVec_mulVec, w674520, w674520]
    have := hf 0 (Pi.single j 1)
    unfold w778996 at this
    rw [w771872, w394095, mulVec_zero, zero_add] at this
    exact this

private lemma w772419 (X : Matrix (Fin g) (Fin g) ℤ) (j : Fin g) :
    X.map (Int.cast : ℤ → ℂ) *ᵥ Pi.single j 1 = fun i => (X i j : ℂ) := by
  ext i; simp

private lemma w951794 (hq : w940065) {N : ℕ} (hN : N ≠ 0)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : τ.IsSymm) (z : Fin g → ℂ) (p q : Fin g → ℤ)
    (c : w935068 g N) :
    w304546 N τ (z + (N : ℂ) • w778996 τ p q) c =
      exp (-(Real.pi * I * ((N : ℂ) ^ 2 * ((fun j => (p j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (p j : ℂ)))) -
        2 * Real.pi * I * ((N : ℂ) * ((fun j => (p j : ℂ)) ⬝ᵥ z))) * w304546 N τ z c := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have h := hq g N τ z ((N : ℤ) • p) ((N : ℤ) • q) c hτ
  rw [w013425, Int.cast_natCast, w020750, w020750, Int.cast_natCast] at h
  rw [h]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(∑ j, p j * ((c.2 j : ℕ) : ℤ)) + ∑ j, ((c.1 j : ℕ) : ℤ) * q j, ?_⟩
  have w593734 : ((N : ℂ) • fun j => (p j : ℂ)) ⬝ᵥ (fun j => z j + ((c.2 j : ℕ) : ℂ) / N) =
      (N : ℂ) * ((fun j => (p j : ℂ)) ⬝ᵥ z) + ((∑ j, p j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have w362322 : (fun j => ((c.1 j : ℕ) : ℂ) / N) ⬝ᵥ ((N : ℂ) • fun j => (q j : ℂ)) =
      ((∑ j, ((c.1 j : ℕ) : ℤ) * q j : ℤ) : ℂ) := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [w593734, w362322, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  push_cast
  ring

private lemma w692157 {a C : ℂ} (h : ∀ t : ℂ, exp (t * a + C) = 1) : a = 0 := by
  by_contra ha
  have h0 := h 0
  have h1 := h (Real.pi * I / a)
  rw [zero_mul, zero_add] at h0
  rw [exp_add, h0, mul_one, div_mul_cancel₀ _ ha, exp_pi_mul_I] at h1
  norm_num at h1

private lemma w980953 (hq : w940065) (hnz : w252866) {N : ℕ}
    (hN : 0 < N) (hN2 : 2 ∣ N) {τ τ' R A : Matrix (Fin g) (Fin g) ℂ} {b l : Fin g → ℂ} {c0 : ℂ}
    (hτ : w137641 τ) (hτ' : w137641 τ')
    (hF : ∀ z, w352600 N τ' (R *ᵥ z + b) =
      exp (z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c0) • w352600 N τ z)
    (p q p' q' : Fin g → ℤ) (hl : R *ᵥ w778996 τ p q = w778996 τ' p' q') :
    ((2 * Real.pi * I)⁻¹ • (A + Aᵀ)) *ᵥ w778996 τ p q =
      (fun j => (p j : ℂ)) - Rᵀ *ᵥ fun j => (p' j : ℂ) := by
  have w595136 : N ≠ 0 := hN.ne'
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast w595136
  set pc : Fin g → ℂ := fun j => (p j : ℂ) with hpc
  set w448243 : Fin g → ℂ := fun j => (p' j : ℂ) with w194003
  set lam : Fin g → ℂ := (N : ℂ) • w778996 τ p q with w605702
  let F : (Fin g → ℂ) → ℂ := fun z => z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c0
  let E : (Fin g → ℂ) → ℂ := fun z =>
    -(Real.pi * I * ((N : ℂ) ^ 2 * (pc ⬝ᵥ τ *ᵥ pc))) - 2 * Real.pi * I * ((N : ℂ) * (pc ⬝ᵥ z))
  let E' : (Fin g → ℂ) → ℂ := fun w =>
    -(Real.pi * I * ((N : ℂ) ^ 2 * (w448243 ⬝ᵥ τ' *ᵥ w448243))) - 2 * Real.pi * I * ((N : ℂ) * (w448243 ⬝ᵥ w))
  have w586911 : ∀ z, exp (F (z + lam) + E z - (E' (R *ᵥ z + b) + F z)) = 1 := by
    intro z
    obtain ⟨c, hc⟩ := Function.ne_iff.mp (hnz g N τ z hN hN2 hτ)
    have e1 := congrFun (hF (z + lam)) c
    have e2 := congrFun (hF z) c
    have w428503 : R *ᵥ (z + lam) + b = (R *ᵥ z + b) + (N : ℂ) • w778996 τ' p' q' := by
      rw [mulVec_add, w605702, mulVec_smul, hl]
      abel
    simp only [w352600, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e1 e2 hc
    rw [w428503, w951794 hq w595136 τ' hτ'.1, e2, w605702, w951794 hq w595136 τ hτ.1] at e1
    have key : exp (F (z + lam)) * exp (E z) = exp (E' (R *ᵥ z + b)) * exp (F z) := by
      apply mul_right_cancel₀ hc
      simp only [F, E, E', w605702, hpc, w194003]
      linear_combination (-1 : ℂ) * e1
    rw [exp_sub, div_eq_one_iff_eq (exp_ne_zero _), exp_add (F (z + lam)) (E z),
      exp_add (E' (R *ᵥ z + b)) (F z), key]
  have w651658 : ∀ (v : Fin g → ℂ) (t : ℂ),
      F (t • v + lam) + E (t • v) - (E' (R *ᵥ (t • v) + b) + F (t • v)) =
        t * (v ⬝ᵥ A *ᵥ lam + lam ⬝ᵥ A *ᵥ v - 2 * Real.pi * I * N * (pc ⬝ᵥ v) +
          2 * Real.pi * I * N * (w448243 ⬝ᵥ R *ᵥ v)) +
        (F lam + E 0 - (E' (R *ᵥ 0 + b) + F 0)) := by
    intro v t
    simp only [F, E, E', mulVec_add, mulVec_smul, mulVec_zero, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, dotProduct_zero, zero_add]
    ring
  have hW : ∀ v : Fin g → ℂ, v ⬝ᵥ ((A + Aᵀ) *ᵥ lam - (2 * Real.pi * I * N : ℂ) • pc +
      (2 * Real.pi * I * N : ℂ) • (Rᵀ *ᵥ w448243)) = 0 := by
    intro v
    have h := w692157 fun t => by rw [← w651658 v t]; exact w586911 (t • v)
    rw [← h, dotProduct_add, dotProduct_sub, add_mulVec, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, mulVec_transpose, mulVec_transpose,
      dotProduct_comm v (lam ᵥ* A), ← dotProduct_mulVec, dotProduct_comm v (w448243 ᵥ* R),
      ← dotProduct_mulVec, dotProduct_comm v pc]
  have w547309 : (A + Aᵀ) *ᵥ lam - (2 * Real.pi * I * N : ℂ) • pc +
      (2 * Real.pi * I * N : ℂ) • (Rᵀ *ᵥ w448243) = 0 := by
    funext j
    simpa using hW (Pi.single j 1)
  rw [w605702, mulVec_smul] at w547309
  rw [smul_mulVec]
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  funext j
  have h := congrFun w547309 j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h ⊢
  have hX : ((A + Aᵀ) *ᵥ w778996 τ p q) j =
      2 * Real.pi * I * (pc j - (Rᵀ *ᵥ w448243) j) := by
    apply mul_left_cancel₀ hN'
    linear_combination h
  rw [hX]
  field_simp

theorem w178087 : w972006 := by
  intro hq hnz hfac g M τ τ' R b hM _ hτ hτ' w031074 w537724
  obtain ⟨A, l, c0, hF⟩ := hfac g τ τ' R b hτ hτ' w031074
  obtain ⟨P, Q, S, T, hcong, w536646, hR⟩ := w063867 hM τ τ' R b w537724
  set B : Matrix (Fin g) (Fin g) ℂ := (2 * Real.pi * I)⁻¹ • (A + Aᵀ) with w332491
  have w010466 : B.IsSymm := by
    rw [IsSymm, w332491, transpose_smul, transpose_add, transpose_transpose, add_comm]
  have w745081 := w980953 hq hnz two_pos (dvd_refl 2) hτ hτ' hF
  have w479372 : ∀ j, w778996 τ (Pi.single j 1) 0 = τ *ᵥ Pi.single j 1 := by
    intro j; rw [w778996, w771872, w394095, add_zero]
  have w445367 : ∀ j, w778996 τ 0 (Pi.single j 1) = Pi.single j 1 := by
    intro j; rw [w778996, w771872, w394095, mulVec_zero, zero_add]
  have w638418 : B * τ = 1 - Rᵀ * P.map (Int.cast : ℤ → ℂ) := by
    refine w792304 fun j => ?_
    have h := w745081 (Pi.single j 1) 0 (fun i => P i j) (fun i => Q i j) (by
      rw [w479372, mulVec_mulVec, w536646, add_mulVec, ← mulVec_mulVec, w772419,
        w772419]
      rfl)
    rw [w479372, mulVec_mulVec, w771872] at h
    rw [h, sub_mulVec, one_mulVec, ← mulVec_mulVec, w772419]
  have hBS : B = -(Rᵀ * S.map (Int.cast : ℤ → ℂ)) := by
    refine w792304 fun j => ?_
    have h := w745081 0 (Pi.single j 1) (fun i => S i j) (fun i => T i j) (by
      rw [w445367, hR, add_mulVec, ← mulVec_mulVec, w772419, w772419]
      rfl)
    rw [w445367, w394095, zero_sub] at h
    rw [h, neg_mulVec, ← mulVec_mulVec, w772419]
  obtain ⟨w250883, hact⟩ :=
    w606578 τ τ' R B P Q S T hτ.1 hτ'.1 w010466 hBS w638418 w536646 hR
  exact ⟨_, w250883, hcong, hact⟩

end w439130.w611278


