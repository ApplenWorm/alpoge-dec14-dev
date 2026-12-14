module
public import P.M84517
import P.M84769
import P.M23634
import P.M07088
import P.M11308
import P.M89654
import P.M91283
import P.M13012
import P.M91067
import P.M75147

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
      τ' = w004090 (fromBlocks T (-Q) (-S) P) τ ∧
      Rᵀ * (P.map (Int.cast : ℤ → ℂ) - S.map (Int.cast : ℤ → ℂ) * τ) = 1 := by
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
  refine ⟨SymplecticGroup.fromBlocks_mem_iff.2 ⟨?_, ?_, ?_⟩, ?_, h2⟩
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

private lemma w771872 (j : Fin g) :
    (fun i => (((Pi.single j (1 : ℤ) : Fin g → ℤ) i : ℤ) : ℂ)) = Pi.single j 1 := by
  ext i; by_cases h : i = j <;> simp [h]

private lemma w394095 : (fun j => (((0 : Fin g → ℤ) j : ℤ) : ℂ)) = 0 := by
  ext; simp

private lemma w078145 (τ : Matrix (Fin g) (Fin g) ℂ) (p q r s : Fin g → ℤ) :
    w778996 τ (p + r) (q + s) = w778996 τ p q + w778996 τ r s := by
  simp only [w778996, w205226, mulVec_add]
  abel

private lemma w013425 (τ : Matrix (Fin g) (Fin g) ℂ) (k : ℤ) (p q : Fin g → ℤ) :
    w778996 τ (k • p) (k • q) = (k : ℂ) • w778996 τ p q := by
  simp only [w778996, w020750, mulVec_smul, smul_add]

private def w613269 (v : Fin g → Fin g → ℤ) : Matrix (Fin g) (Fin g) ℤ :=
  Matrix.of fun i j => v j i

private lemma w674520 (v : Fin g → Fin g → ℤ) (j : Fin g) :
    (w613269 v).map (Int.cast : ℤ → ℂ) *ᵥ Pi.single j 1 = fun i => (v j i : ℂ) := by
  ext i; simp [w613269]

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
    (w128625 : 0 < N) (hN2 : 2 ∣ N) {τ τ' R A : Matrix (Fin g) (Fin g) ℂ} {b l : Fin g → ℂ} {c0 : ℂ}
    (hτ : w137641 τ) (hτ' : w137641 τ')
    (hF : ∀ z, w352600 N τ' (R *ᵥ z + b) =
      exp (z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c0) • w352600 N τ z)
    (p q p' q' : Fin g → ℤ) (hl : R *ᵥ w778996 τ p q = w778996 τ' p' q') :
    ((2 * Real.pi * I)⁻¹ • (A + Aᵀ)) *ᵥ w778996 τ p q =
      (fun j => (p j : ℂ)) - Rᵀ *ᵥ fun j => (p' j : ℂ) := by
  have w595136 : N ≠ 0 := by omega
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
    obtain ⟨c, hc⟩ := Function.ne_iff.mp (hnz g N τ z w128625 hN2 hτ)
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

private lemma w294203 (U V W : ℂ) : exp (U - V + W) = exp U * exp (W - V) := by
  rw [← exp_add]
  ring_nf

private lemma w193586 (hInj : w680413) {M : ℕ} (w646646 : 0 < M)
    (hM2 : 2 ∣ M)
    {τ τ' R : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) (hτ' : w137641 τ')
    (w031074 : ∀ z, w807951 M τ τ' z (R *ᵥ z)) (p q : Fin g → ℤ) :
    ∃ p'' q'' : Fin g → ℤ, R *ᵥ w778996 τ p q =
      w778996 τ' (p + (M : ℤ) • p'') (q + (M : ℤ) • q'') := by
  obtain ⟨κ, hκ, w347896⟩ := w031074 (w778996 τ p q)
  obtain ⟨w568087, w546330, w782940⟩ := w031074 0
  set pc : Fin g → ℂ := fun j => (p j : ℂ) with hpc
  have key : w807951 M τ' τ' (w778996 τ' p q) (R *ᵥ w778996 τ p q) := by
    refine ⟨κ * exp (-(Real.pi * I * (pc ⬝ᵥ τ *ᵥ pc))) /
      (w568087 * exp (-(Real.pi * I * (pc ⬝ᵥ τ' *ᵥ pc)))),
      div_ne_zero (mul_ne_zero hκ (exp_ne_zero _)) (mul_ne_zero w546330 (exp_ne_zero _)), ?_⟩
    funext c
    have e1 := congrFun w347896 c
    have e0 := congrFun w782940 c
    have w087246 := w925158 g M τ 0 p q c hτ.1
    have w105579 := w925158 g M τ' 0 p q c hτ'.1
    simp only [w352600, Pi.smul_apply, smul_eq_mul, mulVec_zero, zero_add]
      at e1 e0 w087246 w105579 ⊢
    rw [w294203] at w087246 w105579
    rw [e1, w087246, w105579, e0, hpc]
    field_simp
  obtain ⟨p'', q'', he⟩ := hInj g M τ' _ _ w646646 hM2 hτ' key
  refine ⟨p'', q'', ?_⟩
  rw [he, w078145, w013425]
  push_cast
  rfl

private lemma w216500 (hInj : w680413) {M : ℕ}
    (w646646 : 0 < M) (hM2 : 2 ∣ M)
    {τ τ' R : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) (hτ' : w137641 τ')
    (w031074 : ∀ z, w807951 M τ τ' z (R *ᵥ z)) :
    ∃ P Q S T : Matrix (Fin g) (Fin g) ℤ, w823174 M (fromBlocks T (-Q) (-S) P) ∧
      R * τ = τ' * P.map (Int.cast : ℤ → ℂ) + Q.map (Int.cast : ℤ → ℂ) ∧
      R = τ' * S.map (Int.cast : ℤ → ℂ) + T.map (Int.cast : ℤ → ℂ) := by
  choose w548667 w733864 hf using w193586 hInj w646646 hM2 hτ hτ' w031074
  refine ⟨w613269 fun j => Pi.single j 1 + (M : ℤ) • w548667 (Pi.single j 1) 0,
    w613269 fun j => 0 + (M : ℤ) • w733864 (Pi.single j 1) 0,
    w613269 fun j => 0 + (M : ℤ) • w548667 0 (Pi.single j 1),
    w613269 fun j => Pi.single j 1 + (M : ℤ) • w733864 0 (Pi.single j 1), ?_, ?_, ?_⟩
  · intro i j
    rcases i with i | i <;> rcases j with j | j <;> by_cases h : i = j <;>
      simp [h, w613269, Pi.single_apply, one_apply, fromBlocks, Matrix.sub_apply]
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

private lemma w396376 {M : ℕ} (hM : 3 ≤ M)
    {γ γ' : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    (hγ' : γ' ∈ symplecticGroup (Fin g) ℤ) (hc : w823174 M γ) (hc' : w823174 M γ')
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) (he : w004090 γ' τ = w004090 γ τ) :
    γ' = γ := by
  let G : symplecticGroup (Fin g) ℤ := ⟨γ, hγ⟩
  set w452882 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := ((G⁻¹ : symplecticGroup (Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) with w498175
  have w419380 : w452882 ∈ symplecticGroup (Fin g) ℤ := (G⁻¹).2
  have hl : w452882 * γ = 1 := by
    have := congrArg Subtype.val (inv_mul_cancel G)
    rwa [Submonoid.coe_mul, Submonoid.coe_one] at this
  have hr : γ * w452882 = 1 := by
    have := congrArg Subtype.val (mul_inv_cancel G)
    rwa [Submonoid.coe_mul, Submonoid.coe_one] at this
  set δ := w452882 * γ' with hδ
  have w006139 : δ ∈ symplecticGroup (Fin g) ℤ := Submonoid.mul_mem _ w419380 hγ'
  have hfix : w004090 δ τ = τ := by
    have w730058 : w137641 (w004090 δ τ) := (w893077 g δ τ w006139 hτ).2
    have h1 : w004090 γ (w004090 δ τ) = w004090 γ τ := by
      rw [← (w543235 g γ δ τ hγ w006139 hτ).1, hδ, ← Matrix.mul_assoc, hr,
        Matrix.one_mul, he]
    have h2 := congrArg (w004090 w452882) h1
    rw [← (w543235 g w452882 γ _ w419380 hγ w730058).1,
      ← (w543235 g w452882 γ τ w419380 hγ hτ).1, hl, w262558,
      w262558] at h2
    exact h2
  obtain ⟨k, hk, w462571⟩ := w051202 g δ τ w006139 hτ hfix
  have w943137 : w823174 M δ := by
    intro i j
    have hsub : δ - 1 = w452882 * ((γ' - 1) - (γ - 1)) := by
      rw [hδ, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub, hl, Matrix.mul_one]
      abel
    rw [hsub, Matrix.mul_apply]
    exact Finset.dvd_sum fun l _ => Dvd.dvd.mul_left (by
      rw [Matrix.sub_apply]; exact dvd_sub (hc' l j) (hc l j)) _
  have h1 := w208043 (Fin g ⊕ Fin g) δ M k hM hk w462571 w943137
  calc γ' = γ * δ := by rw [hδ, ← Matrix.mul_assoc, hr, Matrix.one_mul]
    _ = γ := by rw [h1, Matrix.mul_one]

private def w499429 (N : ℕ) (p : Fin g → ℤ) : Fin g → ℂ :=
  fun j => (((N : ℤ) * p j : ℤ) : ℂ)

private def w670513 (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (p : Fin g → ℤ)
    (z : Fin g → ℂ) : ℂ :=
  -(Real.pi * I * (w499429 N p ⬝ᵥ τ *ᵥ w499429 N p)) -
    2 * Real.pi * I * (w499429 N p ⬝ᵥ z)

private lemma w111697 (hQ : w940065) {N : ℕ} (hN : N ≠ 0)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (z : Fin g → ℂ) (p q : Fin g → ℤ) :
    w352600 N τ (z + (N : ℂ) • w778996 τ p q) =
      exp (w670513 N τ p z) • w352600 N τ z := by
  funext c
  simp only [w352600, Pi.smul_apply, smul_eq_mul]
  rw [w951794 hQ hN τ hτ z p q c]
  have w573381 : w499429 N p = (N : ℂ) • fun j => (p j : ℂ) := by
    funext j; simp [w499429]
  simp only [w670513, w573381, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring_nf

private lemma w799062 (R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ) :
    Differentiable ℂ fun z : Fin g → ℂ => R *ᵥ z + b :=
  (LinearMap.toContinuousLinearMap (Matrix.mulVecLin R)).differentiable.add_const b

private lemma w113402 (hV : w252866) (hI : w680413)
    {N : ℕ} (w128625 : 0 < N) (hN2 : 2 ∣ N) {τ τ' R : Matrix (Fin g) (Fin g) ℂ} {b : Fin g → ℂ}
    (hτ : w137641 τ) (hτ' : w137641 τ') (w031074 : ∀ z, w807951 N τ τ' z (R *ᵥ z + b)) :
    ∃ (A : Matrix (Fin g) (Fin g) ℂ) (l : Fin g → ℂ) (c : ℂ), ∀ z,
      w352600 N τ' (R *ᵥ z + b) = exp (z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c) •
        w352600 N τ z := by
  have hD := w250189
  have hQ := w925158
  have hE := w606140
  have w595136 : N ≠ 0 := by omega
  choose κ w336326 hκ using w031074
  have hθ : ∀ z, w352600 N τ z ≠ 0 := fun z => hV g N τ z w128625 hN2 hτ
  have hcomp : ∀ z c, w304546 N τ z c ≠ 0 →
      κ z = w304546 N τ' (R *ᵥ z + b) c / w304546 N τ z c := by
    intro z c hc
    have h := congrFun (hκ z) c
    simp only [w352600, Pi.smul_apply, smul_eq_mul] at h
    rw [h, mul_div_cancel_right₀ _ hc]
  have hdiff : Differentiable ℂ κ := by
    intro z0
    obtain ⟨c, hc⟩ : ∃ c, w304546 N τ z0 c ≠ 0 := by
      by_contra h
      push Not at h
      exact hθ z0 (funext h)
    have w000881 : ∀ᶠ z in nhds z0, w304546 N τ z c ≠ 0 :=
      (hD g N τ c hτ z0).continuousAt.eventually_ne hc
    have hnum : DifferentiableAt ℂ (fun z => w304546 N τ' (R *ᵥ z + b) c) z0 :=
      ((hD g N τ' c hτ').comp (w799062 R b)) z0
    have hden : DifferentiableAt ℂ (fun z => w304546 N τ z c) z0 := hD g N τ c hτ z0
    refine (hnum.mul (hden.inv hc)).congr_of_eventuallyEq ?_
    filter_upwards [w000881] with z hz
    rw [hcomp z c hz, div_eq_mul_inv]
    rfl
  have hper : ∀ p q : Fin g → ℤ, ∃ (a : Fin g → ℂ) (c : ℂ), ∀ z,
      κ (z + (N : ℂ) • w778996 τ p q) = exp (a ⬝ᵥ z + c) * κ z := by
    intro p q
    have hshift : ∀ z,
        w352600 N τ' (R *ᵥ z + b + R *ᵥ ((N : ℂ) • w778996 τ p q)) =
        (κ (z + (N : ℂ) • w778996 τ p q) * exp (w670513 N τ p z) / κ z) •
          w352600 N τ' (R *ᵥ z + b) := by
      intro z
      have h1 : R *ᵥ z + b + R *ᵥ ((N : ℂ) • w778996 τ p q) =
          R *ᵥ (z + (N : ℂ) • w778996 τ p q) + b := by
        rw [mulVec_add]
        abel
      rw [h1, hκ, w111697 hQ w595136 hτ.1 z p q, hκ z, smul_smul, smul_smul]
      congr 1
      field_simp [w336326 z]
    obtain ⟨p', q', hpq⟩ := hI g N τ' (R *ᵥ 0 + b)
      (R *ᵥ 0 + b + R *ᵥ ((N : ℂ) • w778996 τ p q)) w128625 hN2 hτ'
      ⟨_, div_ne_zero (mul_ne_zero (w336326 _) (exp_ne_zero _)) (w336326 0), hshift 0⟩
    have w428503 : R *ᵥ ((N : ℂ) • w778996 τ p q) = (N : ℂ) • w778996 τ' p' q' :=
      add_left_cancel hpq
    refine ⟨(-(2 * Real.pi * I)) • (w499429 N p' ᵥ* R) +
        (2 * Real.pi * I) • w499429 N p,
      -(Real.pi * I * (w499429 N p' ⬝ᵥ τ' *ᵥ w499429 N p')) -
        2 * Real.pi * I * (w499429 N p' ⬝ᵥ b) +
        Real.pi * I * (w499429 N p ⬝ᵥ τ *ᵥ w499429 N p), fun z => ?_⟩
    have hz := hshift z
    rw [w428503, w111697 hQ w595136 hτ'.1] at hz
    have w890153 := smul_left_injective ℂ (hV g N τ' (R *ᵥ z + b) w128625 hN2 hτ') hz
    have w036682 : κ (z + (N : ℂ) • w778996 τ p q) =
        exp (w670513 N τ' p' (R *ᵥ z + b) - w670513 N τ p z) * κ z := by
      rw [exp_sub, w890153]
      field_simp [w336326 z, exp_ne_zero]
    rw [w036682]
    congr 2
    simp only [w670513, dotProduct_add, dotProduct_mulVec, add_dotProduct, smul_dotProduct,
      smul_eq_mul]
    ring
  obtain ⟨A, l, c, w138681⟩ := hE g N τ κ (by omega) hτ hdiff w336326 hper
  exact ⟨A, l, c, fun z => by rw [hκ z, w138681 z]⟩

private lemma w946285 (hInj : w680413)
    (hnz : w252866) {M : ℕ} (hM : 3 ≤ M) (hM2 : 2 ∣ M)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    (hcong : w823174 M γ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ)
    {A : Matrix (Fin g) (Fin g) ℂ} {h : (Fin g → ℂ) → ℂ}
    (hθ : ∀ z c, w304546 M (w004090 γ τ) (A *ᵥ z) c = h z * w304546 M τ z c) :
    A = (w105714 γ τ)⁻¹ᵀ := by
  have w646646 : 0 < M := by omega
  have hτ' : w137641 (w004090 γ τ) := (w893077 g γ τ hγ hτ).2
  have w031074 : ∀ z, w807951 M τ (w004090 γ τ) z (A *ᵥ z) := by
    intro z
    obtain ⟨c, hc⟩ := Function.ne_iff.mp (hnz g M (w004090 γ τ) (A *ᵥ z) w646646 hM2 hτ')
    have hz : h z ≠ 0 := by
      intro h0
      apply hc
      simp only [w352600, Pi.zero_apply]
      rw [hθ z c, h0, zero_mul]
    refine ⟨h z, hz, funext fun c => ?_⟩
    simp only [w352600, Pi.smul_apply, smul_eq_mul]
    exact hθ z c
  obtain ⟨w138673, l, c0, hF⟩ := w113402 hnz hInj w646646 hM2 (b := 0) hτ hτ'
    (by simpa only [add_zero] using w031074)
  obtain ⟨P, Q, S, T, w207108, w536646, hR⟩ := w216500 hInj w646646 hM2 hτ hτ' w031074
  set B : Matrix (Fin g) (Fin g) ℂ := (2 * Real.pi * I)⁻¹ • (w138673 + w138673ᵀ) with w332491
  have w010466 : B.IsSymm := by
    rw [IsSymm, w332491, transpose_smul, transpose_add, transpose_transpose, add_comm]
  have w745081 := w980953 w925158 hnz w646646 hM2 hτ hτ' hF
  have w479372 : ∀ j, w778996 τ (Pi.single j 1) 0 = τ *ᵥ Pi.single j 1 := by
    intro j; rw [w778996, w771872, w394095, add_zero]
  have w445367 : ∀ j, w778996 τ 0 (Pi.single j 1) = Pi.single j 1 := by
    intro j; rw [w778996, w771872, w394095, mulVec_zero, zero_add]
  have w638418 : B * τ = 1 - Aᵀ * P.map (Int.cast : ℤ → ℂ) := by
    refine w792304 fun j => ?_
    have h := w745081 (Pi.single j 1) 0 (fun i => P i j) (fun i => Q i j) (by
      rw [w479372, mulVec_mulVec, w536646, add_mulVec, ← mulVec_mulVec, w772419,
        w772419]
      rfl)
    rw [w479372, mulVec_mulVec, w771872] at h
    rw [h, sub_mulVec, one_mulVec, ← mulVec_mulVec, w772419]
  have hBS : B = -(Aᵀ * S.map (Int.cast : ℤ → ℂ)) := by
    refine w792304 fun j => ?_
    have h := w745081 0 (Pi.single j 1) (fun i => S i j) (fun i => T i j) (by
      rw [w445367, hR, add_mulVec, ← mulVec_mulVec, w772419, w772419]
      rfl)
    rw [w445367, w394095, zero_sub] at h
    rw [h, neg_mulVec, ← mulVec_mulVec, w772419]
  obtain ⟨w250883, hact, hinv⟩ :=
    w606578 τ (w004090 γ τ) A B P Q S T hτ.1 hτ'.1 w010466 hBS w638418 w536646 hR
  have heq := w396376 hM hγ w250883 hcong w207108 hτ hact.symm
  have hn : ∀ X : Matrix (Fin g) (Fin g) ℤ, (-X).map (Int.cast : ℤ → ℂ) = -X.map Int.cast := by
    intro X; ext; simp
  have hden : w105714 (fromBlocks T (-Q) (-S) P) τ =
      P.map (Int.cast : ℤ → ℂ) - S.map (Int.cast : ℤ → ℂ) * τ := by
    simp only [w105714, fromBlocks_map, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
    rw [hn, neg_mul, neg_add_eq_sub]
  have w552858 : Aᵀ = (w105714 γ τ)⁻¹ := by
    rw [← heq, hden]
    exact (inv_eq_left_inv hinv).symm
  rw [← w552858, transpose_transpose]

theorem w749765 : w218138 := by
  intro hInj hnz g
  refine ⟨6, by norm_num, fun M hM hK γ hγ hcong τ hτ A h hθ => ⟨?_, ?_⟩⟩
  · exact isUnit_iff_ne_zero.2 (w893077 g γ τ hγ hτ).1
  · have w911673 : 6 ≤ M := Nat.le_of_dvd hM hK
    exact w946285 hInj hnz (by omega)
      (dvd_trans (by norm_num : (2 : ℕ) ∣ 6) hK) hγ hcong hτ hθ

end w439130.w611278

