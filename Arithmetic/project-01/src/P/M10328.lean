import P.M63759

set_option autoImplicit false
noncomputable section
namespace w872523.P.w559070
open Matrix w581521.w418758
open scoped Kronecker

section
variable {ι μ ν R : Type} [CommRing R]
def w258593 (φ : w135023 → Matrix ι μ R) : Matrix (ι × w135023) μ R := of fun a c => φ a.2 a.1 c
theorem w349567 [Fintype μ] (φ : w135023 → Matrix ι μ R) (u : Matrix μ ν R) : w258593 φ * u = w258593 fun b => φ b * u := rfl
variable [Fintype ι]
theorem w335917 (x : Matrix ι ι R) (φ : w135023 → Matrix ι μ R) : x ⊗ₖ (1 : Matrix w135023 w135023 R) * w258593 φ = w258593 fun b => x * φ b := by
  ext a c; simp only [w258593, mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, of_apply, one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
theorem w353290 (φ : w135023 → Matrix ι μ R) (ψ : w135023 → Matrix ι ν R) : (w258593 φ)ᵀ * w258593 ψ = ∑ b, (φ b)ᵀ * ψ b := by
  ext a c; simp only [w258593, mul_apply, Fintype.sum_prod_type_right, transpose_apply, of_apply, Matrix.sum_apply]
variable [DecidableEq ι]
variable (ι) in
def v510590 (v : w135023 → R) : Matrix (ι × w135023) ι R := w258593 fun b => v b • 1
theorem w880885 (x : Matrix ι ι R) (v : w135023 → R) : x ⊗ₖ (1 : Matrix w135023 w135023 R) * v510590 ι v = v510590 ι v * x := by
  simp only [v510590, w335917, w349567, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
theorem w842269 (x : Matrix ι ι R) (v : w135023 → R) : (v510590 ι v)ᵀ * x ⊗ₖ (1 : Matrix w135023 w135023 R) = x * (v510590 ι v)ᵀ := by
  have := congrArg transpose (w880885 xᵀ v)
  rwa [transpose_mul, transpose_mul, w122443, transpose_transpose, transpose_one] at this
end

variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem w063323 (S S' : Matrix ι ι ℚ) (z : w914793 S) (h : Sᵀ = -S) (hi : S' * S = 1) :
    ∃ (G : ℕ) (Q : Matrix (ι × w135023) (Fin G ⊕ Fin G) ℚ) (Q' : Matrix (Fin G ⊕ Fin G) (ι × w135023) ℚ) (v w : w135023 → ℚ),
      Q * Q' = 1 ∧ Q' * Q = 1 ∧ Qᵀ * (S ⊗ₖ (1 : Matrix w135023 w135023 ℚ)) * Q = J (Fin G) ℚ ∧
      (∀ x : Matrix ι ι ℚ, w914793 x → w914793 (S * x * S') → w914793 (Q' * (x ⊗ₖ (1 : Matrix w135023 w135023 ℚ)) * Q)) ∧
      w914793 Q' ∧ w914793 (Q' * v510590 ι v) ∧ w914793 ((v510590 ι w)ᵀ * Q) ∧ (v510590 ι w)ᵀ * v510590 ι v = (1 : Matrix ι ι ℚ) := by
  obtain ⟨n, hn, w488112⟩ := w181856 S'
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 1 := ⟨n - 1, by omega⟩
  obtain ⟨p₁, p₂, q₁, q₂, ⟨w617143, w020316, w209388, w574720⟩, t1, t2, w823203, w748634, w874698, w673434, w105799, -, t9⟩ := w222408 s
  generalize ((s + 1 : ℕ) : ℚ) = n at w488112 w673434 w105799
  have hi' : S * S' = 1 := mul_eq_one_comm.1 hi
  have a2 : S'ᵀ * S = -1 := by
    rw [← neg_eq_iff_eq_neg, ← mul_neg, ← h, ← transpose_mul, hi', transpose_one]
  have a3 : S' * Sᵀ = -1 := by rw [h, mul_neg, hi]
  obtain ⟨P, hP⟩ : ∃ P, P = S' ⊗ₖ p₁ + (1 : Matrix ι ι ℚ) ⊗ₖ p₂ := ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P', P' = S ⊗ₖ q₁ + (1 : Matrix ι ι ℚ) ⊗ₖ q₂ := ⟨_, rfl⟩
  have d : ∀ x : Matrix ι ι ℚ, P' * (x ⊗ₖ (1 : Matrix w135023 w135023 ℚ)) * P = (S * x * S') ⊗ₖ q₁ + x ⊗ₖ p₂ := fun x => by
    simp only [hP, hP', add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul, t1, t2, w823203, w748634, kronecker_zero,
      add_zero, zero_add]
  have d1 : P' * P = 1 := by
    have := d 1
    rwa [one_kronecker_one, mul_one, mul_one, hi', ← kronecker_add, w874698, one_kronecker_one] at this
  have d2 : P * P' = 1 := mul_eq_one_comm.1 d1
  have e1 : Pᵀ * (S ⊗ₖ (1 : Matrix w135023 w135023 ℚ)) * P = (-1 * (n • S')) ⊗ₖ q₁ + (-1 : Matrix ι ι ℚ) ⊗ₖ (p₁ᵀ * p₂) +
      (1 : Matrix ι ι ℚ) ⊗ₖ (p₂ᵀ * p₁) + S ⊗ₖ (p₂ᵀ * p₂) := by
    simp only [hP, transpose_add, w122443, transpose_one, add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul, a2, hi', w673434,
      kronecker_smul, smul_kronecker, mul_smul_comm]
    abel
  have e2 : P' * (S' ⊗ₖ (1 : Matrix w135023 w135023 ℚ)) * P'ᵀ = Sᵀ ⊗ₖ (q₁ * q₁ᵀ) + (1 : Matrix ι ι ℚ) ⊗ₖ (q₁ * q₂ᵀ) +
      (-1 : Matrix ι ι ℚ) ⊗ₖ (q₂ * q₁ᵀ) + (n • S') ⊗ₖ p₂ := by
    simp only [hP', transpose_add, w122443, transpose_one, add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul, a3, hi', w105799,
      kronecker_smul, smul_kronecker]
    abel
  obtain ⟨G, R, R', r1, r2, w080042, w773159, w126696⟩ := w076649 (Pᵀ * (S ⊗ₖ (1 : Matrix w135023 w135023 ℚ)) * P)
    (P' * (S' ⊗ₖ (1 : Matrix w135023 w135023 ℚ)) * P'ᵀ)
    (by rw [e1]; exact ((((w469384.v480196.mul w488112).w595371 w209388).add (w469384.v480196.w595371 (w617143.v159054.mul w020316))).add
      (w469384.w595371 (w020316.v159054.mul w617143))).add (z.w595371 (w020316.v159054.mul w020316)))
    (by rw [e2]; exact (((z.v159054.w595371 (w209388.mul w209388.v159054)).add (w469384.w595371 (w209388.mul w574720.v159054))).add
      (w469384.v480196.w595371 (w574720.mul w209388.v159054))).add (w488112.w595371 w020316))
    (by
      have : (-S) ⊗ₖ (1 : Matrix w135023 w135023 ℚ) = -(S ⊗ₖ (1 : Matrix w135023 w135023 ℚ)) := by ext i j; simp
      rw [transpose_mul, transpose_mul, transpose_transpose, w122443, h, transpose_one, this, neg_mul, mul_neg, mul_assoc])
    (by
      rw [mul_assoc _ P'ᵀ, mul_assoc Pᵀ, ← mul_assoc P'ᵀ, ← transpose_mul, d2, transpose_one, one_mul, mul_assoc P',
        ← mul_assoc (S' ⊗ₖ _), ← mul_kronecker_mul, hi, mul_one, one_kronecker_one, one_mul, d1])
  have w277309 : w914793 (R' * P') := r2.mul (hP' ▸ (z.w595371 w209388).add (w469384.w595371 w574720))
  refine ⟨G, P * R, R' * P', fun b => p₂ b (.inr 0), q₂ (.inr 0), ?_, ?_, ?_, fun x x1 w838305 => ?_, w277309,
    w277309.mul fun a c => mul_mem (w020316 _ _) (w469384 _ _), ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, w080042, one_mul, d2]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc P', d1, Matrix.one_mul, w773159]
  · rw [← w126696, transpose_mul]; simp only [Matrix.mul_assoc]
  · have := (r2.mul ((w838305.w595371 w209388).add (x1.w595371 w020316))).mul r1
    rw [← d] at this; simpa only [Matrix.mul_assoc] using this
  · have e : (v510590 ι (q₂ (.inr 0)))ᵀ = ((1 : Matrix ι ι ℚ) ⊗ₖ q₂).submatrix (·, .inr 0) id := by
      ext a c; simp [v510590, w258593, one_apply, eq_comm]
    have f : (1 : Matrix ι ι ℚ) ⊗ₖ q₂ * P = (1 : Matrix ι ι ℚ) ⊗ₖ p₂ := by
      simp only [hP, mul_add, ← mul_kronecker_mul, w823203, w748634, kronecker_zero, zero_add, one_mul]
    rw [← Matrix.mul_assoc, e]
    exact ((f ▸ w469384.w595371 w020316 : w914793 ((1 : Matrix ι ι ℚ) ⊗ₖ q₂ * P)).w942729 (·, .inr 0) id).mul r1
  · rw [v510590, v510590, w353290]
    simp only [transpose_smul, transpose_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, ← Finset.sum_smul]
    rw [← w748634, mul_apply] at t9
    simp only [mul_comm (p₂ _ _), t9, one_smul]

section
variable {a b c d : Type} {D : ℕ} {n m : ℤ}
def V (D : ℕ) (n : ℤ) (A : Matrix a b ℚ) : Prop := w914793 ((D : ℚ) ^ n • A)
theorem v098781 {A : Matrix a b ℚ} : V D 0 A ↔ w914793 A := by rw [V, zpow_zero, one_smul]
theorem V.v121055 {A B : Matrix a b ℚ} (h : V D n A) (k : V D n B) : V D n (A - B) := by rw [V, smul_sub]; exact w914793.v121055 h k
theorem V.v159054 {A : Matrix a b ℚ} (h : V D n A) : V D n Aᵀ := w914793.v159054 h
theorem V.w942729 {A : Matrix a b ℚ} (h : V D n A) (e : c → a) (f : d → b) : V D n (A.submatrix e f) := w914793.w942729 h e f
theorem V.mul [Fintype b] (o : 0 < D) {A : Matrix a b ℚ} {B : Matrix b c ℚ} (h : V D n A) (k : V D m B) : V D (n + m) (A * B) := by
  have := w914793.mul h k
  rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← zpow_add₀ (Nat.cast_ne_zero.2 o.ne')] at this
theorem V.w174531 (o : 0 < D) {A : Matrix a b ℚ} (h : V D n A) (l : n ≤ 0) : w914793 A := by
  obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat l
  have := w914793.smul h (D ^ k)
  rwa [smul_smul, Nat.cast_pow, ← zpow_natCast, ← zpow_add₀ (Nat.cast_ne_zero.2 o.ne'), add_neg_cancel, zpow_zero, one_smul] at this
theorem w445935 [Fintype a] [Fintype b] (A : Matrix a b ℚ) : ∃ n > 0, ∀ D, n ∣ D → V D 1 A := by
  obtain ⟨n, o, z⟩ := w181856 A
  refine ⟨n, o, ?_⟩
  rintro _ ⟨k, rfl⟩
  have := z.smul k
  rwa [V, zpow_one, Nat.cast_mul, mul_comm, ← smul_smul]
theorem w325278 (o : 0 < D) {N : ℕ} (h : D ^ 3 ∣ N) {A B : Matrix a b ℤ} (k : ∀ i j, (N : ℤ) ∣ (A - B) i j) : V D (-3) (w622489 A - w622489 B) := fun i j => by
  obtain ⟨t, e⟩ := (Int.natCast_dvd_natCast.2 h).trans (k i j)
  refine ⟨t, ?_⟩
  have e' := congrArg (Int.cast : ℤ → ℚ) e
  have : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 o.ne'
  simp only [Matrix.sub_apply, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_pow, Int.cast_pow] at e'
  simp only [Matrix.smul_apply, Matrix.sub_apply, w622489, map_apply, e', smul_eq_mul, eq_intCast]
  field_simp
def v708981 (A : Matrix a b ℚ) : Matrix a b ℝ := A.map (Rat.cast : ℚ → ℝ)
theorem w203413 [Fintype b] (A : Matrix a b ℚ) (B : Matrix b c ℚ) : v708981 (A * B) = v708981 A * v708981 B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem w178345 [DecidableEq a] : v708981 (1 : Matrix a a ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem w173043 (v : w135023 → ℚ) : v708981 (v510590 ι v) = v510590 ι fun b => (v b : ℝ) := by
  ext i j; simp only [v708981, v510590, w258593, map_apply, of_apply, Matrix.smul_apply, one_apply, smul_eq_mul]; split_ifs <;> simp
end

theorem deep {μ : Type} [Fintype μ] {D : ℕ} (o : 0 < D) {S S' r r' : Matrix ι ι ℚ} {Φ : Matrix (ι × w135023) μ ℚ} {Ψ : Matrix μ (ι × w135023) ℚ} {U : Matrix μ μ ℚ} {k : ℤ}
    (i : S * S' = 1) (j : Φ * Ψ = 1) (w998085 : w914793 S) (w283547 : w914793 r) (w186062 : w914793 r') (vS : V D 1 S') (w072936 : V D 1 Ψ) (c1 : V D (-2) (Φ * U - r ⊗ₖ (1 : Matrix w135023 w135023 ℚ) * Φ))
    (c2 : V D (-3) (Uᵀ * (Φᵀ * S ⊗ₖ (1 : Matrix w135023 w135023 ℚ) * Φ) * U - k • (Φᵀ * S ⊗ₖ (1 : Matrix w135023 w135023 ℚ) * Φ))) (w915672 : V D (-3) (r * r' - 1)) :
    V D (-1) (Φ * U * Ψ - r ⊗ₖ (1 : Matrix w135023 w135023 ℚ)) ∧ w914793 (S * r * S') := by
  have y : V D (-1) (Φ * U * Ψ - r ⊗ₖ (1 : Matrix w135023 w135023 ℚ)) := by
    have := c1.mul o w072936
    rwa [Matrix.sub_mul, Matrix.mul_assoc _ Φ, j, Matrix.mul_one] at this
  have x : V D (-1) ((Φ * U * Ψ)ᵀ * S ⊗ₖ (1 : Matrix w135023 w135023 ℚ) * (Φ * U * Ψ) - k • S ⊗ₖ (1 : Matrix w135023 w135023 ℚ)) := by
    have : V D (-1) _ := (w072936.v159054.mul o c2).mul o w072936
    have e : Ψᵀ * (Φᵀ * S ⊗ₖ (1 : Matrix w135023 w135023 ℚ) * Φ) * Ψ = S ⊗ₖ (1 : Matrix w135023 w135023 ℚ) := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, j, Matrix.mul_one, ← Matrix.mul_assoc, ← transpose_mul, j, transpose_one, Matrix.one_mul]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, e] at this
    simpa only [transpose_mul, Matrix.mul_assoc] using this
  generalize Φ * U * Ψ = X at x y
  have w041377 := w283547.w595371 (w469384 (a := w135023))
  have w922789 : w914793 X := sub_add_cancel X _ ▸ (y.w174531 o (by omega)).add w041377
  have w694725 : V D 0 _ := v098781.2 (w998085.w595371 (w469384 (a := w135023)))
  have w := ((x.v121055 ((y.v159054.mul o w694725).mul o (v098781.2 w922789))).v121055 (((v098781.2 w041377.v159054).mul o w694725).mul o y)).w942729 (·, .inr 0) (·, .inr 0)
  have e : Xᵀ * S ⊗ₖ (1 : Matrix w135023 w135023 ℚ) * X - k • S ⊗ₖ (1 : Matrix w135023 w135023 ℚ) - (X - r ⊗ₖ 1)ᵀ * S ⊗ₖ (1 : Matrix w135023 w135023 ℚ) * X -
      (r ⊗ₖ (1 : Matrix w135023 w135023 ℚ))ᵀ * S ⊗ₖ (1 : Matrix w135023 w135023 ℚ) * (X - r ⊗ₖ 1) = (rᵀ * S * r) ⊗ₖ (1 : Matrix w135023 w135023 ℚ) - k • S ⊗ₖ (1 : Matrix w135023 w135023 ℚ) := by
    rw [show (rᵀ * S * r) ⊗ₖ (1 : Matrix w135023 w135023 ℚ) = (r ⊗ₖ (1 : Matrix w135023 w135023 ℚ))ᵀ * S ⊗ₖ (1 : Matrix w135023 w135023 ℚ) * r ⊗ₖ (1 : Matrix w135023 w135023 ℚ) by
      simp only [w122443, transpose_one, ← mul_kronecker_mul, mul_one], transpose_sub]
    noncomm_ring
  rw [e, show ((rᵀ * S * r) ⊗ₖ (1 : Matrix w135023 w135023 ℚ) - k • S ⊗ₖ (1 : Matrix w135023 w135023 ℚ)).submatrix (·, Sum.inr 0) (·, Sum.inr 0) = rᵀ * S * r - k • S by
    ext a b; simp only [submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, kroneckerMap_apply, one_apply_eq, mul_one]] at w
  have w973183 : w914793 (k • r'ᵀ) := fun a b => zsmul_mem (w186062 b a) k
  have := (((((v098781.2 w186062.v159054).mul o w).mul o vS).w174531 o (by omega)).add w973183).v121055 ((((w915672.v159054.mul o (v098781.2 w998085)).mul o (v098781.2 w283547)).mul o vS).w174531 o (by omega))
  refine ⟨y, ?_⟩
  convert this using 1
  rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc r'ᵀ S, i, mul_one, transpose_sub, transpose_mul, transpose_one]
  noncomm_ring

theorem v537254 {E : Matrix ι ι ℚ} {h : ℕ} (hh : h = 4 * Fintype.card ι) {φ : Fin 8 → Matrix ι (Fin h ⊕ Fin h) ℤ} (hE : Eᵀ = -E) (w513829 : ∑ i, (w622489 (φ i))ᵀ * E * w622489 (φ i) = J (Fin h) ℚ) :
    ∃ α ∈ symplecticGroup (Fin h) ℚ, (∃ (a : Matrix (Fin h ⊕ Fin h) ι ℤ) (b : Matrix ι (Fin h ⊕ Fin h) ℤ), b * a = 1 ∧ ∀ (j : Matrix ι ι ℝ) (x y : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℝ),
      (∀ i, v708981 (w622489 (φ i)) * x = j * v708981 (w622489 (φ i))) → v708981 α * x = y * v708981 α → v708981 (w622489 a) * j = y * v708981 (w622489 a) ∧ v708981 (w622489 b) * y = j * v708981 (w622489 b)) ∧
    ∃ N₀ > 0, ∀ N : ℕ, N₀ ∣ N → ∀ (U : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℤ) (r r' : Matrix ι ι ℤ) (c : ℤ), (∀ i a b, (N : ℤ) ∣ (φ i * U - r * φ i) a b) →
      (∀ a b, (N : ℤ) ∣ (Uᵀ * J (Fin h) ℤ * U - c • J (Fin h) ℤ) a b) → (∀ a b, (N : ℤ) ∣ (r * r' - 1) a b) → w914793 (α * w622489 U * α⁻¹) := by
  obtain ⟨m, m0, w111714⟩ := w181856 E
  have m0' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 m0.ne'
  obtain ⟨S, hS⟩ : ∃ S, S = (m : ℚ) • (m : ℚ) • E := ⟨_, rfl⟩
  have w998085 : w914793 S := hS ▸ w111714.smul m
  obtain ⟨e⟩ : Nonempty (w135023 ≃ Fin 8) := ⟨finSumFinEquiv⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = (m : ℚ)⁻¹ • w622489 (w258593 fun b => φ (e b)) := ⟨_, rfl⟩
  have f1 : Φᵀ * S ⊗ₖ (1 : Matrix w135023 w135023 ℚ) * Φ = J _ ℚ := by
    rw [← w513829, ← e.sum_comp, hΦ, hS]
    simp only [transpose_smul, smul_kronecker, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    rw [show w622489 (w258593 fun b => φ (e b)) = w258593 fun b => w622489 (φ (e b)) from rfl, w335917, w353290]
    convert one_smul ℚ _ using 2
    field_simp
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, Ψ = -J (Fin h) ℚ * Φᵀ * S ⊗ₖ (1 : Matrix w135023 w135023 ℚ) := ⟨_, rfl⟩
  have f2 : Ψ * Φ = 1 := by rw [hΨ, Matrix.mul_assoc (-J _ ℚ), Matrix.mul_assoc (-J _ ℚ), f1, neg_mul, J_squared, neg_neg]
  have w207706 : Φ * Ψ = 1 := (mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq (by simp [hh]; ring))).1 f2
  obtain ⟨S', w816711⟩ : ∃ S' : Matrix ι ι ℚ, S' * S = 1 := ⟨(Φ * (-J (Fin h) ℚ * Φᵀ)).submatrix (·, .inr 0) (·, .inr 0), by
    rw [hΨ, ← Matrix.mul_assoc] at w207706
    generalize Φ * (-J (Fin h) ℚ * Φᵀ) = T at w207706
    ext a b
    simpa [mul_apply, Fintype.sum_prod_type, one_apply, -Fintype.sum_sum_type] using congrFun (congrFun w207706 (a, .inr 0)) (b, .inr 0)⟩
  obtain ⟨G, Q, Q', v, w, w087246, w105579, w358612, w862949, w343697, w330112, w622047, w092675⟩ := w063323 S S' w998085 (by rw [hS, transpose_smul, transpose_smul, hE, smul_neg, smul_neg]) w816711
  obtain rfl : G = h := by
    have := trace_mul_comm Q Q'
    rw [w087246, w105579, trace_one, trace_one, Nat.cast_inj] at this
    simp at this; omega
  have w136914 : Q' * Φ * (Ψ * Q) = 1 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Φ, w207706, Matrix.one_mul, w105579]
  refine ⟨Q' * Φ, SymplecticGroup.mem_iff'.2 ?_, ?_, ?_⟩
  · have : Q * (Q' * Φ) = Φ := by rw [← Matrix.mul_assoc, w087246, Matrix.one_mul]
    rw [← this, transpose_mul] at f1
    conv_lhs => rw [← w358612]
    simpa only [Matrix.mul_assoc] using f1
  · obtain ⟨a, ha⟩ := w330112.ex
    obtain ⟨b, hb⟩ := w622047.ex
    refine ⟨a, b, w342742 (by rw [w865032, ha, hb, w005516, Matrix.mul_assoc, ← Matrix.mul_assoc Q, w087246, Matrix.one_mul, w092675]), fun j x y hj s2 => ?_⟩
    have g1 : v708981 Φ * x = j ⊗ₖ (1 : Matrix w135023 w135023 ℝ) * v708981 Φ := by
      rw [show v708981 Φ = (m : ℝ)⁻¹ • w258593 fun b => v708981 (w622489 (φ (e b))) by rw [hΦ]; ext; simp [v708981, w622489, w258593], Matrix.smul_mul, Matrix.mul_smul, w335917, w349567]
      simp only [hj]
    have g2 : y = v708981 Q' * (j ⊗ₖ (1 : Matrix w135023 w135023 ℝ) * v708981 Q) := by
      rw [← mul_one y, ← w178345, ← w136914, w203413, ← mul_assoc, ← s2, w203413, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (v708981 Φ), g1, Matrix.mul_assoc,
        ← w203413, ← Matrix.mul_assoc Φ, w207706, Matrix.one_mul]
    constructor
    · rw [g2, ha, Matrix.mul_assoc, Matrix.mul_assoc, ← w203413, ← Matrix.mul_assoc Q, w087246, Matrix.one_mul, w203413, w173043, w880885, Matrix.mul_assoc]
    · rw [g2, hb, ← Matrix.mul_assoc, ← w203413, Matrix.mul_assoc _ Q, w087246, Matrix.mul_one, w203413, show v708981 (v510590 ι w)ᵀ = (v708981 (v510590 ι w))ᵀ from rfl, w173043,
        ← Matrix.mul_assoc, w842269, Matrix.mul_assoc]
  obtain ⟨n1, w802905, v1⟩ := w445935 S'
  obtain ⟨w570428, w538570, v2⟩ := w445935 Ψ
  obtain ⟨w074350, w179563, v3⟩ := w445935 Q
  obtain ⟨w809400, w413218, w490815⟩ := w445935 ((m : ℚ)⁻¹ • (1 : Matrix (ι × w135023) (ι × w135023) ℚ))
  have o : 0 < n1 * w570428 * w074350 * w809400 := by positivity
  refine ⟨_, pow_pos o 3, fun N w269440 U r r' c d1 d2 d3 => ?_⟩
  have c1 := (w490815 _ (Dvd.intro_left _ rfl)).mul o (w325278 o w269440 (A := (w258593 fun b => φ (e b)) * U) (B := r ⊗ₖ (1 : Matrix w135023 w135023 ℤ) * w258593 fun b => φ (e b)) fun a b => by
    rw [w335917]; exact d1 (e a.2) a.1 b)
  rw [Matrix.smul_mul, Matrix.one_mul, smul_sub, w865032, w865032, ← Matrix.smul_mul, ← Matrix.mul_smul, ← hΦ,
    show w622489 (r ⊗ₖ (1 : Matrix w135023 w135023 ℤ)) = w622489 r ⊗ₖ (1 : Matrix w135023 w135023 ℚ) by rw [← w005516]; ext; exact Int.cast_mul _ _] at c1
  have c2 := w325278 o w269440 d2
  rw [w865032, w865032, show w622489 (c • J (Fin G) ℤ) = c • w622489 (J (Fin G) ℤ) by ext; exact (Int.cast_mul _ _).trans (zsmul_eq_mul _ _).symm, w407383, ← f1] at c2
  have w915672 := w325278 o w269440 d3
  rw [w865032, w005516] at w915672
  obtain ⟨y, z⟩ := deep o (mul_eq_one_comm.1 w816711) w207706 w998085 (w108499 r) (w108499 r') (v1 _ ⟨w570428 * w074350 * w809400, by ring⟩) (v2 _ ⟨n1 * w074350 * w809400, by ring⟩) c1 c2 w915672
  have := ((((v098781.2 w343697).mul o y).mul o (v3 _ ⟨n1 * w570428 * w809400, by ring⟩)).w174531 o (by omega)).add (w862949 _ (w108499 r) z)
  rw [Matrix.mul_sub, Matrix.sub_mul, sub_add_cancel] at this
  rw [inv_eq_right_inv w136914]
  simpa only [Matrix.mul_assoc] using this
end w872523.P.w559070
