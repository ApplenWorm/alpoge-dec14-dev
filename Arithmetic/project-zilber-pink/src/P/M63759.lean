import P.M58814

set_option autoImplicit false
noncomputable section
namespace w581521.w418758
open Matrix
open scoped Kronecker
section
variable {a b c d : Type}
def w914793 (A : Matrix a b ℚ) : Prop := ∀ i j, A i j ∈ (Int.castRingHom ℚ).range
def w622489 (A : Matrix a b ℤ) : Matrix a b ℚ := A.map (Int.cast : ℤ → ℚ)
theorem w108499 (A : Matrix a b ℤ) : w914793 (w622489 A) := fun i j => ⟨A i j, rfl⟩
theorem w914793.ex {A : Matrix a b ℚ} (h : w914793 A) : ∃ B, w622489 B = A := by
  choose B hB using h; exact ⟨Matrix.of B, by ext i j; exact hB i j⟩
theorem w914793.add {A B : Matrix a b ℚ} (h : w914793 A) (h' : w914793 B) : w914793 (A + B) := fun i j => add_mem (h i j) (h' i j)
theorem w914793.v121055 {A B : Matrix a b ℚ} (h : w914793 A) (h' : w914793 B) : w914793 (A - B) := fun i j => sub_mem (h i j) (h' i j)
theorem w914793.v480196 {A : Matrix a b ℚ} (h : w914793 A) : w914793 (-A) := fun i j => neg_mem (h i j)
theorem w914793.v159054 {A : Matrix a b ℚ} (h : w914793 A) : w914793 Aᵀ := fun i j => h j i
theorem w914793.w942729 {A : Matrix a b ℚ} (h : w914793 A) (e : c → a) (f : d → b) : w914793 (A.submatrix e f) := fun _ _ => h _ _
theorem w914793.smul {A : Matrix a b ℚ} (h : w914793 A) (n : ℕ) : w914793 ((n : ℚ) • A) := fun i j => mul_mem (natCast_mem _ n) (h i j)
theorem w914793.mul [Fintype b] {A : Matrix a b ℚ} {B : Matrix b c ℚ} (h : w914793 A) (h' : w914793 B) : w914793 (A * B) :=
  fun i j => sum_mem fun k _ => mul_mem (h i k) (h' k j)
theorem w914793.w595371 {A : Matrix a b ℚ} {B : Matrix c d ℚ} (h : w914793 A) (h' : w914793 B) : w914793 (A ⊗ₖ B) :=
  fun _ _ => mul_mem (h _ _) (h' _ _)
theorem w455226 : w914793 (0 : Matrix a b ℚ) := fun _ _ => zero_mem _
theorem w469384 [DecidableEq a] : w914793 (1 : Matrix a a ℚ) := fun i j => by
  rw [one_apply]; split_ifs
  exacts [one_mem _, zero_mem _]
theorem w784728 {A : Matrix a b ℚ} {B : Matrix a d ℚ} {C : Matrix c b ℚ} {D : Matrix c d ℚ} (h1 : w914793 A) (h2 : w914793 B)
    (h3 : w914793 C) (h4 : w914793 D) : w914793 (fromBlocks A B C D) := by
  rintro (i | i) (j | j)
  exacts [h1 i j, h2 i j, h3 i j, h4 i j]
theorem w181856 [Fintype a] [Fintype b] (A : Matrix a b ℚ) : ∃ n : ℕ, 0 < n ∧ w914793 ((n : ℚ) • A) := by
  refine ⟨A.den, Nat.pos_of_ne_zero A.den_ne_zero, ?_⟩
  have h : (A.den : ℚ) ≠ 0 := by exact_mod_cast A.den_ne_zero
  rw [← (inv_smul_eq_iff₀ h).1 A.inv_denom_smul_num]; exact w108499 _
theorem w865032 [Fintype b] (A : Matrix a b ℤ) (B : Matrix b c ℤ) : w622489 (A * B) = w622489 A * w622489 B := by
  ext i j; simp [w622489, mul_apply]
theorem w005516 [DecidableEq a] : w622489 (1 : Matrix a a ℤ) = 1 := by ext i j; simp [w622489, one_apply]
theorem w186075 (A B : Matrix a b ℤ) : w622489 (A + B) = w622489 A + w622489 B := by ext i j; simp [w622489]
theorem w589972 (A : Matrix a b ℤ) : w622489 (-A) = -w622489 A := by ext i j; simp [w622489]
theorem w331641 (n : ℕ) (A : Matrix a b ℤ) : w622489 (n • A) = (n : ℚ) • w622489 A := by
  ext i j; rw [w622489, w622489, map_apply, Matrix.smul_apply, Matrix.smul_apply]; simp
theorem w342742 {A B : Matrix a b ℤ} (h : w622489 A = w622489 B) : A = B := by
  ext i j; exact Int.cast_injective (congrFun (congrFun h i) j : (A i j : ℚ) = B i j)
theorem w407383 [DecidableEq a] : w622489 (J a ℤ) = J a ℚ := by ext (i | i) (j | j) <;> simp [J, w622489, one_apply]
theorem w122443 {R : Type} [Mul R] (A : Matrix a b R) (B : Matrix c d R) : (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := rfl
end
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem w076649 (E E' : Matrix ι ι ℚ) (z : w914793 E) (z' : w914793 E') (h : Eᵀ = -E) (hi : E' * E = 1) :
    ∃ (G : ℕ) (P : Matrix ι (Fin G ⊕ Fin G) ℚ) (P' : Matrix (Fin G ⊕ Fin G) ι ℚ), w914793 P ∧ w914793 P' ∧
      P * P' = 1 ∧ P' * P = 1 ∧ Pᵀ * E * P = J (Fin G) ℚ := by
  obtain ⟨E, rfl⟩ := z.ex
  obtain ⟨E', rfl⟩ := z'.ex
  obtain ⟨G, P, P', a, b, c⟩ := w650489 E E' (w342742 (by rw [w589972, ← h]; rfl)) (w342742 (by rw [w865032, hi, w005516]))
  exact ⟨G, w622489 P, w622489 P', w108499 _, w108499 _, by rw [← w865032, a, w005516], by rw [← w865032, b, w005516],
    by rw [← w407383, ← c, w865032, w865032]; rfl⟩

theorem v715385 (n : ℕ) : ∃ I : Matrix (Fin 4) (Fin 4) ℚ, w914793 I ∧ Iᵀ * I = (n : ℚ) • 1 ∧ I * Iᵀ = (n : ℚ) • 1 := by
  obtain ⟨a, b, c, d, rfl⟩ := Nat.sum_four_squares n
  refine ⟨w622489 !![(a : ℤ), -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a], w108499 _, ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [w622489, mul_apply, Fin.sum_univ_four] <;> ring

abbrev w135023 := Fin 4 ⊕ Fin 4
theorem w222408 (s : ℕ) : ∃ p₁ p₂ q₁ q₂ : Matrix w135023 w135023 ℚ, (w914793 p₁ ∧ w914793 p₂ ∧ w914793 q₁ ∧ w914793 q₂) ∧ q₁ * p₁ = q₁ ∧ q₁ * p₂ = 0 ∧
    q₂ * p₁ = 0 ∧ q₂ * p₂ = p₂ ∧ q₁ + p₂ = 1 ∧ p₁ᵀ * p₁ = ((s + 1 : ℕ) : ℚ) • q₁ ∧ q₂ * q₂ᵀ = ((s + 1 : ℕ) : ℚ) • p₂ ∧
    q₁ (.inr 0) (.inr 0) = 0 ∧ p₂ (.inr 0) (.inr 0) = 1 := by
  obtain ⟨I, z, w674330, w399631⟩ := v715385 s
  refine ⟨fromBlocks 1 0 I 0, fromBlocks 0 0 0 1, fromBlocks 1 0 0 0, fromBlocks 0 0 (-I) 1,
    ⟨w784728 w469384 w455226 z w455226, w784728 w455226 w455226 w455226 w469384, w784728 w469384 w455226 w455226 w455226,
      w784728 w455226 w455226 z.v480196 w469384⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · simp [fromBlocks_multiply]
  · simp [fromBlocks_multiply]
  · simp [fromBlocks_multiply]
  · simp [fromBlocks_multiply]
  · simp [fromBlocks_add]
  · rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul, w674330]; simp [add_smul, add_comm]
  · rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul, transpose_neg, neg_mul_neg, w399631]; simp [add_smul]

theorem w362200 (S S' : Matrix ι ι ℚ) (z : w914793 S) (h : Sᵀ = -S) (hi : S' * S = 1) :
    ∃ (G : ℕ) (Q : Matrix (ι × w135023) (Fin G ⊕ Fin G) ℚ) (Q' : Matrix (Fin G ⊕ Fin G) (ι × w135023) ℚ),
      Q * Q' = 1 ∧ Q' * Q = 1 ∧ Qᵀ * (S ⊗ₖ (1 : Matrix w135023 w135023 ℚ)) * Q = J (Fin G) ℚ ∧
      (∀ x : Matrix ι ι ℚ, w914793 x → w914793 (S * x * S') → w914793 (Q' * (x ⊗ₖ (1 : Matrix w135023 w135023 ℚ)) * Q)) ∧
      ∃ (p : Matrix ι (Fin G ⊕ Fin G) ℚ) (i : Matrix (Fin G ⊕ Fin G) ι ℚ), w914793 p ∧ w914793 i ∧
        (∀ x : Matrix ι ι ℚ, p * (Q' * (x ⊗ₖ (1 : Matrix w135023 w135023 ℚ)) * Q) * i = x) ∧
        ∃ (R : Matrix (ι × w135023) (Fin G ⊕ Fin G) ℚ) (R' : Matrix (Fin G ⊕ Fin G) (ι × w135023) ℚ) (q₁ p₂ : Matrix w135023 w135023 ℚ),
          (w914793 R ∧ w914793 R' ∧ w914793 q₁ ∧ w914793 p₂) ∧ ∀ x : Matrix ι ι ℚ,
            Q' * (x ⊗ₖ (1 : Matrix w135023 w135023 ℚ)) * Q = R' * ((S * x * S') ⊗ₖ q₁ + x ⊗ₖ p₂) * R := by
  obtain ⟨n, hn, w488112⟩ := w181856 S'
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 1 := ⟨n - 1, by omega⟩
  obtain ⟨p₁, p₂, q₁, q₂, ⟨w617143, w020316, w209388, w574720⟩, t1, t2, w823203, w748634, w874698, w673434, w105799, t8, t9⟩ := w222408 s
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
  have f : ∀ x : Matrix ι ι ℚ, R' * P' * (x ⊗ₖ (1 : Matrix w135023 w135023 ℚ)) * (P * R) = R' * ((S * x * S') ⊗ₖ q₁ + x ⊗ₖ p₂) * R := fun x => by
    rw [← d]; simp only [Matrix.mul_assoc]
  refine ⟨G, P * R, R' * P', ?_, ?_, ?_, fun x x1 w838305 => ?_, R.submatrix (·, .inr 0) id, R'.submatrix id (·, .inr 0),
    r1.w942729 _ _, r2.w942729 _ _, fun x => ?_, R, R', q₁, p₂, ⟨r1, r2, w209388, w020316⟩, f⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, w080042, one_mul, d2]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc P', d1, Matrix.one_mul, w773159]
  · rw [← w126696, transpose_mul]; simp only [Matrix.mul_assoc]
  · rw [f]; exact (r2.mul ((w838305.w595371 w209388).add (x1.w595371 w020316))).mul r1
  · rw [f]
    change (R * (R' * ((S * x * S') ⊗ₖ q₁ + x ⊗ₖ p₂) * R) * R').submatrix (·, Sum.inr 0) (·, Sum.inr 0) = x
    rw [← Matrix.mul_assoc R, ← Matrix.mul_assoc R, w080042, one_mul, Matrix.mul_assoc, w080042, mul_one]
    ext i j; simp [t8, t9]

theorem w502884 (O : Submodule ℤ (ι → ℤ)) (N : ℕ) (h : ∀ x, N • x ∈ O) : ∃ (n : ℕ) (B : Matrix ι (Fin n) ℤ)
    (C : Matrix (Fin n) ι ℤ), B * C = N • 1 ∧ C * B = N • 1 ∧ ∀ x, x ∈ O ↔ ∃ y, B *ᵥ y = x := by
  obtain ⟨n, ⟨b⟩⟩ := Submodule.nonempty_basis_of_pid (Pi.basisFun ℤ ι) O
  let φ := O.subtype ∘ₗ b.equivFun.symm.toLinearMap
  have inj : Function.Injective φ := O.injective_subtype.comp b.equivFun.symm.injective
  obtain ⟨B, hB⟩ : ∃ B : Matrix ι (Fin n) ℤ, ∀ y, B *ᵥ y = φ y :=
    ⟨LinearMap.toMatrix' φ, fun y => by rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']⟩
  have m : ∀ x, x ∈ O ↔ ∃ y, B *ᵥ y = x := fun x => ⟨fun a => ⟨b.equivFun ⟨x, a⟩, by
    rw [hB]; exact congrArg Subtype.val (b.equivFun.symm_apply_apply _)⟩, fun ⟨y, a⟩ => by
    rw [← a, hB]; exact (b.equivFun.symm y).2⟩
  choose C hC using fun j => (m _).1 (h (Pi.single j 1))
  have h1 : B * (Matrix.of C)ᵀ = N • 1 := by
    ext i j
    change (B *ᵥ C j) i = _
    rw [hC, Matrix.smul_apply, Pi.smul_apply, one_apply, Pi.single_apply]
  refine ⟨n, B, (Matrix.of C)ᵀ, h1, ?_, m⟩
  ext i j
  refine congrFun (inj (a₁ := fun k => ((Matrix.of C)ᵀ * B) k j) (a₂ := fun k => (N • 1 : Matrix (Fin n) (Fin n) ℤ) k j) ?_) i
  rw [← hB, ← hB]; ext l
  change (B * ((Matrix.of C)ᵀ * B)) l j = (B * (N • 1 : Matrix (Fin n) (Fin n) ℤ)) l j
  rw [← Matrix.mul_assoc, h1, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

end w581521.w418758
