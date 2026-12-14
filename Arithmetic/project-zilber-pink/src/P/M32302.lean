import P.M02518

set_option autoImplicit false
noncomputable section
namespace w228282.LT.w605654
open Matrix Complex w810138

section D
variable {R : Type} {m₁ m₂ n₁ n₂ : ℕ}
def w026565 [Zero R] (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R) :
    Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) R :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 B)

variable [Zero R] (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R)
@[simp] theorem w378048 (i : Fin m₁) (j : Fin n₁) : w026565 A B (Fin.castAdd m₂ i) (Fin.castAdd n₂ j) = A i j := by
  simp [w026565]
@[simp] theorem w835290 (i : Fin m₁) (j : Fin n₂) : w026565 A B (Fin.castAdd m₂ i) (Fin.natAdd n₁ j) = 0 := by
  simp [w026565]
@[simp] theorem w001644 (i : Fin m₂) (j : Fin n₁) : w026565 A B (Fin.natAdd m₁ i) (Fin.castAdd n₂ j) = 0 := by
  simp [w026565]
@[simp] theorem w858568 (i : Fin m₂) (j : Fin n₂) : w026565 A B (Fin.natAdd m₁ i) (Fin.natAdd n₁ j) = B i j := by
  simp [w026565]
end D

section w569441
variable {R : Type} [CommRing R] {m₁ m₂ n₁ n₂ p₁ p₂ : ℕ}
theorem w764084 {M N : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) R}
    (h1 : ∀ i j, M (Fin.castAdd m₂ i) (Fin.castAdd n₂ j) = N (Fin.castAdd m₂ i) (Fin.castAdd n₂ j))
    (h2 : ∀ i j, M (Fin.castAdd m₂ i) (Fin.natAdd n₁ j) = N (Fin.castAdd m₂ i) (Fin.natAdd n₁ j))
    (h3 : ∀ i j, M (Fin.natAdd m₁ i) (Fin.castAdd n₂ j) = N (Fin.natAdd m₁ i) (Fin.castAdd n₂ j))
    (h4 : ∀ i j, M (Fin.natAdd m₁ i) (Fin.natAdd n₁ j) = N (Fin.natAdd m₁ i) (Fin.natAdd n₁ j)) : M = N := by
  ext i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  exacts [h1 i j, h2 i j, h3 i j, h4 i j]

theorem w210994 (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R)
    (A' : Matrix (Fin n₁) (Fin p₁) R) (B' : Matrix (Fin n₂) (Fin p₂) R) :
    w026565 A B * w026565 A' B' = w026565 (A * A') (B * B') := by
  apply w764084 <;> intro i j <;> simp [Matrix.mul_apply, Fin.sum_univ_add]
theorem w629853 (A A' : Matrix (Fin m₁) (Fin n₁) R) (B B' : Matrix (Fin m₂) (Fin n₂) R) :
    w026565 A B - w026565 A' B' = w026565 (A - A') (B - B') := by
  apply w764084 <;> intro i j <;> simp
theorem w465775 (A A' : Matrix (Fin m₁) (Fin n₁) R) (B B' : Matrix (Fin m₂) (Fin n₂) R) :
    w026565 A B + w026565 A' B' = w026565 (A + A') (B + B') := by
  apply w764084 <;> intro i j <;> simp
theorem w994158 (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R) :
    -w026565 A B = w026565 (-A) (-B) := by
  apply w764084 <;> intro i j <;> simp
theorem w782912 (c : R) (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R) :
    c • w026565 A B = w026565 (c • A) (c • B) := by
  apply w764084 <;> intro i j <;> simp
theorem w027768 (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R) :
    (w026565 A B)ᵀ = w026565 Aᵀ Bᵀ := by
  apply w764084 <;> intro i j <;> simp
theorem w588150 : (w026565 (1 : Matrix (Fin m₁) (Fin m₁) R) (1 : Matrix (Fin m₂) (Fin m₂) R)) = 1 := by
  simp [w026565, fromBlocks_one]
theorem w339742 {S : Type} [CommRing S] (f : R → S) (hf : f 0 = 0) (A : Matrix (Fin m₁) (Fin n₁) R)
    (B : Matrix (Fin m₂) (Fin n₂) R) : (w026565 A B).map f = w026565 (A.map f) (B.map f) := by
  apply w764084 <;> intro i j <;> simp [hf]
end w569441

section w230556
variable {K : Type} [Field K] {m₁ m₂ : ℕ}
theorem w838501 (A : Matrix (Fin m₁) (Fin m₁) K) (B : Matrix (Fin m₂) (Fin m₂) K) (hA : IsUnit A.det)
    (hB : IsUnit B.det) : (w026565 A B)⁻¹ = w026565 A⁻¹ B⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [w210994, Matrix.nonsing_inv_mul _ hA, Matrix.nonsing_inv_mul _ hB, w588150]
end w230556

end w228282.LT.w605654
