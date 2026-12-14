import P.M57706
import P.M84995
import P.M23005
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w228282.w580425
open Matrix Complex w810138
open w228282.w205746 (w236842 Ext)
open w228282.w556393 (w378386 w973183 w406599 w091031 v722287 w273579 w341306)
variable {g r : ℕ}
variable {g₀ g₁ : ℕ}

theorem w848539 : w956105 := fun g₀ g₁ τ₀ h₀ τ₁ h₁ y => by
  rw [B.w814843, B.w814843, B.w814843, w994896.w864701, w994896.w864701, w994896.w864701,
    tsum_mul_tsum_of_summable_norm (w994896.w942234 h₀ _) (w994896.w942234 h₁ _), ← (Fin.appendEquiv g₀ g₁).tsum_eq]
  refine tsum_congr fun n => ?_
  rw [w994896.term, w994896.term, w994896.term, ← B.w958366]
  congr 1
  simp [dotProduct, mulVec, Fin.sum_univ_add, w994896.w252276]
  ring

section w128421
variable {R : Type} [CommRing R] {a b c d e f : ℕ}
def w128421 (A : Matrix (Fin a) (Fin c) R) (B : Matrix (Fin b) (Fin d) R) : Matrix (Fin (a + b)) (Fin (c + d)) R :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 B)
variable (A A' : Matrix (Fin a) (Fin c) R) (B B' : Matrix (Fin b) (Fin d) R)
theorem w843975 {X Y : Matrix (Fin (a + b)) (Fin (c + d)) R}
    (h : ∀ x y, X (finSumFinEquiv x) (finSumFinEquiv y) = Y (finSumFinEquiv x) (finSumFinEquiv y)) : X = Y :=
  Matrix.ext (finSumFinEquiv.surjective.forall.2 fun x => finSumFinEquiv.surjective.forall.2 (h x))
theorem w331924 (C : Matrix (Fin c) (Fin e) R) (D : Matrix (Fin d) (Fin f) R) : w128421 A B * w128421 C D = w128421 (A * C) (B * D) := by
  simp [w128421, fromBlocks_multiply]
theorem w555746 : w128421 A B + w128421 A' B' = w128421 (A + A') (B + B') := w843975 (by rintro (x | x) (y | y) <;> simp [w128421])
theorem w840422 : w128421 A B - w128421 A' B' = w128421 (A - A') (B - B') := w843975 (by rintro (x | x) (y | y) <;> simp [w128421])
theorem w000945 : -w128421 A B = w128421 (-A) (-B) := w843975 (by rintro (x | x) (y | y) <;> simp [w128421])
theorem w085582 (t : R) : t • w128421 A B = w128421 (t • A) (t • B) := w843975 (by rintro (x | x) (y | y) <;> simp [w128421])
theorem w208517 : (w128421 A B)ᵀ = w128421 Aᵀ Bᵀ := w843975 (by rintro (x | x) (y | y) <;> simp [w128421])
theorem w941753 {S : Type} [CommRing S] {φ : R → S} (h : φ 0 = 0) : (w128421 A B).map φ = w128421 (A.map φ) (B.map φ) :=
  w843975 (by rintro (x | x) (y | y) <;> simp [w128421, h])
theorem w194321 {A : Matrix (Fin a) (Fin a) R} {B : Matrix (Fin b) (Fin b) R} (h : IsUnit A.det) (h' : IsUnit B.det) :
    (w128421 A B)⁻¹ = w128421 A⁻¹ B⁻¹ := inv_eq_right_inv (by rw [w331924, mul_nonsing_inv _ h, mul_nonsing_inv _ h']; simp [w128421])
theorem w045147 (A₁ A₂ A₃ A₄ : Matrix (Fin a) (Fin a) R) (B₁ B₂ B₃ B₄ : Matrix (Fin b) (Fin b) R) :
    fromBlocks (w128421 A₁ B₁) (w128421 A₂ B₂) (w128421 A₃ B₃) (w128421 A₄ B₄) =
      up (Fin.castAdd b) (fromBlocks A₁ A₂ A₃ A₄) + up (Fin.natAdd a) (fromBlocks B₁ B₂ B₃ B₄) := by
  refine Eq.trans ?_ (w950612 finSumFinEquiv _ _)
  ext (i | i) (j | j) <;> induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [w128421]
theorem split {n : Type} (X : Matrix (w613553 (a + b)) n R) : X = v133105 R (Fin.castAdd b : Fin a → _) * ((v133105 R (Fin.castAdd b : Fin a → _))ᵀ * X) +
    v133105 R (Fin.natAdd a : Fin b → _) * ((v133105 R (Fin.natAdd a : Fin b → _))ᵀ * X) := by
  conv_lhs => rw [← Matrix.one_mul X, ← w335025 a b]
  simp only [up, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
theorem w358209 {m : Type} (X : Matrix m (Fin (r + r)) R) (x j) :
    (X * (v201174 r).map (Int.cast : ℤ → R) : Matrix m (Fin r) R) x j = X x (Fin.castAdd r j) + X x (Fin.natAdd r j) := by
  simp [v201174, Matrix.mul_apply, Fin.sum_univ_add, Matrix.one_apply, -Fin.natAdd_eq_addNat]
theorem v990159 (x : Fin a) (y : Fin b) : Fin.castAdd b x ≠ Fin.natAdd a y := fun e => by
  have := congrArg Fin.val e; have := x.2; simp at *; omega
theorem v303878 {n : Type} (X : Matrix (w613553 a) n R) (Y : Matrix (w613553 b) n R) :
    (v133105 R (Fin.castAdd b : Fin a → _))ᵀ * (v133105 R (Fin.castAdd b : Fin a → _) * X + v133105 R (Fin.natAdd a : Fin b → _) * Y) = X ∧
      (v133105 R (Fin.natAdd a : Fin b → _))ᵀ * (v133105 R (Fin.castAdd b : Fin a → _) * X + v133105 R (Fin.natAdd a : Fin b → _) * Y) = Y := by
  simp only [Matrix.mul_add, ← Matrix.mul_assoc, w344922 (Fin.castAdd_injective a b), w344922 (Fin.natAdd_injective b a),
    w418196 v990159, w418196 fun x y => (v990159 y x).symm]
  simp
theorem w652738 {n : Type} (C : v460876 a R) (D : v460876 b R) (X : Matrix (w613553 a) n R) (Y : Matrix (w613553 b) n R) :
    (up (Fin.castAdd b) C + up (Fin.natAdd a) D) * (v133105 R (Fin.castAdd b : Fin a → _) * X + v133105 R (Fin.natAdd a : Fin b → _) * Y) =
      v133105 R (Fin.castAdd b : Fin a → _) * (C * X) + v133105 R (Fin.natAdd a : Fin b → _) * (D * Y) := by
  rw [Matrix.add_mul, up, up, Matrix.mul_assoc, Matrix.mul_assoc _ _ (_ + _), (v303878 X Y).1, (v303878 X Y).2, Matrix.mul_assoc,
    Matrix.mul_assoc]
theorem w193144 {m n : Type} (X' : Matrix (w613553 a) m R) (Y' : Matrix (w613553 b) m R) (X : Matrix (w613553 a) n R) (Y : Matrix (w613553 b) n R) :
    (v133105 R (Fin.castAdd b : Fin a → _) * X' + v133105 R (Fin.natAdd a : Fin b → _) * Y')ᵀ * J (Fin (a + b)) R *
      (v133105 R (Fin.castAdd b : Fin a → _) * X + v133105 R (Fin.natAdd a : Fin b → _) * Y) =
      X'ᵀ * J (Fin a) R * X + Y'ᵀ * J (Fin b) R * Y := by
  rw [transpose_add, transpose_mul, transpose_mul, Matrix.add_mul, Matrix.mul_assoc, w670470, Matrix.mul_assoc, w670470,
    Matrix.add_mul]
  simp only [Matrix.mul_assoc, (v303878 X Y).1, (v303878 X Y).2]
def w106960 (a : ℕ) (C : v460876 b R) : v460876 (a + b) R := up (Fin.castAdd b) 1 + up (Fin.natAdd a) C
theorem w764130 (C C' : v460876 a R) (D D' : v460876 b R) :
    (up (Fin.castAdd b) C + up (Fin.natAdd a) D) * (up (Fin.castAdd b) C' + up (Fin.natAdd a) D') =
      up (Fin.castAdd b) (C * C') + up (Fin.natAdd a) (D * D') := by
  simp only [mul_add, add_mul, w347699 (Fin.castAdd_injective a b), w347699 (Fin.natAdd_injective b a), w231455 v990159,
    w231455 fun x y => (v990159 y x).symm, add_zero, zero_add]
theorem w373836 {C : v460876 b R} (h : C ∈ symplecticGroup (Fin b) R) : w106960 a C ∈ symplecticGroup (Fin (a + b)) R := by
  have w513829 : J (Fin (a + b)) R = up (Fin.castAdd b) (J _ R) + up (Fin.natAdd a) (J _ R) := by
    rw [← mul_one (J (Fin (a + b)) R), ← w335025 a b, mul_add, w884026 (w241379 _), w884026 (w241379 _), mul_one, mul_one]
  rw [SymplecticGroup.mem_iff, w513829, w106960, transpose_add, w065356, w065356, w764130, w764130, SymplecticGroup.mem_iff.1 h]
  simp
end w128421

theorem w583002 {R : Type} [Field R] (p q : w228282.w772616 g₀ r R) (p' q' : w228282.w772616 g₁ r R) :
    w601501 (v133105 R (Fin.castAdd g₁ : Fin g₀ → _) * p + v133105 R (Fin.natAdd g₀ : Fin g₁ → _) * p') (v133105 R (Fin.castAdd g₁ : Fin g₀ → _) * q + v133105 R (Fin.natAdd g₀ : Fin g₁ → _) * q') =
      w601501 p q + w601501 p' q' := by unfold w601501; rw [w193144, w193144]; abel
theorem w870471 {τ₀ : w300491 g₀} {τ₁ : w300491 g₁} (h₀ : τ₀ ∈ w499241 g₀) (h₁ : τ₁ ∈ w499241 g₁) :
    w040329 (w128421 τ₀ τ₁) = up (Fin.castAdd g₁) (w040329 τ₀) + up (Fin.natAdd g₀) (w040329 τ₁) := by
  simp only [w040329, w941753 _ _ zero_re, w941753 _ _ zero_im, w194321 h₀.2.det_pos.ne'.isUnit h₁.2.det_pos.ne'.isUnit, w331924,
    w555746, w000945, w045147]
theorem w149901 (T₀ : w300491 (g₀ + r)) (T₁ : w300491 (g₁ + r)) : v918804 (w228578 T₀ T₁) = w128421 (v918804 T₀) (v918804 T₁) :=
  w843975 (by rintro (x | x) (y | y) <;> simp [w128421, v918804, w228578, w573246])
theorem w593500 {T₀ : w300491 (g₀ + r)} {T₁ : w300491 (g₁ + r)} (h₀ : T₀ ∈ w982834 g₀ r) (h₁ : T₁ ∈ w982834 g₁ r) : w398810 T₀ T₁ =
    v749107 (w128421 (v918804 T₀) (v918804 T₁)) (v133105 ℝ (Fin.castAdd g₁ : Fin g₀ → _) * w340883 T₀ + v133105 ℝ (Fin.natAdd g₀ : Fin g₁ → _) * w340883 T₁) (w833695 T₀ + w833695 T₁) := by
  have e2 : w476996 (w228578 T₀ T₁) = w128421 (w476996 T₀) (w476996 T₁) := w843975 (by rintro (x | x) (y | y) <;> simp [w128421, w476996, w228578, w573246, -Fin.natAdd_eq_addNat])
  have w694113 : (w228578 T₀ T₁).submatrix (Fin.natAdd _) (Fin.natAdd _) = w128421 (T₀.submatrix (Fin.natAdd _) (Fin.natAdd _))
      (T₁.submatrix (Fin.natAdd _) (Fin.natAdd _)) := w843975 (by rintro (x | x) (y | y) <;> simp [w128421, w228578, w573246, -Fin.natAdd_eq_addNat])
  have u₀ : IsUnit ((v918804 T₀).map im).det := h₀.2.2.det_pos.ne'.isUnit
  have u₁ : IsUnit ((v918804 T₁).map im).det := h₁.2.2.det_pos.ne'.isUnit
  have w033666 : w340883 (w228578 T₀ T₁) = fromRows (w128421 (w340883 T₀).toRows₁ (w340883 T₁).toRows₁) (w128421 (w340883 T₀).toRows₂ (w340883 T₁).toRows₂) := by
    simp only [w340883, w149901, e2, w941753 _ _ zero_re, w941753 _ _ zero_im, w194321 u₀ u₁, w331924, w840422, w000945,
      toRows₁_fromRows, toRows₂_fromRows]
  have w574061 : w833695 (w228578 T₀ T₁) = w128421 (w833695 T₀) (w833695 T₁) := by
    simp only [w833695, e2, w694113, w033666, toRows₂_fromRows, v708981, w941753 _ _ ofReal_zero, w208517, w331924, w555746, w085582]
  rw [w398810, pull, w149901, w033666, w574061, show v708981 (w343542 ((v201174 r).map Int.cast)) = (v201174 r).map Int.cast by ext; simp [v708981, w343542],
    show w343542 ((v201174 r).map Int.cast) = (v201174 r).map Int.cast by ext; simp [w343542]]
  congr 1
  · refine (split _).trans ?_
    rw [w038780, w038780]
    congr 2 <;> ext (x | x) j <;> simp [w358209, w128421, -Fin.natAdd_eq_addNat]
  · ext i j
    rw [← transpose_transpose (w128421 _ _), ← transpose_mul, w358209, transpose_apply, transpose_apply, w358209, w358209]
    simp [w128421, -Fin.natAdd_eq_addNat]

theorem w269282 {m n : Type} [Fintype m] [Fintype n] {D : ℕ} {α : Matrix m n ℚ} :
    w962158 D α ↔ 0 < D ∧ ∃ X, D ≤ X ∧ w378386 X ((D : ℚ) • α) :=
  and_congr_right fun _ => ⟨fun ⟨A, h⟩ => ⟨D + Finset.univ.sup fun p : m × n => (A p.1 p.2).natAbs, Nat.le_add_right _ _, A,
    fun i j => by
      have : (A i j).natAbs ≤ _ := Finset.le_sup (f := fun p : m × n => (A p.1 p.2).natAbs) (Finset.mem_univ (i, j))
      rw [Int.abs_eq_natAbs]; exact_mod_cast this.trans (Nat.le_add_left _ _), h⟩, fun ⟨_, _, A, _, h⟩ => ⟨A, h⟩⟩
theorem w204487 {D X : ℕ} (h : D ≤ X) {a : v460876 g ℚ} {v : w228282.w772616 g r ℚ} {v' : Matrix (Fin r) (w613553 g) ℚ} {S : w599178 r ℚ} :
    w378386 X ((D : ℚ) • w683382 a v v' S 1 1) ↔
      w378386 X ((D : ℚ) • a) ∧ w378386 X ((D : ℚ) • v) ∧ w378386 X ((D : ℚ) • v') ∧ w378386 X ((D : ℚ) • S) := by
  have h1 := w556393.w534772.1 (((w556393.w855779 (n := Fin r)).smul D).mono ((mul_one D).trans_le h))
  simp only [w556393.w534772, (w694113 g r).surjective.forall, Matrix.smul_apply, w556393.w001122] at h1 ⊢
  refine ⟨fun H => ⟨fun i j => H (.inl i) (.inl j), fun i j => H (.inl i) (.inr (.inr j)),
    fun i j => H (.inr (.inl i)) (.inl j), fun i j => H (.inr (.inl i)) (.inr (.inr j))⟩, fun ⟨a1, a2, a3, w560602⟩ => ?_⟩
  have z : ∃ z : ℤ, |z| ≤ X ∧ (z : ℚ) = (D : ℚ) • (0 : ℚ) := ⟨0, by simp, by simp⟩
  rintro (i | i | i) (j | j | j)
  exacts [a1 i j, z, a2 i j, a3 i j, h1 i j, w560602 i j, z, z, h1 i j]

end w228282.w580425
