import P.M58032

set_option autoImplicit false

noncomputable section
namespace w228282.w939296
open Matrix Complex w810138

variable {g r : ℕ}

def w949345 {R : Type} (A : Matrix (Fin g ⊕ Fin r) (Fin g ⊕ Fin r) R) : Matrix (Fin (g + r)) (Fin (g + r)) R :=
  reindex finSumFinEquiv finSumFinEquiv A
def v599993 (T : w300491 (g + r)) : w300491 r := T.submatrix (Fin.natAdd g) (Fin.natAdd g)

theorem w118779 {R : Type} {A B : Matrix (Fin (g + r)) (Fin (g + r)) R}
    (h : ∀ x y, A (finSumFinEquiv x) (finSumFinEquiv y) = B (finSumFinEquiv x) (finSumFinEquiv y)) : A = B := by
  ext i j
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective j
  exact h x y

theorem w697239 {R : Type} (A : Matrix (Fin g ⊕ Fin r) (Fin g ⊕ Fin r) R) (x y : Fin g ⊕ Fin r) :
    w949345 A (finSumFinEquiv x) (finSumFinEquiv y) = A x y := by simp [w949345]

theorem w856914 (a : w300491 g) (b : Matrix (Fin g) (Fin r) ℂ) (c : Matrix (Fin r) (Fin g) ℂ) (d : w300491 r) :
    v918804 (w949345 (fromBlocks a b c d)) = a ∧ w476996 (w949345 (fromBlocks a b c d)) = b ∧ v599993 (w949345 (fromBlocks a b c d)) = d :=
  ⟨Matrix.ext fun i j => w697239 _ (.inl i) (.inl j), Matrix.ext fun i j => w697239 _ (.inl i) (.inr j),
    Matrix.ext fun i j => w697239 _ (.inr i) (.inr j)⟩

theorem w287991 {T : w300491 (g + r)} (hT : T.IsSymm) : T = w949345 (fromBlocks (v918804 T) (w476996 T) (w476996 T)ᵀ (v599993 T)) :=
  w118779 fun x y => by
    rw [w697239]
    rcases x with i | i <;> rcases y with j | j
    exacts [rfl, rfl, hT.apply _ _, rfl]

section
variable {l m n : Type} [Fintype m]
theorem w203413 (A : Matrix l m ℝ) (B : Matrix m n ℝ) : v708981 (A * B) = v708981 A * v708981 B := Matrix.map_mul (f := ofRealHom)
theorem v181593 (A : Matrix l m ℂ) (B : Matrix m n ℝ) : (A * v708981 B).map re = A.map re * B := by
  ext i j; simp [v708981, Matrix.mul_apply, re_sum]
theorem v443437 (A : Matrix l m ℂ) (B : Matrix m n ℝ) : (A * v708981 B).map im = A.map im * B := by
  ext i j; simp [v708981, Matrix.mul_apply, im_sum]
theorem w132231 (A : Matrix m l ℝ) (B : Matrix m n ℂ) : ((v708981 A)ᵀ * B).map im = Aᵀ * B.map im := by
  ext i j; simp [v708981, Matrix.mul_apply, im_sum]
end

theorem w755744 (τ : w300491 g) (v : w772616 g r ℂ) : w805591 τ * v = v.toRows₁ - τ * v.toRows₂ := by
  conv_lhs => rw [← fromRows_toRows v]
  rw [w805591, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul, sub_eq_add_neg]

theorem w062945 (τ : w300491 g) (v : w772616 g r ℝ) : (w805591 τ * v708981 v).map re = v.toRows₁ - τ.map re * v.toRows₂ := by
  rw [w755744, ← v181593]; ext i j; rfl

theorem w728814 (τ : w300491 g) (v : w772616 g r ℝ) : (w805591 τ * v708981 v).map im = -(τ.map im * v.toRows₂) := by
  rw [w755744, ← v443437]; ext i j; exact zero_sub _

theorem w491044 {T : w300491 (g + r)} (hT : T ∈ w982834 g r) : w805591 (v918804 T) * v708981 (w340883 T) = w476996 T := by
  have hu : IsUnit ((v918804 T).map im).det := hT.2.2.det_pos.ne'.isUnit
  have h1 := w062945 (v918804 T) (w340883 T)
  have h2 := w728814 (v918804 T) (w340883 T)
  conv_rhs at h1 => rw [w340883, toRows₁_fromRows, toRows₂_fromRows, Matrix.mul_neg, sub_neg_eq_add, sub_add_cancel]
  conv_rhs at h2 => rw [w340883, toRows₂_fromRows, Matrix.mul_neg, neg_neg, mul_nonsing_inv_cancel_left _ _ hu]
  exact Matrix.ext fun i j => Complex.ext (congrFun (congrFun h1 i) j) (congrFun (congrFun h2 i) j)

theorem w931863 {T : w300491 (g + r)} (hT : T ∈ w982834 g r) (S : w300491 r) : T + v394629 g S = v749107 (v918804 T) (w340883 T) (w833695 T + S) := by
  rw [v749107, w491044 hT, w833695, add_right_comm, add_sub_cancel_right]
  refine w118779 fun x y => ?_
  rw [Matrix.add_apply, show v394629 g S = w949345 _ from rfl, w697239, ← w949345, w697239]
  rcases x with i | i <;> rcases y with j | j
  exacts [add_zero _, add_zero _, (add_zero _).trans (hT.1.apply _ _), rfl]

theorem w902898 (V Z : Matrix (Fin g) (Fin r) ℂ) : ((2 : ℂ)⁻¹ • (Vᵀ * Z + Zᵀ * V)).IsSymm :=
  IsSymm.smul (by rw [IsSymm, transpose_add, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose,
    add_comm]) _

theorem w647835 {τ : w300491 g} (hτ : τ ∈ w499241 g) (v : w772616 g r ℝ) {s : w300491 r} (hs : s.IsSymm) :
    v749107 τ v s ∈ w982834 g r ∧ v918804 (v749107 τ v s) = τ ∧ w340883 (v749107 τ v s) = v ∧ w833695 (v749107 τ v s) = s := by
  have h1 : v918804 (v749107 τ v s) = τ := (w856914 _ _ _ _).1
  have h2 : w476996 (v749107 τ v s) = w805591 τ * v708981 v := (w856914 _ _ _ _).2.1
  have h3 : w340883 (v749107 τ v s) = v := by
    rw [w340883, h1, h2, w062945, w728814, Matrix.mul_neg, nonsing_inv_mul_cancel_left _ _ hτ.2.det_pos.ne'.isUnit,
      Matrix.mul_neg, sub_neg_eq_add, sub_add_cancel, neg_neg, fromRows_toRows]
  refine ⟨⟨(hτ.1.fromBlocks rfl (hs.sub (w902898 _ _))).submatrix _, (congrArg (· ∈ w499241 g) h1).mpr hτ⟩, h1, h3, ?_⟩
  rw [w833695, h2, h3, ← v599993, show v599993 (v749107 τ v s) = _ from (w856914 _ _ _ _).2.2, sub_add_cancel]

theorem w507865 {T : w300491 (g + r)} (hT : T ∈ w982834 g r) : T ∈ w499241 (g + r) ↔ ((w833695 T).map im).PosDef := by
  have hY : ((v918804 T).map im).PosDef := hT.2.2
  have e1 : T.map im = (fromBlocks ((v918804 T).map im) ((w476996 T).map im) ((w476996 T).map im)ᴴ ((v599993 T).map im)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm := by
    conv_lhs => rw [w287991 hT.1, w949345, reindex_apply, ← submatrix_map, fromBlocks_map]
    rfl
  have e2 : (w833695 T).map im = (v599993 T).map im - ((w476996 T).map im)ᴴ * ((v918804 T).map im)⁻¹ * (w476996 T).map im := by
    have h1 := w132231 (w340883 T).toRows₂ (w476996 T)
    have h2 := v443437 (w476996 T)ᵀ (w340883 T).toRows₂
    have h3 : (((v918804 T).map im)⁻¹)ᵀ = ((v918804 T).map im)⁻¹ := hY.inv.isHermitian
    conv_rhs at h1 => rw [w340883, toRows₂_fromRows, transpose_neg, transpose_mul, h3, Matrix.neg_mul]
    conv_rhs at h2 => rw [w340883, toRows₂_fromRows, Matrix.mul_neg, ← Matrix.mul_assoc, transpose_map]
    ext i j
    have h4 := congrFun (congrFun h1 i) j
    have h5 := congrFun (congrFun h2 i) j
    rw [conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.map_apply, Matrix.neg_apply] at h4 h5
    simp only [w833695, v599993, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, add_im,
      inv_mul_eq_div, div_ofNat_im, h4, h5]
    ring
  haveI := hY.isUnit.invertible
  have k : ∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ), A.PosDef ↔ A.PosSemidef ∧ A.det ≠ 0 :=
    fun A => ⟨fun h => ⟨h.posSemidef, h.det_pos.ne'⟩, fun h => h.1.posDef_iff_det_ne_zero.2 h.2⟩
  rw [show T ∈ w499241 (g + r) ↔ (T.map im).PosDef from and_iff_right hT.1, k, k, e1, e2, posSemidef_submatrix_equiv,
    det_submatrix_equiv_self, hY.fromBlocks₁₁, det_fromBlocks₁₁, invOf_eq_nonsing_inv,
    mul_ne_zero_iff_left hY.det_pos.ne']

theorem w184284 (τ : w300491 g) (Z : Matrix (Fin g) (Fin r) ℂ) (Z' : Matrix (Fin r) (Fin g) ℂ) (W : w300491 r) :
    w073643 (w949345 (fromBlocks τ Z Z' W)) = (fromBlocks (w073643 τ) (fromRows Z 0) (fromRows Z' 0) (fromRows W 1)).submatrix
      (w694113 g r).symm finSumFinEquiv.symm := by
  have e : (1 : w300491 (g + r)) = w949345 (fromBlocks 1 0 0 1) := by rw [fromBlocks_one, w949345, reindex_apply, submatrix_one_equiv]
  ext i j
  obtain ⟨x, rfl⟩ := (w694113 g r).surjective i
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective j
  rw [submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, w073643, e]
  rcases x with (i | i) | i | i
  · exact (w697239 _ (.inl i) y).trans (by cases y <;> rfl)
  · exact (w697239 _ (.inl i) y).trans (by cases y <;> rfl)
  · exact (w697239 _ (.inr i) y).trans (by cases y <;> rfl)
  · exact (w697239 _ (.inr i) y).trans (by cases y <;> rfl)

theorem v761929 {γ : v460876 g ℂ} {τ τ' d : w300491 g} (hτ : τ'.IsSymm) (h : γ * w073643 τ = w073643 τ' * d) (v : w772616 g r ℝ) (s : w300491 r) :
    v453658 γ (v708981 v) s * w073643 (w949345 (r := r) (fromBlocks τ 0 0 0)) =
      w073643 (v749107 τ' v s) * w949345 (fromBlocks d (v708981 v.toRows₂) 0 1) := by
  rw [v749107, ← w949345, w184284, w184284, v453658, w683382, w949345, reindex_apply, reindex_apply, submatrix_mul_equiv, submatrix_mul_equiv,
    fromBlocks_multiply, fromBlocks_multiply, show v708981 v.toRows₂ = (v708981 v).toRows₂ from rfl]
  generalize v708981 v = V
  have e1 : (w805591 τ' * V)ᵀ = -(Vᵀ * J (Fin g) ℂ * w073643 τ') := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_neg, w805591, w073643, J, transpose_fromCols, fromBlocks_mul_fromRows,
      transpose_neg, hτ.eq, fromRows_neg]
    simp
  have e2 : w073643 τ' * V.toRows₂ + fromRows (w805591 τ' * V) 0 = V := by
    rw [w755744, w073643, fromRows_mul, Matrix.one_mul]
    ext (i | i) j <;> simp
  have w694113 : Vᵀ * J (Fin g) ℂ * V = V.toRows₂ᵀ * (w805591 τ' * V) - (w805591 τ' * V)ᵀ * V.toRows₂ := by
    have w033666 : Vᵀ * J (Fin g) ℂ * (fromRows (w805591 τ' * V) 0 : w772616 g r ℂ) = V.toRows₂ᵀ * (w805591 τ' * V) := by
      generalize w805591 τ' * V = Z
      conv_lhs => rw [← fromRows_toRows V]
      rw [Matrix.mul_assoc, J, fromBlocks_mul_fromRows, transpose_fromRows, fromCols_mul_fromRows]
      simp
    rw [← w033666, e1, Matrix.neg_mul, sub_neg_eq_add, Matrix.mul_assoc _ (w073643 τ'), ← Matrix.mul_add, add_comm, e2]
  congr 2
  · rw [fromRows_zero, Matrix.mul_zero, Matrix.mul_zero, h]
  · rw [fromRows_zero, Matrix.mul_zero, fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_one, e2, Matrix.mul_zero,
      zero_add, zero_add]
  · rw [fromRows_zero, Matrix.mul_zero, Matrix.mul_zero, fromRows_mul, fromRows_mul, Matrix.zero_mul, Matrix.zero_mul,
      e1, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc _ γ, h, Matrix.mul_assoc _ (w073643 τ')]
  · rw [fromRows_zero, Matrix.mul_zero, zero_add, fromBlocks_mul_fromRows, fromRows_mul, w694113]
    ext (i | i) j
    · simp; ring
    · simp

theorem w022448 {G : ℕ} (A : v460876 G ℂ) (T : w300491 G) :
    A * w073643 T = fromRows (A.toBlocks₁₁ * T + A.toBlocks₁₂) (A.toBlocks₂₁ * T + A.toBlocks₂₂) := by
  conv_lhs => rw [← fromBlocks_toBlocks A]
  rw [w073643, fromBlocks_mul_fromRows, Matrix.mul_one, Matrix.mul_one]

theorem w950836 {G : ℕ} {α : v460876 G ℚ} {T T' k k' : w300491 G} (hk : IsUnit k.det) (hk' : IsUnit k'.det)
    (h : α.map (Rat.cast : ℚ → ℂ) * w073643 T * k = w073643 T' * k') : w913766 α T = T' := by
  rw [w022448, w073643, fromRows_mul, fromRows_mul, Matrix.one_mul] at h
  obtain ⟨h1, h2⟩ := fromRows_inj h
  rw [← h2, det_mul] at hk'
  rw [← h2, ← Matrix.mul_assoc] at h1
  rw [w913766, ((isUnit_iff_isUnit_det k).2 hk).mul_right_cancel h1,
    mul_nonsing_inv_cancel_right _ _ (isUnit_of_mul_isUnit_left hk')]

theorem w551462 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : (J (Fin g) R).map f = J (Fin g) S := by
  ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]

theorem w255468 (γ : v460876 g ℚ) (b : w772616 g r ℚ) (c : w599178 r ℚ) (f : ℚ →+* ℂ) :
    (v453658 γ b c).map f = v453658 (γ.map f) (b.map f) (c.map f) := by
  rw [v453658, v453658, ← w551462 f, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul]
  generalize bᵀ * J (Fin g) ℚ * γ = A
  generalize bᵀ * J (Fin g) ℚ * b = B
  ext i j
  obtain ⟨x, rfl⟩ := (w694113 g r).surjective i
  obtain ⟨y, rfl⟩ := (w694113 g r).surjective j
  rcases x with i | i | i <;> rcases y with j | j | j <;> simp [w683382, one_apply, apply_ite (Rat.cast : ℚ → ℂ)]

theorem w672237 (w079641 : v972529) (w066881 : w867821) {τ : w300491 g} (hτ : τ ∈ w499241 g) (v : w772616 g r ℝ) (s : w300491 r) {γ : v460876 g ℚ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℚ) (b : w772616 g r ℚ) (c : w599178 r ℚ) : w913766 (v453658 γ b c) (v749107 τ v s) =
      v749107 (w913766 γ τ) (toR γ * v + w343542 b) (s + v708981 (w343542 c + (2 : ℝ)⁻¹ • w601501 (w343542 b) (toR γ * v))) := by
  have hs := (((w079641 g).2.2.2 γ hγ).2 τ hτ).1
  have hd : IsUnit ((γ.map (Rat.cast : ℚ → ℂ)).toBlocks₂₁ * τ + (γ.map (Rat.cast : ℚ → ℂ)).toBlocks₂₂).det := by
    by_contra hc
    have h := hs.2.det_pos
    rw [w913766, nonsing_inv_apply_not_isUnit _ hc, Matrix.mul_zero, Matrix.map_zero _ zero_im] at h
    rcases isEmpty_or_nonempty (Fin g) with h0 | h0
    · exact hc (by rw [det_isEmpty]; exact isUnit_one)
    · exact h.ne' det_zero
  have h1 : γ.map (Rat.castHom ℂ) * w073643 τ = w073643 (w913766 γ τ) *
      ((γ.map (Rat.cast : ℚ → ℂ)).toBlocks₂₁ * τ + (γ.map (Rat.cast : ℚ → ℂ)).toBlocks₂₂) := by
    rw [w022448, w073643, fromRows_mul, Matrix.one_mul, w913766, nonsing_inv_mul_cancel_right _ _ hd]; rfl
  have h2 : γ.map (Rat.castHom ℂ) ∈ symplecticGroup (Fin g) ℂ := by
    rw [SymplecticGroup.mem_iff, ← w551462 (Rat.castHom ℂ), ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul,
      SymplecticGroup.mem_iff.1 hγ]
  have hk : ∀ (d : w300491 g) (u : Matrix (Fin g) (Fin r) ℂ), IsUnit d.det → IsUnit (w949345 (fromBlocks d u 0 1)).det :=
    fun d u h => by rwa [w949345, det_reindex_self, det_fromBlocks_zero₂₁, det_one, mul_one]
  have q : ∀ {m n : Type} (A : Matrix m n ℚ), v708981 (w343542 A) = A.map (Rat.castHom ℂ) := fun A => by
    ext i j; simp [v708981, w343542]
  have w087246 : v708981 (toR γ * v) = γ.map (Rat.castHom ℂ) * v708981 v := by rw [w203413, ← q]; rfl
  have w105579 : v708981 (w601501 (w343542 b) (toR γ * v)) = w601501 (b.map (Rat.castHom ℂ)) (γ.map (Rat.castHom ℂ) * v708981 v) := by
    rw [← w087246, ← q, w601501, w601501, ← w551462 ofRealHom]
    generalize toR γ * v = w
    refine (Matrix.map_sub _ ofReal_sub _ _).trans ?_
    rw [← v708981, ← v708981, w203413, w203413, w203413, w203413]
    rfl
  refine w950836 (hk 1 (v708981 v.toRows₂) (by simp)) (hk _ (v708981 (toR γ * v + w343542 b).toRows₂) hd) ?_
  rw [Matrix.mul_assoc, ← v761929 hτ.1 ((Matrix.one_mul _).trans (Matrix.mul_one _).symm), ← v761929 hs.1 h1,
    ← Matrix.mul_assoc, show (v453658 γ b c).map (Rat.cast : ℚ → ℂ) = _ from w255468 γ b c (Rat.castHom ℂ),
    (((w066881 g r).1 ℂ).2.2 _ h2 _ _).2.1, Matrix.mul_one, ← w105579, ← w087246, ← q b, ← q c]
  congr 2 <;> ext i j <;> simp [v708981] <;> ring

theorem w523497 (w066881 : w867821) (γ : w467740 (g + r)) (h : w419489 γ) (T : w300491 (g + r)) :
    (den γ.1 T).det = (den (w769232 γ.1) (v918804 T)).det := by
  obtain ⟨-, γ₀, b, c, -, e⟩ := (w066881 g r).2.2.1 γ h
  have k : ∀ x y, ((γ.1 (w694113 g r x) (w694113 g r y) : ℤ) : ℚ) = _ := fun x y => congrFun (congrFun e (w694113 g r x)) (w694113 g r y)
  have h1 : ∀ i j, γ.1 (.inr (Fin.castAdd r i)) (.inl (Fin.natAdd g j)) = 0 := fun i j =>
    Int.cast_injective (α := ℚ) ((k (.inl (.inr i)) (.inr (.inl j))).trans (by simp [v453658, w683382]))
  have h2 : ∀ i j, γ.1 (.inr (Fin.natAdd g i)) (.inl (Fin.castAdd r j)) = 0 := fun i j =>
    Int.cast_injective (α := ℚ) ((k (.inr (.inr i)) (.inl (.inl j))).trans (by simp [v453658, w683382]))
  have h3 : ∀ i j, γ.1 (.inr (Fin.natAdd g i)) (.inl (Fin.natAdd g j)) = 0 := fun i j =>
    Int.cast_injective (α := ℚ) ((k (.inr (.inr i)) (.inr (.inl j))).trans (by simp [v453658, w683382]))
  have h4 : ∀ i j, γ.1 (.inr (Fin.natAdd g i)) (.inr (Fin.castAdd r j)) = 0 := fun i j =>
    Int.cast_injective (α := ℚ) ((k (.inr (.inr i)) (.inl (.inr j))).trans (by simp [v453658, w683382]))
  have h5 : ∀ i j, γ.1 (.inr (Fin.natAdd g i)) (.inr (Fin.natAdd g j)) = if i = j then 1 else 0 := fun i j =>
    Int.cast_injective (α := ℚ) ((k (.inr (.inr i)) (.inr (.inr j))).trans (by simp [v453658, w683382, one_apply]))
  have e1 : den γ.1 T = w949345 (fromBlocks (den (w769232 γ.1) (v918804 T)) (w476996 (den γ.1 T)) 0 1) := w118779 fun x y => by
    rw [w697239]
    rcases x with i | i <;> rcases y with j | j
    · simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Fin.sum_univ_add, h1, w769232, v918804]
    · rfl
    · simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Fin.sum_univ_add, h2, h3, h4]
    · simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Fin.sum_univ_add, h2, h3, h5, one_apply]
  rw [e1, w949345, det_reindex_self, det_fromBlocks_zero₂₁, det_one, mul_one]

theorem v046139 : ContinuousOn w340883 (w982834 g r) ∧ ContinuousOn w833695 (w982834 g r) := by
  have t : Continuous fun T : w982834 g r => v918804 T.1 := continuous_subtype_val.matrix_submatrix _ _
  have z : Continuous fun T : w982834 g r => w476996 T.1 := continuous_subtype_val.matrix_submatrix _ _
  have w : Continuous fun T : w982834 g r => v599993 T.1 := continuous_subtype_val.matrix_submatrix _ _
  have y := t.matrix_map continuous_im
  have y' : Continuous fun T : w982834 g r => ((v918804 T.1).map im)⁻¹ := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (y.matrix_det.inv₀ fun T => T.2.2.2.det_pos.ne').smul y.matrix_adjugate
  have u := y'.matrix_mul (z.matrix_map continuous_im)
  have v : Continuous fun T : w982834 g r => w340883 T.1 := continuous_matrix fun i j => by
    rcases i with i | i
    · exact ((z.matrix_map continuous_re).matrix_elem i j).sub
        (((t.matrix_map continuous_re).matrix_mul u).matrix_elem i j)
    · exact (u.matrix_elem i j).neg
  have v2 : Continuous fun T : w982834 g r => v708981 (w340883 T.1).toRows₂ :=
    continuous_matrix fun i j => continuous_ofReal.comp (v.matrix_elem (.inr i) j)
  have s1 : Continuous fun T : w982834 g r => (v708981 (w340883 T.1).toRows₂)ᵀ * w476996 T.1 + (w476996 T.1)ᵀ * v708981 (w340883 T.1).toRows₂ :=
    (v2.matrix_transpose.matrix_mul z).add (z.matrix_transpose.matrix_mul v2)
  exact ⟨continuousOn_iff_continuous_restrict.2 v,
    continuousOn_iff_continuous_restrict.2 (w.add (s1.const_smul (2 : ℂ)⁻¹))⟩

theorem w705074 : Continuous fun p : w300491 g × w772616 g r ℝ × w300491 r => v749107 p.1 p.2.1 p.2.2 := by
  have v0 : Continuous fun p : w300491 g × w772616 g r ℝ × w300491 r => p.2.1 := continuous_snd.fst
  have v1 : Continuous fun p : w300491 g × w772616 g r ℝ × w300491 r => (v708981 p.2.1).toRows₁ :=
    continuous_matrix fun i j => continuous_ofReal.comp (v0.matrix_elem (.inl i) j)
  have v2 : Continuous fun p : w300491 g × w772616 g r ℝ × w300491 r => v708981 p.2.1.toRows₂ :=
    continuous_matrix fun i j => continuous_ofReal.comp (v0.matrix_elem (.inr i) j)
  have z : Continuous fun p : w300491 g × w772616 g r ℝ × w300491 r => w805591 p.1 * v708981 p.2.1 := by
    simp only [w755744]
    exact v1.sub (continuous_fst.matrix_mul v2)
  have s1 : Continuous fun p : w300491 g × w772616 g r ℝ × w300491 r =>
      (v708981 p.2.1.toRows₂)ᵀ * (w805591 p.1 * v708981 p.2.1) + (w805591 p.1 * v708981 p.2.1)ᵀ * v708981 p.2.1.toRows₂ :=
    (v2.matrix_transpose.matrix_mul z).add (z.matrix_transpose.matrix_mul v2)
  have s2 : Continuous fun p : w300491 g × w772616 g r ℝ × w300491 r => p.2.2 - (2 : ℂ)⁻¹ •
      ((v708981 p.2.1.toRows₂)ᵀ * (w805591 p.1 * v708981 p.2.1) + (w805591 p.1 * v708981 p.2.1)ᵀ * v708981 p.2.1.toRows₂) :=
    continuous_snd.snd.sub (s1.const_smul (2 : ℂ)⁻¹)
  exact (continuous_fst.matrix_fromBlocks z z.matrix_transpose s2).matrix_reindex _ _

theorem w288720 (w079641 : v972529) (m1 : w819929) (w066881 : w867821) : w907858 := by
  intro g r
  have h0 : ∀ T ∈ w982834 g r, v749107 (v918804 T) (w340883 T) (w833695 T) = T := fun T hT => by
    have := w931863 hT 0
    rw [add_zero, v394629, fromBlocks_zero, reindex_apply, submatrix_zero, Pi.zero_apply, Pi.zero_apply, add_zero] at this
    exact this.symm
  have h1 : ∀ T ∈ w982834 g r, (w833695 T).IsSymm := fun T hT => (hT.1.submatrix _).add (w902898 _ _)
  refine ⟨fun T hT => ⟨h0 T hT, h1 T hT, w507865 hT, w931863 hT⟩, fun τ hτ v s hs => ?_, w523497 w066881, v046139.1, v046139.2,
    w705074, fun c hc T hT => ?_⟩
  · obtain ⟨a1, a2, a3, w560602⟩ := w647835 hτ v hs
    exact ⟨a1, a2, a3, w560602, fun γ hγ b c _ => w672237 w079641 w066881 hτ v s hγ b c⟩
  obtain ⟨γ₀, hr⟩ := hc (v918804 T) hT.2
  obtain ⟨b, hb⟩ : ∃ b : w772616 g r ℤ, ∀ i j, |(toR (v886128 γ₀.1) * w340883 T + w343542 (b.map Int.cast)) i j| ≤ 1 :=
    ⟨Matrix.of fun i j => -round ((toR (v886128 γ₀.1) * w340883 T) i j), fun i j => by
      simp only [w343542, Matrix.add_apply, Matrix.map_apply, Matrix.of_apply, Rat.cast_intCast, Int.cast_neg, Rat.cast_neg,
        ← sub_eq_add_neg]
      exact (abs_sub_round _).trans (by norm_num)⟩
  have hk : ((2 : ℝ)⁻¹ • w601501 (w343542 (b.map Int.cast)) (toR (v886128 γ₀.1) * w340883 T)).IsSymm :=
    ((m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.smul _
  obtain ⟨γ, h, s, e, hx⟩ := (w066881 g r).2.2.2 γ₀ b _ (((h1 T hT).map re).add hk)
  have hs : s.IsSymm := by
    obtain ⟨γ', -, b', s', hs', e'⟩ := (((w066881 g r).1 ℚ).1 _).1 ((w066881 g r).2.2.1 γ h).1
    have k := fun x y => congrFun (congrFun (e.symm.trans e') (w694113 g r x)) (w694113 g r y)
    obtain rfl : b.map Int.cast = b' := Matrix.ext fun i j => by
      simpa [v453658, w683382] using k (.inl i) (.inr (.inr j))
    rwa [show s = s' from Matrix.ext fun i j => by simpa [v453658, w683382] using k (.inr (.inl i)) (.inr (.inr j))]
  have w986238 := w672237 w079641 w066881 (τ := v918804 T) hT.2 (w340883 T) (w833695 T) ((w079641 g).2.1 γ₀).1 (b.map Int.cast) s
  rw [h0 T hT, ← e, ← (w079641 _).1, ← (w079641 _).1] at w986238
  obtain ⟨a1, a2, a3, w560602⟩ := w647835 hr.1 (toR (v886128 γ₀.1) * w340883 T + w343542 (b.map Int.cast))
    (s := w833695 T + v708981 (w343542 s + (2 : ℝ)⁻¹ • w601501 (w343542 (b.map Int.cast)) (toR (v886128 γ₀.1) * w340883 T)))
    ((h1 T hT).add (IsSymm.map ((hs.map _).add hk) ofReal))
  refine ⟨γ, h, ?_⟩
  rw [w986238]
  refine ⟨a1, by rwa [a2], by rwa [a3], fun i j => ?_⟩
  rw [w560602]
  refine le_trans (le_of_eq (congrArg abs ?_)) ((hx i j).trans (by norm_num))
  generalize (2 : ℝ)⁻¹ • w601501 (w343542 (b.map Int.cast)) (toR (v886128 γ₀.1) * w340883 T) = B
  simp only [v708981, w343542, Matrix.add_apply, Matrix.map_apply, add_re, ofReal_re]
  ring

end w228282.w939296
