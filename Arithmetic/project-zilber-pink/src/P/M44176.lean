import P.M58032

set_option autoImplicit false

open Matrix w810138

namespace w228282

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g r : ℕ}

theorem w162032 (i : Fin g) : w694113 g r (Sum.inl (Sum.inl i)) = Sum.inl (Fin.castAdd r i) := rfl
theorem w332521 (i : Fin g) : w694113 g r (Sum.inl (Sum.inr i)) = Sum.inr (Fin.castAdd r i) := rfl
theorem w388308 (j : Fin r) : w694113 g r (Sum.inr (Sum.inl j)) = Sum.inl (Fin.natAdd g j) := rfl
theorem w703147 (j : Fin r) : w694113 g r (Sum.inr (Sum.inr j)) = Sum.inr (Fin.natAdd g j) := rfl

theorem w398874 {R : Type} [Field R] (a : v460876 g R) (v : w772616 g r R) (v' : Matrix (Fin r) (w613553 g) R)
    (S c d : w599178 r R) (x y : w613553 g ⊕ (Fin r ⊕ Fin r)) :
    w683382 a v v' S c d (w694113 g r x) (w694113 g r y) = fromBlocks a (fromCols 0 v) (fromRows v' 0) (fromBlocks c S 0 d) x y := by
  simp [w683382, Matrix.reindex_apply]

theorem w042624 {R : Type} {A B : v460876 (g + r) R} (h : ∀ x y, A (w694113 g r x) (w694113 g r y) = B (w694113 g r x) (w694113 g r y)) :
    A = B := by
  ext i j
  obtain ⟨x, rfl⟩ := (w694113 g r).surjective i
  obtain ⟨y, rfl⟩ := (w694113 g r).surjective j
  exact h x y

theorem w986626 {R : Type} [Field R] (c c' t : R) (a a' : v460876 g R) (v v' : w772616 g r R) (S S' : w599178 r R) :
    v602622 c a v S + t • v602622 c' a' v' S' = v602622 (c + t * c') (a + t • a') (v + t • v') (S + t • S') := by
  refine w042624 fun x y => ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, v602622, w398874, smul_eq_mul]
  rcases x with x | x | x <;> rcases y with y | y | y
  all_goals
    try simp [Matrix.one_apply, Matrix.add_mul, Matrix.smul_mul]
  all_goals
    try (split_ifs <;> ring)
  all_goals
    try ring

theorem w170565 {R : Type} [Field R] (c : R) (a : v460876 g R) (v : w772616 g r R) (S : w599178 r R) :
    w769232 (v602622 c a v S) = a := by
  ext i j
  have hi : Sum.map (Fin.castAdd r) (Fin.castAdd r) i = w694113 g r (Sum.inl i) := by rcases i with i | i <;> rfl
  have hj : Sum.map (Fin.castAdd r) (Fin.castAdd r) j = w694113 g r (Sum.inl j) := by rcases j with j | j <;> rfl
  simp only [w769232, Matrix.submatrix_apply, hi, hj, v602622, w398874, fromBlocks_apply₁₁]

theorem w852343 {R : Type} [Field R] (p q : w772616 g r R) : (w601501 p q).IsSymm := by
  rw [Matrix.IsSymm, w601501, transpose_sub, transpose_mul, transpose_mul, transpose_mul, transpose_mul,
    transpose_transpose, transpose_transpose, J_transpose]
  first | (simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]; abel) | noncomm_ring

theorem w214789 {R : Type} [Field R] (c c' : R) (a a' : v460876 g R) (v v' : w772616 g r R) (S S' : w599178 r R) :
    v602622 c a v S = v602622 c' a' v' S' ↔ (r = 0 ∨ c = c') ∧ a = a' ∧ v = v' ∧ S = S' := by
  constructor
  · intro h
    have hE : ∀ x y, fromBlocks a (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) R)) 0) (fromBlocks (-c • 1) S 0 (c • 1)) x y =
        fromBlocks a' (fromCols 0 v') (fromRows (-(v'ᵀ * J (Fin g) R)) 0) (fromBlocks (-c' • 1) S' 0 (c' • 1)) x y :=
      fun x y => by
        have := congrFun (congrFun h (w694113 g r x)) (w694113 g r y)
        simpa only [v602622, w398874] using this
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_cases hr : r = 0
      · exact Or.inl hr
      · right
        have j : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
        have := hE (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inr j))
        simpa using this
    · ext i j; have := hE (Sum.inl i) (Sum.inl j); simpa using this
    · ext i j; have := hE (Sum.inl i) (Sum.inr (Sum.inr j)); simpa using this
    · ext i j; have := hE (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)); simpa using this
  · rintro ⟨hc, rfl, rfl, rfl⟩
    rcases hc with hr | rfl
    · subst hr
      refine w042624 fun x y => ?_
      simp only [v602622, w398874]
      rcases x with x | x | x <;> rcases y with y | y | y <;> first | rfl | exact x.elim0 | exact y.elim0
    · rfl

theorem w890791 {R : Type} [Field R] (A B : v460876 (g + r) R) (x y : w613553 g ⊕ (Fin r ⊕ Fin r)) :
    (A * B) (w694113 g r x) (w694113 g r y) = ∑ z : w613553 g ⊕ (Fin r ⊕ Fin r), A (w694113 g r x) (w694113 g r z) * B (w694113 g r z) (w694113 g r y) := by
  rw [Matrix.mul_apply]
  exact (Fintype.sum_equiv (w694113 g r) _ _ fun z => rfl).symm

theorem w209119 {R : Type} [Field R] (X Y : Matrix (w613553 g ⊕ (Fin r ⊕ Fin r)) (w613553 g ⊕ (Fin r ⊕ Fin r)) R) :
    reindex (w694113 g r) (w694113 g r) X * reindex (w694113 g r) (w694113 g r) Y = reindex (w694113 g r) (w694113 g r) (X * Y) := by
  simp only [reindex_apply, submatrix_mul_equiv]

theorem w768610 {R : Type} [Field R] (X Y : Matrix (w613553 g ⊕ (Fin r ⊕ Fin r)) (w613553 g ⊕ (Fin r ⊕ Fin r)) R) :
    reindex (w694113 g r) (w694113 g r) X - reindex (w694113 g r) (w694113 g r) Y = reindex (w694113 g r) (w694113 g r) (X - Y) := by
  ext i j; simp [reindex_apply]

theorem w974197 {R : Type} [Field R] (v : w772616 g r R) (w : Matrix (Fin r) (w613553 g) R) :
    fromCols (0 : w772616 g r R) v * fromRows w (0 : Matrix (Fin r) (w613553 g) R) = 0 := by
  ext i j; simp [Matrix.mul_apply, Fintype.sum_sum_type]

theorem w439053 {R : Type} [Field R] (a : v460876 g R) (v : w772616 g r R) :
    a * fromCols (0 : w772616 g r R) v = fromCols 0 (a * v) := by
  ext i (j | j) <;> simp [Matrix.mul_apply]

theorem w294796 {R : Type} [Field R] (v : w772616 g r R) (P Q D : w599178 r R) :
    fromCols (0 : w772616 g r R) v * fromBlocks P Q 0 D = fromCols 0 (v * D) := by
  ext i (j | j) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]

theorem w894715 {R : Type} [Field R] (w : Matrix (Fin r) (w613553 g) R) (a : v460876 g R) :
    fromRows w (0 : Matrix (Fin r) (w613553 g) R) * a = fromRows (w * a) 0 := by
  ext (i | i) j <;> simp [Matrix.mul_apply]

theorem w658445 {R : Type} [Field R] (P Q D : w599178 r R) (w : Matrix (Fin r) (w613553 g) R) :
    fromBlocks P Q 0 D * fromRows w (0 : Matrix (Fin r) (w613553 g) R) = fromRows (P * w) 0 := by
  ext (i | i) j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]

theorem w669807 {R : Type} [Field R] (w : Matrix (Fin r) (w613553 g) R) (v : w772616 g r R) :
    fromRows w (0 : Matrix (Fin r) (w613553 g) R) * fromCols (0 : w772616 g r R) v = fromBlocks 0 (w * v) 0 0 := by
  ext (i | i) (j | j) <;> simp [Matrix.mul_apply]

theorem w074129 {R : Type} [Field R] (c c' : R) (a a' : v460876 g R) (v v' : w772616 g r R) (S S' : w599178 r R)
    (ha : w238469 a) (ha' : w238469 a') :
    v602622 c a v S * v602622 c' a' v' S' - v602622 c' a' v' S' * v602622 c a v S =
      v602622 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (w601501 v v' + (2 * c') • S - (2 * c) • S') := by
  have w112085 : aᵀ * J (Fin g) R = -(J (Fin g) R * a) := eq_neg_of_add_eq_zero_left ha
  have w459035 : a'ᵀ * J (Fin g) R = -(J (Fin g) R * a') := eq_neg_of_add_eq_zero_left ha'
  have w257914 : -(vᵀ * J (Fin g) R) * a' + (-c) • -(v'ᵀ * J (Fin g) R) -
      (-(v'ᵀ * J (Fin g) R) * a + (-c') • -(vᵀ * J (Fin g) R)) =
      -((a * v' - a' * v + c' • v - c • v')ᵀ * J (Fin g) R) := by
    simp only [transpose_sub, transpose_add, transpose_smul, transpose_mul, Matrix.sub_mul, Matrix.add_mul,
      Matrix.smul_mul, Matrix.mul_assoc, w112085, w459035, Matrix.neg_mul, Matrix.mul_neg, smul_neg, neg_smul]
    first | module | abel | noncomm_ring
  show reindex (w694113 g r) (w694113 g r) _ * reindex (w694113 g r) (w694113 g r) _ - reindex (w694113 g r) (w694113 g r) _ * reindex (w694113 g r) (w694113 g r) _ =
    reindex (w694113 g r) (w694113 g r) _
  rw [w209119, w209119, w768610]
  congr 1
  simp only [fromBlocks_multiply]
  rw [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  simp only [w974197, w439053, w294796, w894715, w658445, w669807, fromBlocks_multiply]
  congr 1
  · ext i j; simp; abel
  · ext i (j | j) <;> simp [Matrix.mul_smul] <;> ring
  · ext (i | i) j
    · have h1 := congrFun (congrFun w257914 i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul] at h1
      simp [Matrix.smul_mul] at h1 ⊢
      linear_combination h1
    · simp
  · ext (i | i) (j | j) <;> simp [w601501, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc] <;> ring

theorem w644093 {R : Type} [Field R] : v602622 (0 : R) (0 : v460876 g R) (0 : w772616 g r R) 0 = 0 := by
  refine w042624 fun x y => ?_
  simp only [v602622, w398874]
  rcases x with x | x | x <;> rcases y with y | y | y <;> simp

theorem w472337 {R : Type} [Field R] : w238469 (0 : v460876 g R) := by simp [w238469]

theorem w077728 {R : Type} [Field R] (t c : R) (a : v460876 g R) (v : w772616 g r R) (S : w599178 r R) :
    t • v602622 c a v S = v602622 (t * c) (t • a) (t • v) (t • S) := by
  have := w986626 0 c t 0 a 0 v 0 S
  rw [w644093, zero_add] at this
  rw [this]; simp

theorem w660401 (S : w599178 r ℚ) :
    fromBlocks 0 (reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 S)) 0 0 = v602622 (0 : ℚ) 0 (0 : w772616 g r ℚ) S := by
  refine w042624 fun x y => ?_
  simp only [v602622, w398874]
  rcases x with (x | x) | (x | x) <;> rcases y with (y | y) | (y | y) <;>
    simp [w162032, w332521, w388308, w703147, reindex_apply]

theorem w481775 (𝔲 : Sub r) (A : v460876 (g + r) ℚ) : A ∈ v482476 g 𝔲 ↔ ∃ S ∈ 𝔲, A = v602622 0 0 0 S := by
  let K : LieSubalgebra ℚ (v460876 (g + r) ℚ) :=
    { carrier := {A | ∃ S ∈ 𝔲, A = v602622 (0 : ℚ) 0 (0 : w772616 g r ℚ) S}
      add_mem' := by
        rintro _ _ ⟨S, hS, rfl⟩ ⟨S', hS', rfl⟩
        refine ⟨S + S', add_mem hS hS', ?_⟩
        have := w986626 (0 : ℚ) 0 1 (0 : v460876 g ℚ) 0 (0 : w772616 g r ℚ) 0 S S'
        simpa using this
      zero_mem' := ⟨0, zero_mem _, w644093.symm⟩
      smul_mem' := by
        rintro t _ ⟨S, hS, rfl⟩
        refine ⟨t • S, Submodule.smul_mem _ t hS, ?_⟩
        rw [w077728]; simp
      lie_mem' := by
        rintro _ _ ⟨S, hS, rfl⟩ ⟨S', hS', rfl⟩
        refine ⟨0, zero_mem _, ?_⟩
        rw [Ring.lie_def, w074129 _ _ _ _ _ _ _ _ w472337 w472337]
        simp [w601501] }
  have hK : v482476 g 𝔲 = K := by
    apply le_antisymm
    · refine LieSubalgebra.lieSpan_le.2 ?_
      rintro _ ⟨S, hS, rfl⟩
      exact ⟨S, hS, w660401 S⟩
    · rintro _ ⟨S, hS, rfl⟩
      rw [← w660401]
      exact LieSubalgebra.subset_lieSpan ⟨S, hS, rfl⟩
  rw [hK]; rfl

theorem w784524 (ε : Bool) (𝔥 : Lie g) (B : Submodule ℚ (w772616 g r ℚ)) (L : Sub r) (hT : w279396 𝔥 B L) :
    (∀ A, A ∈ mk ε 𝔥 B L ↔ ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔥, ∃ v ∈ B, ∃ S ∈ L, A = v602622 c a v S) ∧
      v918797 (mk ε 𝔥 B L) = 𝔥 ∧ v527400 (mk ε 𝔥 B L) = B ∧ v638756 (mk ε 𝔥 B L) = L := by
  obtain ⟨w217862, -, hav, w051119⟩ := hT
  let K : LieSubalgebra ℚ (v460876 (g + r) ℚ) :=
    { carrier := {A | ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔥, ∃ v ∈ B, ∃ S ∈ L, A = v602622 c a v S}
      add_mem' := by
        rintro _ _ ⟨c, hc, a, ha, v, w573381, S, hS, rfl⟩ ⟨c', hc', a', ha', v', hv', S', hS', rfl⟩
        refine ⟨c + c', fun h => by rw [hc h, hc' h, add_zero], a + a', add_mem ha ha', v + v', add_mem w573381 hv',
          S + S', add_mem hS hS', ?_⟩
        have := w986626 c c' 1 a a' v v' S S'
        simpa using this
      zero_mem' := ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, 0, zero_mem _, w644093.symm⟩
      smul_mem' := by
        rintro t _ ⟨c, hc, a, ha, v, w573381, S, hS, rfl⟩
        refine ⟨t * c, fun h => by rw [hc h, mul_zero], t • a, 𝔥.smul_mem t ha, t • v, Submodule.smul_mem _ t w573381,
          t • S, Submodule.smul_mem _ t hS, ?_⟩
        exact w077728 t c a v S
      lie_mem' := by
        rintro _ _ ⟨c, hc, a, ha, v, w573381, S, hS, rfl⟩ ⟨c', hc', a', ha', v', hv', S', hS', rfl⟩
        refine ⟨0, fun _ => rfl, a * a' - a' * a, ?_, a * v' - a' * v + c' • v - c • v', ?_,
          w601501 v v' + (2 * c') • S - (2 * c) • S', ?_, ?_⟩
        · have := 𝔥.lie_mem ha ha'
          rwa [Ring.lie_def] at this
        · exact sub_mem (add_mem (sub_mem (hav a ha v' hv') (hav a' ha' v w573381)) (Submodule.smul_mem _ _ w573381))
            (Submodule.smul_mem _ _ hv')
        · exact sub_mem (add_mem (w051119 v w573381 v' hv') (Submodule.smul_mem _ _ hS)) (Submodule.smul_mem _ _ hS')
        · rw [Ring.lie_def]
          exact w074129 c c' a a' v v' S S' (w217862 a ha) (w217862 a' ha') }
  have hK : mk ε 𝔥 B L = K := by
    apply le_antisymm
    · exact LieSubalgebra.lieSpan_le.2 fun A hA => hA
    · intro A hA
      exact LieSubalgebra.subset_lieSpan hA
  have hmem : ∀ A, A ∈ mk ε 𝔥 B L ↔ ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔥, ∃ v ∈ B, ∃ S ∈ L, A = v602622 c a v S := by
    intro A; rw [hK]; rfl
  refine ⟨hmem, ?_, ?_, ?_⟩
  · have w181343 : {a | v602622 (0 : ℚ) a (0 : w772616 g r ℚ) 0 ∈ mk ε 𝔥 B L} = (𝔥 : Set (v460876 g ℚ)) := by
      ext a
      simp only [Set.mem_setOf_eq, hmem, SetLike.mem_coe]
      constructor
      · rintro ⟨c, -, a', ha', v, -, S, -, h⟩
        rw [(w214789 _ _ _ _ _ _ _ _).1 h |>.2.1]; exact ha'
      · intro ha; exact ⟨0, fun _ => rfl, a, ha, 0, zero_mem _, 0, zero_mem _, rfl⟩
    show LieSubalgebra.lieSpan ℚ _ {a | v602622 (0 : ℚ) a (0 : w772616 g r ℚ) 0 ∈ mk ε 𝔥 B L} = 𝔥
    rw [w181343, LieSubalgebra.lieSpan_eq]
  · have w181343 : {v | v602622 (0 : ℚ) (0 : v460876 g ℚ) v 0 ∈ mk ε 𝔥 B L} = (B : Set (w772616 g r ℚ)) := by
      ext v
      simp only [Set.mem_setOf_eq, hmem, SetLike.mem_coe]
      constructor
      · rintro ⟨c, -, a', -, v', hv', S, -, h⟩
        rw [(w214789 _ _ _ _ _ _ _ _).1 h |>.2.2.1]; exact hv'
      · intro w573381; exact ⟨0, fun _ => rfl, 0, zero_mem _, v, w573381, 0, zero_mem _, rfl⟩
    show Submodule.span ℚ {v | v602622 (0 : ℚ) (0 : v460876 g ℚ) v 0 ∈ mk ε 𝔥 B L} = B
    rw [w181343, Submodule.span_eq]
  · have w181343 : {S | v602622 (0 : ℚ) (0 : v460876 g ℚ) (0 : w772616 g r ℚ) S ∈ mk ε 𝔥 B L} = (L : Set (w599178 r ℚ)) := by
      ext S
      simp only [Set.mem_setOf_eq, hmem, SetLike.mem_coe]
      constructor
      · rintro ⟨c, -, a', -, v', -, S', hS', h⟩
        rw [(w214789 _ _ _ _ _ _ _ _).1 h |>.2.2.2]; exact hS'
      · intro hS; exact ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, S, hS, rfl⟩
    show Submodule.span ℚ {S | v602622 (0 : ℚ) (0 : v460876 g ℚ) (0 : w772616 g r ℚ) S ∈ mk ε 𝔥 B L} = L
    rw [w181343, Submodule.span_eq]

def w746197 (g r : ℕ) (R : Type) [Field R] : Matrix (w613553 g ⊕ (Fin r ⊕ Fin r)) (w613553 g ⊕ (Fin r ⊕ Fin r)) R :=
  fromBlocks (J (Fin g) R) 0 0 (fromBlocks (0 : w599178 r R) (-1) 1 0)

theorem w476168 {R : Type} [Field R] (x y : w613553 g ⊕ (Fin r ⊕ Fin r)) :
    J (Fin (g + r)) R (w694113 g r x) (w694113 g r y) = w746197 g r R x y := by
  have w713276 : ∀ (i : Fin g) (j : Fin r), Fin.castAdd r i ≠ Fin.natAdd g j := fun i j h => by
    have := congrArg Fin.val h; simp at this; omega
  have hne' : ∀ (i : Fin g) (j : Fin r), Fin.natAdd g j ≠ Fin.castAdd r i := fun i j h => w713276 i j h.symm
  rcases x with (x | x) | (x | x) <;> rcases y with (y | y) | (y | y) <;>
    simp [w746197, J, w162032, w332521, w388308, w703147, Matrix.one_apply, w713276, hne']

theorem w635082 {R : Type} [Field R] : J (Fin (g + r)) R = reindex (w694113 g r) (w694113 g r) (w746197 g r R) :=
  w042624 fun x y => by rw [w476168]; simp [reindex_apply]

theorem w159157 {R : Type} [Field R] (X : Matrix (w613553 g ⊕ (Fin r ⊕ Fin r)) (w613553 g ⊕ (Fin r ⊕ Fin r)) R) :
    w238469 (reindex (w694113 g r) (w694113 g r) X) ↔ Xᵀ * w746197 g r R + w746197 g r R * X = 0 := by
  unfold w238469
  rw [w635082, transpose_reindex, w209119, w209119]
  constructor
  · intro h
    have h2 : reindex (w694113 g r) (w694113 g r) (Xᵀ * w746197 g r R + w746197 g r R * X) = reindex (w694113 g r) (w694113 g r) 0 := by
      have e0 : (reindex (w694113 g r) (w694113 g r)) (0 : Matrix (w613553 g ⊕ (Fin r ⊕ Fin r)) (w613553 g ⊕ (Fin r ⊕ Fin r)) R) = 0 := by
        ext i j; simp [reindex_apply]
      rw [e0, ← h]; ext i j; simp [reindex_apply]
    exact (reindex (w694113 g r) (w694113 g r)).injective h2
  · intro h
    have h2 : reindex (w694113 g r) (w694113 g r) (Xᵀ * w746197 g r R) + reindex (w694113 g r) (w694113 g r) (w746197 g r R * X) =
        reindex (w694113 g r) (w694113 g r) (Xᵀ * w746197 g r R + w746197 g r R * X) := by ext i j; simp [reindex_apply]
    rw [h2, h]; ext i j; simp [reindex_apply]

theorem w798296 {R : Type} [Field R] (c : R) (a : v460876 g R) (v : w772616 g r R) (S : w599178 r R)
    (ha : w238469 a) (hS : S.IsSymm) : w238469 (v602622 c a v S) := by
  have w513829 : ∀ m i, J (Fin g) R m i = -J (Fin g) R i m := fun m i => by
    have := congrFun (congrFun (J_transpose (Fin g) R) i) m
    simpa using this
  show w238469 (reindex (w694113 g r) (w694113 g r) _)
  rw [w159157, w746197, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add]
  rw [show (0 : Matrix (w613553 g ⊕ (Fin r ⊕ Fin r)) (w613553 g ⊕ (Fin r ⊕ Fin r)) R) = fromBlocks 0 0 0 0 from
    fromBlocks_zero.symm]
  congr 1
  · simpa [w238469] using ha
  · ext i (j | j)
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
      have hJ' : ∀ m, J (Fin g) R m i = -J (Fin g) R i m := fun m => w513829 m i
      simp only [hJ', mul_neg, Finset.sum_neg_distrib]
      simp only [mul_comm (J (Fin g) R i _)]
      ring
  · ext (i | i) j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] <;> ring
  · have hS' : ∀ i j, S j i = S i j := fun i j => by
      have := congrFun (congrFun hS i) j; simpa using this
    ext (i | i) (j | j) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, hS', eq_comm] <;> ring

theorem w473882 {R : Type} [Field R] (M : v460876 (g + r) R) (j : Fin r) (x : w613553 g ⊕ (Fin r ⊕ Fin r)) :
    (M *ᵥ low R g j) (w694113 g r x) = M (w694113 g r x) (w694113 g r (Sum.inr (Sum.inl j))) := by
  simp [Matrix.mulVec, dotProduct, low, Pi.single_apply, w388308]

theorem w411701 {R : Type} [Field R] (c : R) (a : v460876 g R) (v : w772616 g r R) (S : w599178 r R) (j : Fin r) :
    v602622 c a v S *ᵥ low R g j = -c • low R g j := by
  funext i
  obtain ⟨x, rfl⟩ := (w694113 g r).surjective i
  rw [w473882, Pi.smul_apply, smul_eq_mul]
  have hl : low R g j (w694113 g r x) = if x = Sum.inr (Sum.inl j) then 1 else 0 := by
    rw [show low R g j = Pi.single (w694113 g r (Sum.inr (Sum.inl j))) 1 from rfl, Pi.single_apply]
    simp only [(w694113 g r).injective.eq_iff]
  rw [hl]
  simp only [v602622, w398874]
  rcases x with x | x | x <;> simp [Matrix.one_apply, eq_comm] <;> (try (split_ifs <;> simp))

theorem w450650 {R : Type} [Field R] (A : v460876 (g + r) R) (c : R) (hA : w238469 A)
    (w800715 : ∀ j, A *ᵥ low R g j = -c • low R g j) : ∃ a v S, w238469 a ∧ S.IsSymm ∧ A = v602622 c a v S := by
  have w513829 : ∀ m i, J (Fin g) R m i = -J (Fin g) R i m := fun m i => by
    have := congrFun (congrFun (J_transpose (Fin g) R) i) m
    simpa using this
  set X : Matrix (w613553 g ⊕ (Fin r ⊕ Fin r)) (w613553 g ⊕ (Fin r ⊕ Fin r)) R := A.submatrix (w694113 g r) (w694113 g r) with hX
  have w611673 : A = reindex (w694113 g r) (w694113 g r) X := by ext i j; simp [hX, reindex_apply]
  have w217862 : Xᵀ * w746197 g r R + w746197 g r R * X = 0 := (w159157 X).1 (w611673 ▸ hA)
  have hcol : ∀ x j, X x (Sum.inr (Sum.inl j)) = if x = Sum.inr (Sum.inl j) then -c else 0 := fun x j => by
    have h1 := congrFun (w800715 j) (w694113 g r x)
    rw [w473882, Pi.smul_apply, smul_eq_mul] at h1
    have hl : low R g j (w694113 g r x) = if x = Sum.inr (Sum.inl j) then 1 else 0 := by
      rw [show low R g j = Pi.single (w694113 g r (Sum.inr (Sum.inl j))) 1 from rfl, Pi.single_apply]
      simp only [(w694113 g r).injective.eq_iff]
    rw [hl] at h1
    simp only [hX, Matrix.submatrix_apply]
    rw [h1]; split_ifs <;> simp
  rw [← Matrix.fromBlocks_toBlocks X, w746197, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_add] at w217862
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at w217862
  rw [show (0 : Matrix (w613553 g ⊕ (Fin r ⊕ Fin r)) (w613553 g ⊕ (Fin r ⊕ Fin r)) R) = fromBlocks 0 0 0 0 from
    fromBlocks_zero.symm, Matrix.fromBlocks_inj] at w217862
  obtain ⟨e1, e2, -, w033666⟩ := w217862
  refine ⟨X.toBlocks₁₁, Matrix.of fun i j => X (Sum.inl i) (Sum.inr (Sum.inr j)),
    Matrix.of fun i j => X (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)), e1, ?_, ?_⟩
  · ext i j
    have h := congrFun (congrFun w033666 (Sum.inr i)) (Sum.inr j)
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Matrix.toBlocks₂₂] at h
    show X (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr i)) = X (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j))
    linear_combination -h
  · rw [w611673]
    show reindex (w694113 g r) (w694113 g r) X = reindex (w694113 g r) (w694113 g r) _
    congr 1
    ext (x | x | x) (y | y | y)
    · rfl
    · rw [hcol]; simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
    · rfl
    · have h := congrFun (congrFun e2 y) (Sum.inr x)
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂] at h
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
      have hJ' : ∀ m, J (Fin g) R y m = -J (Fin g) R m y := fun m => w513829 y m
      simp only [hJ', mul_neg, neg_mul, Finset.sum_neg_distrib] at h
      simp only [mul_comm (J (Fin g) R _ y)] at h ⊢
      linear_combination -h
    · rw [hcol]
      rcases eq_or_ne x y with rfl | hxy
      · simp [Matrix.one_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
      · simp [Matrix.one_apply, hxy, Ne.symm hxy, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
    · rfl
    · have h := congrFun (congrFun e2 y) (Sum.inl x)
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂, hcol] at h
      simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
      linear_combination h
    · rw [hcol]; simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
    · have h := congrFun (congrFun w033666 (Sum.inl x)) (Sum.inr y)
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Matrix.toBlocks₂₂, hcol] at h
      simp [Matrix.one_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
      split_ifs at h ⊢ <;> linear_combination -h

theorem w110170 : w819929 := by
  intro g r
  refine ⟨fun R _ c c' t a a' v v' S S' => ⟨w986626 c c' t a a' v v' S S', w214789 c c' a a' v v' S S',
    w170565 c a v S, w852343 v v', fun ha ha' => w074129 c c' a a' v v' S S' ha ha'⟩,
    fun R _ A c => ⟨fun h => w450650 A c h.1 h.2, ?_⟩, fun 𝔲 A => w481775 𝔲 A, fun ε 𝔥 B L hT => w784524 ε 𝔥 B L hT⟩
  rintro ⟨a, v, S, ha, hS, rfl⟩
  exact ⟨w798296 c a v S ha hS, w411701 c a v S⟩

end w228282
