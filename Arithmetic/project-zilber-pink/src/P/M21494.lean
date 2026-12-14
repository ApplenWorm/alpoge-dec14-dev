import P.M58032
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w228282.w556393
open Matrix Complex w810138 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {R : Type}
abbrev w850611 (g r : ℕ) (R : Type) := Matrix (Fin r) (w613553 g) R
def w069654 (a : v460876 g R) (u v : w772616 g r R) (w : w850611 g r R) (c S : w599178 r R) (x : w850611 g r R) (y d : w599178 r R) : v460876 (g + r) R :=
  reindex (w694113 g r) (w694113 g r) (fromBlocks a (fromCols u v) (fromRows w x) (fromBlocks c S y d))
variable (a a' : v460876 g R) (u v u' v' : w772616 g r R) (w w' x x' : w850611 g r R) (c S y d c' S' y' d' : w599178 r R)
theorem w254593 (p q) : w069654 a u v w c S x y d (w694113 g r p) (w694113 g r q) =
    fromBlocks a (fromCols u v) (fromRows w x) (fromBlocks c S y d) p q := by
  simp only [w069654, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
theorem w083734 {A B : v460876 (g + r) R} (h : ∀ p q, A (w694113 g r p) (w694113 g r q) = B (w694113 g r p) (w694113 g r q)) : A = B := by
  ext i j
  obtain ⟨p, rfl⟩ := (w694113 g r).surjective i
  obtain ⟨q, rfl⟩ := (w694113 g r).surjective j
  exact h p q
theorem w495333 : w069654 a u v w c S x y d = w069654 a' u' v' w' c' S' x' y' d' ↔
    a = a' ∧ (u = u' ∧ v = v') ∧ (w = w' ∧ x = x') ∧ c = c' ∧ S = S' ∧ y = y' ∧ d = d' := by
  simp only [w069654, EmbeddingLike.apply_eq_iff_eq, fromBlocks_inj, fromCols_ext_iff, fromRows_ext_iff]
theorem w648777 (A : v460876 (g + r) R) : ∃ a u v w c S x y d, A = w069654 a u v w c S x y d := by
  obtain ⟨B, rfl⟩ := (reindex (w694113 g r) (w694113 g r)).surjective A
  exact ⟨_, _, _, _, _, _, _, _, _, by
    rw [w069654, fromCols_toCols, fromRows_toRows, fromBlocks_toBlocks B.toBlocks₂₂, fromBlocks_toBlocks]⟩
theorem w068644 : (w069654 a u v w c S x y d)ᵀ = w069654 aᵀ wᵀ xᵀ uᵀ cᵀ yᵀ vᵀ Sᵀ dᵀ := w083734 fun p q => by
  rw [transpose_apply, w254593, w254593]
  rcases p with p | p | p <;> rcases q with q | q | q <;> rfl
theorem w411562 {R' : Type} (f : R → R') : (w069654 a u v w c S x y d).map f =
    w069654 (a.map f) (u.map f) (v.map f) (w.map f) (c.map f) (S.map f) (x.map f) (y.map f) (d.map f) := w083734 fun p q => by
  rw [map_apply, w254593, w254593]
  rcases p with p | p | p <;> rcases q with q | q | q <;> rfl
theorem w074309 : w769232 (w069654 a u v w c S x y d) = a := by
  ext (i | i) (j | j)
  exacts [w254593 _ _ _ _ _ _ _ _ _ (.inl (.inl i)) (.inl (.inl j)), w254593 _ _ _ _ _ _ _ _ _ (.inl (.inl i)) (.inl (.inr j)),
    w254593 _ _ _ _ _ _ _ _ _ (.inl (.inr i)) (.inl (.inl j)), w254593 _ _ _ _ _ _ _ _ _ (.inl (.inr i)) (.inl (.inr j))]
variable [CommRing R]
theorem w236334 : w069654 a u v w c S x y d * w069654 a' u' v' w' c' S' x' y' d' =
    w069654 (a * a' + (u * w' + v * x')) (a * u' + (u * c' + v * y')) (a * v' + (u * S' + v * d'))
      (w * a' + (c * w' + S * x')) (w * u' + (c * c' + S * y')) (w * v' + (c * S' + S * d'))
      (x * a' + (y * w' + d * x')) (x * u' + (y * c' + d * y')) (x * v' + (y * S' + d * d')) := w083734 fun p q => by
  rw [Matrix.mul_apply, ← (w694113 g r).sum_comp, w254593]
  simp only [w254593]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type (α₁ := Fin r)]
  rcases p with p | p | p <;> rcases q with q | q | q <;> rfl
theorem w904645 : (1 : v460876 (g + r) R) = w069654 1 0 0 0 1 0 0 0 1 := by simp [w069654]
theorem w289749 : J (Fin (g + r)) R = w069654 (J (Fin g) R) 0 0 0 0 (-1) 0 1 0 := w083734 fun p q => by
  have h : ∀ p q : Fin g ⊕ Fin r, (1 : Matrix (Fin (g + r)) (Fin (g + r)) R) (finSumFinEquiv p) (finSumFinEquiv q) =
      (1 : Matrix _ _ R) p q := fun p q => by simp only [one_apply, EmbeddingLike.apply_eq_iff_eq]
  rw [← fromBlocks_one] at h
  rw [w254593]
  rcases p with (p | p) | p | p <;> rcases q with (q | q) | q | q
  exacts [rfl, congrArg Neg.neg (h (.inl p) (.inl q)), rfl, (congrArg Neg.neg (h (.inl p) (.inr q))).trans neg_zero,
    h (.inl p) (.inl q), rfl, h (.inl p) (.inr q), rfl,
    rfl, (congrArg Neg.neg (h (.inr p) (.inl q))).trans neg_zero, rfl, congrArg Neg.neg (h (.inr p) (.inr q)),
    h (.inr p) (.inl q), rfl, h (.inr p) (.inr q), rfl]
theorem w027142 : (∀ j, w069654 a u v w c S x y d *ᵥ low R g j = low R g j) ↔ u = 0 ∧ c = 1 ∧ y = 0 := by
  have h : ∀ (A : v460876 (g + r) R) j p, (A *ᵥ low R g j) (w694113 g r p) = A (w694113 g r p) (w694113 g r (.inr (.inl j))) :=
    fun A j p => congrFun (mulVec_single_one A _) _
  have h1 : ∀ j, w069654 a u v w c S x y d *ᵥ low R g j = low R g j ↔ ∀ p,
      (w069654 a u v w c S x y d *ᵥ low R g j) (w694113 g r p) = (w069654 1 0 0 0 1 0 0 0 1 *ᵥ low R g j) (w694113 g r p) := fun j => by
    rw [← w904645, one_mulVec, funext_iff, (w694113 g r).surjective.forall]
  simp only [h1, h, w254593]
  refine ⟨fun h => ⟨Matrix.ext fun i j => h j (.inl i), Matrix.ext fun i j => h j (.inr (.inl i)),
    Matrix.ext fun i j => h j (.inr (.inr i))⟩, ?_⟩
  rintro ⟨rfl, rfl, rfl⟩ j (p | p | p) <;> rfl
theorem w312879 (α : v460876 (g + r) R) : (α ∈ symplecticGroup (Fin (g + r)) R ∧ ∀ j, α *ᵥ low R g j = low R g j) ↔
    ∃ a ∈ symplecticGroup (Fin g) R, ∃ v S, Sᵀ = S + vᵀ * J (Fin g) R * v ∧
      α = w069654 a 0 v (-(vᵀ * J (Fin g) R * a)) 1 S 0 0 1 := by
  simp only [SymplecticGroup.mem_iff']
  constructor
  · obtain ⟨a, u, v, w, c, S, x, y, d, rfl⟩ := w648777 α
    rintro ⟨h, h'⟩
    obtain ⟨rfl, rfl, rfl⟩ := (w027142 ..).1 h'
    simp only [w289749, w068644, w236334, w495333, transpose_zero, transpose_one, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, add_zero, zero_add, neg_eq_zero, neg_inj] at h
    obtain ⟨h1, -, ⟨rfl, h2⟩, -, rfl, -, h3⟩ := h
    simp only [transpose_zero, transpose_one, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
      neg_zero, add_zero] at h1 h2 h3
    refine ⟨a, h1, v, S, ?_, by rw [eq_neg_of_add_eq_zero_right h2]⟩
    rw [← add_assoc, add_neg_eq_zero] at h3
    rw [← h3, add_comm]
  · rintro ⟨a, h, v, S, hS, rfl⟩
    refine ⟨?_, (w027142 ..).2 ⟨rfl, rfl, rfl⟩⟩
    simp [w289749, w068644, w236334, w495333, h, hS, J_transpose, Matrix.mul_assoc aᵀ _ v]
theorem w764446 : (vᵀ * J (Fin g) R * v)ᵀ = -(vᵀ * J (Fin g) R * v) := by
  simp only [transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
end
theorem w885386 {R : Type} [Field R] (γ : v460876 g R) (b : w772616 g r R) (c : w599178 r R) : v453658 γ b c =
  w069654 γ 0 b (-(bᵀ * J (Fin g) R * γ)) 1 (c - (2 : R)⁻¹ • (bᵀ * J (Fin g) R * b)) 0 0 1 := rfl
theorem w113878 {R : Type} [Field R] (t : R) (a : v460876 g R) (v : w772616 g r R) (S : w599178 r R) : v602622 t a v S =
  w069654 a 0 v (-(vᵀ * J (Fin g) R)) (-t • 1) S 0 0 (t • 1) := rfl
theorem w026535 {k : Type} (v : w772616 g r ℤ) (X : Matrix (w613553 g) k ℤ) : (vᵀ * J (Fin g) ℤ * X).map (Int.cast : ℤ → ℚ) =
    (v.map (Int.cast : ℤ → ℚ))ᵀ * J (Fin g) ℚ * X.map (Int.cast : ℤ → ℚ) := by
  have w513829 : (J (Fin g) ℤ).map (Int.castRingHom ℚ) = J (Fin g) ℚ := by
    ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [← w513829]
  exact (Matrix.map_mul (f := Int.castRingHom ℚ)).trans
    (congrArg (· * X.map (Int.castRingHom ℚ)) (Matrix.map_mul (f := Int.castRingHom ℚ)))
theorem w345463 (a : v460876 g ℤ) (v : w772616 g r ℤ) (S : w599178 r ℤ) : v886128 (w069654 a 0 v (-(vᵀ * J (Fin g) ℤ * a)) 1 S 0 0 1) =
    v453658 (v886128 a) (v.map Int.cast) ((2 : ℚ)⁻¹ • (S + S + vᵀ * J (Fin g) ℤ * v).map Int.cast) := by
  rw [v886128, w411562, w885386, Matrix.map_neg _ Int.cast_neg, w026535, Matrix.map_add _ Int.cast_add,
    Matrix.map_add _ Int.cast_add, w026535]
  simp only [Matrix.map_zero _ Int.cast_zero, Matrix.map_one _ Int.cast_zero Int.cast_one]
  congr 1
  module

theorem w702562 : w867821 := by
  intro g r
  have h1 : ∀ (R : Type) [Field R] [CharZero R] (α : v460876 (g + r) R),
      (α ∈ symplecticGroup (Fin (g + r)) R ∧ ∀ j, α *ᵥ low R g j = low R g j) ↔
      ∃ γ ∈ symplecticGroup (Fin g) R, ∃ b c, c.IsSymm ∧ α = v453658 γ b c := fun R _ _ α => by
    rw [w312879]
    refine exists_congr fun γ => and_congr_right' (exists_congr fun b => ⟨?_, ?_⟩)
    · rintro ⟨S, h, rfl⟩
      refine ⟨S + (2 : R)⁻¹ • (bᵀ * J (Fin g) R * b), ?_, by rw [w885386, add_sub_cancel_right]⟩
      rw [IsSymm, transpose_add, transpose_smul, w764446, h]
      module
    · rintro ⟨c, h, rfl⟩
      refine ⟨_, ?_, w885386 γ b c⟩
      rw [transpose_sub, transpose_smul, w764446, h.eq]
      module
  refine ⟨fun R _ _ => ⟨h1 R, by simp [w885386, w904645], fun γ hγ b c => ?_⟩, ?_, fun γ hγ => ?_, fun γ b x hx => ?_⟩
  · have w271445 := SymplecticGroup.mem_iff'.1 hγ
    have w630743 : γᵀ * (J (Fin g) R * γ) = J (Fin g) R := by rwa [← Matrix.mul_assoc]
    have w367541 : ∀ {k : Type} (X : Matrix (w613553 g) k R), γᵀ * (J (Fin g) R * (γ * X)) = J (Fin g) R * X := fun X => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, w271445]
    refine ⟨w074309 .., fun γ' b' c' => ?_, fun t a v S ha => ?_⟩
    · simp only [w885386, w236334, w601501, transpose_add, transpose_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.neg_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, w367541, add_zero, zero_add]
      congr 1 <;> module
    · have hu := SymplecticGroup.symplectic_det hγ
      have a1 : γ * a * γ⁻¹ * γ = γ * a := nonsing_inv_mul_cancel_right _ _ hu
      generalize γ * a * γ⁻¹ = a' at a1 ⊢
      have a2 : a'ᵀ * J (Fin g) R = -(J (Fin g) R * a') := by
        have u1 := (isUnit_iff_isUnit_det _).2 hu
        refine u1.mul_left_inj.1 (((isUnit_transpose _).2 u1).mul_right_inj.1 ?_)
        rw [neg_mul, mul_neg, Matrix.mul_assoc (J _ _), a1, w367541, Matrix.mul_assoc, ← Matrix.mul_assoc γᵀ,
          ← transpose_mul, a1, transpose_mul, Matrix.mul_assoc, w630743]
        exact eq_neg_of_add_eq_zero_left ha
      have a3 : ∀ {k : Type} (X : Matrix (w613553 g) k R), a'ᵀ * (J (Fin g) R * X) = -(J (Fin g) R * (a' * X)) := fun X => by
        rw [← Matrix.mul_assoc, a2, Matrix.neg_mul, Matrix.mul_assoc]
      simp only [w885386, w113878, w236334, w601501, transpose_add, transpose_sub, transpose_smul, transpose_mul,
        Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_neg,
        Matrix.add_mul, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, w630743, a3, a1, add_zero,
        zero_add]
      congr 1 <;> module
  · refine ⟨⟨⟨⟨{γ | w419489 γ}, fun {γ δ} h h' j => ?_⟩, fun j => one_mulVec _⟩, fun {γ} h j => ?_⟩, fun _ => Iff.rfl⟩
    · rw [Submonoid.coe_mul, ← mulVec_mulVec, h', h]
    · conv_lhs => rw [← h j, mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel]
      exact one_mulVec _
  · obtain ⟨a, ha, v, S, hS, e⟩ := (w312879 γ.1).1 ⟨γ.2, hγ⟩
    have e' := e ▸ w345463 a v S
    refine ⟨(h1 ℚ _).2 ⟨_, ?_, _, _, IsSymm.smul (IsSymm.map ?_ _) _, e'⟩, ⟨a, ha⟩, v, _, by rw [e, w074309], e'⟩
    · have w513829 : (J (Fin g) ℤ).map (Int.castRingHom ℚ) = J (Fin g) ℚ := by
        ext (i | i) (j | j) <;> simp [J, one_apply]
      have := congrArg (·.map (Int.castRingHom ℚ)) (SymplecticGroup.mem_iff'.1 ha)
      simp only [Matrix.map_mul, w513829] at this
      exact SymplecticGroup.mem_iff'.2 this
    · rw [IsSymm, transpose_add, transpose_add, w764446, hS]
      abel
  · obtain ⟨K, hK⟩ : ∃ K, K = bᵀ * J (Fin g) ℤ * b := ⟨_, rfl⟩
    have w456038 : ∀ i j, K j i = -K i j := fun i j => congrFun (congrFun (hK ▸ w764446 b : Kᵀ = -K) i) j
    let n : Fin r → Fin r → ℤ := fun i j => -round (x i j + K i j / 2)
    let S : w599178 r ℤ := of fun i j => if i ≤ j then n i j else n j i + K j i
    obtain ⟨p1, p2⟩ := (w312879 _).2 ⟨γ.1, γ.2, b, S, Matrix.ext fun i j => by
      rw [← hK]
      show (if j ≤ i then n j i else n i j + K i j) = (if i ≤ j then n i j else n j i + K j i) + K i j
      have := w456038 i j
      split_ifs with a1 a2 a2
      · obtain rfl := le_antisymm a1 a2
        omega
      · omega
      · rfl
      · exact absurd (le_of_not_ge a1) a2, rfl⟩
    refine ⟨⟨_, p1⟩, p2, _, w345463 _ b S, fun i j => ?_⟩
    rw [← hK]
    simp only [S, n, Matrix.smul_apply, map_apply, Matrix.add_apply, of_apply, smul_eq_mul]
    split_ifs
    · convert abs_sub_round (x i j + K i j / 2) using 2
      push_cast
      ring
    · rw [w456038 j i, ← hx.apply i j]
      convert abs_sub_round (x j i + K j i / 2) using 2
      push_cast
      ring

end w228282.w556393
