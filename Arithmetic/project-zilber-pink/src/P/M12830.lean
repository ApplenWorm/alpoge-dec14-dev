import P.M84995

set_option autoImplicit false
noncomputable section
namespace w228282.w919769
open Matrix Complex w810138 w228282.w556393 Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {m n : Type} [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {K : Type} [Field K] [CharZero K]

theorem w329353 {A : Matrix m n K} : A ∈ w821985 K U ↔ ∀ φ : K →ₗ[ℚ] ℚ, A.map φ ∈ U := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨B, hB, rfl⟩ := hx
      intro φ
      convert U.smul_mem (φ 1) hB using 1
      ext i j
      simpa [mul_comm] using φ.map_smul (B i j) 1
    | zero => intro φ; simp
    | add x y _ _ a b => intro φ; rw [Matrix.map_add _ (map_add φ)]; exact U.add_mem (a φ) (b φ)
    | smul t x _ a => exact fun φ => a (φ ∘ₗ LinearMap.mulLeft ℚ t)
  · let b := Basis.ofVectorSpace ℚ K
    have e : A = ∑ k ∈ Finset.univ.biUnion fun p : m × n => (b.repr (A p.1 p.2)).support,
        b k • (A.map (b.coord k)).map Rat.cast := by
      ext i j
      refine (b.linearCombination_repr (A i j)).symm.trans ?_
      rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem
        (fun p : m × n => (b.repr (A p.1 p.2)).support) (Finset.mem_univ (i, j))) _ (by simp), Matrix.sum_apply]
      exact Finset.sum_congr rfl fun k _ => by simp [Rat.smul_def, mul_comm]
    exact e ▸ sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h _, rfl⟩)

theorem w167994 : finrank K (w821985 K U) = finrank ℚ U := by
  let b := finBasis ℚ U
  have e : w821985 K U = Submodule.span K (Set.range fun i => (b i).1.map (Rat.cast : ℚ → K)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨_, (b i).2, rfl⟩))
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t : _ → ℚ, ∑ i, t i • b i = ⟨A, hA⟩ := ⟨_, b.sum_repr _⟩
    refine (Submodule.mem_span_range_iff_exists_fun K).2 ⟨fun i => t i, ?_⟩
    ext i j
    simpa [Matrix.sum_apply] using congrArg (fun x : U => ((x.1 i j : ℚ) : K)) ht
  rw [e, finrank_span_eq_card, Fintype.card_fin]
  refine Fintype.linearIndependent_iff.2 fun t ht k => (forall_dual_apply_eq_zero_iff ℚ _).1 fun φ =>
    Fintype.linearIndependent_iff.1 b.linearIndependent (fun k => φ (t k)) (Subtype.ext ?_) k
  ext i j
  have := congrArg φ (congrFun (congrFun ht i) j)
  simp only [Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, mul_comm (t _), ← Rat.smul_def, map_sum,
    map_smul] at this
  simpa [Matrix.sum_apply, mul_comm] using this

theorem w085446 {x : Matrix m n ℝ} (h : x ∈ w821985 ℝ U) : v708981 x ∈ w821985 ℂ U :=
  w329353.2 fun φ => w329353.1 h (φ ∘ₗ ofRealAm.toLinearMap.restrictScalars ℚ)

theorem w923417 {X : Matrix m n ℂ} (h : X ∈ w821985 ℂ U) : X.map re ∈ w821985 ℝ U ∧ X.map im ∈ w821985 ℝ U :=
  ⟨w329353.2 fun φ => w329353.1 h (φ ∘ₗ reLm.restrictScalars ℚ), w329353.2 fun φ => w329353.1 h (φ ∘ₗ imLm.restrictScalars ℚ)⟩

theorem w741152 {x y : Matrix m n ℝ} : I • v708981 x - v708981 y ∈ w821985 ℂ U ↔ x ∈ w821985 ℝ U ∧ y ∈ w821985 ℝ U := by
  refine ⟨fun h => ⟨?_, neg_mem_iff.1 ?_⟩, fun h => sub_mem (Submodule.smul_mem _ _ (w085446 h.1)) (w085446 h.2)⟩
  · convert (w923417 h).2 using 1; ext; simp [v708981]
  · convert (w923417 h).1 using 1; ext; simp [v708981]

theorem w422927 {x : Matrix m n ℝ} : v708981 x ∈ w821985 ℂ U ↔ x ∈ w821985 ℝ U := ⟨fun h => (w923417 h).1, w085446⟩

omit [Fintype m] [Fintype n] [CharZero K] in
theorem w571453 {W : Type} [AddCommGroup W] [Module K W] (f : Matrix m n K →ₗ[K] W) {V : Submodule K W}
    (h : ∀ A ∈ U, f (A.map Rat.cast) ∈ V) {x : Matrix m n K} (hx : x ∈ w821985 K U) : f x ∈ V :=
  (Submodule.span_le.2 (by rintro _ ⟨A, hA, rfl⟩; exact h A hA) : _ ≤ V.comap f) hx
end

theorem w728194 {K K' : Type} [Field K] [Field K'] (f : K →+ K') (c : K) (a : v460876 g K) (v : w772616 g r K) (S : w599178 r K) :
    (v602622 c a v S).map f = v602622 (f c) (a.map f) (v.map f) (S.map f) := by
  ext x y
  obtain ⟨x, rfl⟩ := (w694113 g r).surjective x
  obtain ⟨y, rfl⟩ := (w694113 g r).surjective y
  rw [map_apply, v602622, v602622, w001122, w001122]
  rcases x with x | x | x <;> rcases y with (y | y) | y | y <;>
    simp [J, mul_apply, one_apply, Fintype.sum_sum_type, apply_ite f]

theorem w551462 {K K' : Type} [Field K] [Field K'] (f : K →+* K') : (J (Fin g) K).map f = J (Fin g) K' := by
  ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]

theorem w448506 {K K' : Type} [Field K] [Field K'] (f : K →+* K') (v w : w772616 g r K) :
    (w601501 v w).map f = w601501 (v.map f) (w.map f) := by
  simp only [w601501, Matrix.map_sub _ (map_sub f), Matrix.map_mul, w551462, transpose_map]

theorem w666946 {K K' : Type} [Field K] [Field K'] (f : K →+* K') {a : v460876 g K} (h : w238469 a) : w238469 (a.map f) := by
  have := congrArg (·.map f) h
  simpa only [w238469, Matrix.map_add _ (map_add f), Matrix.map_mul, w551462, transpose_map, Matrix.map_zero _ (map_zero f)] using this

theorem w242256 {a : v460876 g ℝ} (h : w238469 a) (v w : w772616 g r ℝ) : w601501 (a * v) w = -w601501 v (a * w) := by
  have e : aᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * a) := eq_neg_of_add_eq_zero_left h
  simp only [w601501, transpose_mul, Matrix.mul_assoc _ aᵀ, e, Matrix.mul_neg, Matrix.neg_mul]
  simp only [Matrix.mul_assoc]
  abel

def w358629 (T : w300491 (g + r)) : v460876 (g + r) ℂ →ₗ[ℂ] w300491 (g + r) where
  toFun A := w805591 T * A * w073643 T
  map_add' _ _ := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem w134181 {T : w300491 (g + r)} (hT : (w676138 T).det ≠ 0) (A : v460876 (g + r) ℂ) :
    w358629 T ⁅w779923 T, A⁆ = -(2 * I) • w358629 T A ∧ (w358629 T A = 0 → ⁅w779923 T, ⁅w779923 T, A⁆⁆ = (2 * I) • ⁅w779923 T, A⁆) := by
  have e : w779923 T * w676138 T = w676138 T * fromBlocks (I • 1) 0 0 (-I • 1) := nonsing_inv_mul_cancel_right _ _ hT.isUnit
  have can : ∀ {k : Type} {X Y : Matrix k (w613553 (g + r)) ℂ}, X * w676138 T = Y * w676138 T → X = Y := fun {k X Y} h => by
    rw [← mul_nonsing_inv_cancel_right _ X hT.isUnit, h, mul_nonsing_inv_cancel_right _ _ hT.isUnit]
  obtain ⟨X, hX⟩ : ∃ X, w676138 T = fromCols (w073643 T) X := ⟨_, rfl⟩
  rw [hX] at e can
  simp only [mul_fromCols, fromCols_ext_iff] at can
  rw [mul_fromCols, fromCols_mul_fromBlocks, fromCols_ext_iff] at e
  simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add] at e
  have z : w805591 T * w073643 T = 0 := by simp [w805591, w073643, fromCols_mul_fromRows]
  have e1 : w805591 T * w779923 T = -I • w805591 T := can (by
    simp only [Matrix.mul_assoc, e.1, e.2, Matrix.mul_smul, Matrix.smul_mul, z, smul_zero, and_self])
  generalize w779923 T = G at e e1
  refine ⟨?_, fun h => can ?_⟩
  · show w805591 T * (G * A - A * G) * w073643 T = -(2 * I) • (w805591 T * A * w073643 T)
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, e1, ← Matrix.mul_assoc, Matrix.mul_assoc _ G, e.1,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, ← sub_smul]
    congr 1
    ring
  have e2 : G * G = -1 := can (by
    simp only [Matrix.mul_assoc, e.1, e.2, Matrix.mul_smul, smul_smul]; simp)
  have w694113 : G * (A * w073643 T) = I • (A * w073643 T) := by
    have h1 : w805591 T * (A * w073643 T) = 0 := (Matrix.mul_assoc _ _ _).symm.trans h
    rw [← fromRows_toRows (A * w073643 T), w805591, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul,
      add_neg_eq_zero] at h1
    have h2 : A * w073643 T = w073643 T * (A * w073643 T).toRows₂ := by
      rw [w073643.eq_1 T, fromRows_mul, Matrix.one_mul, ← w073643.eq_1 T, ← h1, fromRows_toRows]
    rw [h2, ← Matrix.mul_assoc, e.1, Matrix.smul_mul]
  have w033666 : G * (G * (A * X)) = -(A * X) := by rw [← Matrix.mul_assoc, e2, Matrix.neg_mul, Matrix.one_mul]
  simp only [Ring.lie_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_assoc, e.1, e.2,
    Matrix.mul_smul, w694113, w033666]
  clear * -
  constructor
  · simp
  · match_scalars
    · linear_combination -I_mul_I
    · ring

end w228282.w919769
