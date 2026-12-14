import P.M16195

set_option autoImplicit false

noncomputable section
namespace w228282.w129794
open Matrix Complex w810138 Module w228282.w240050
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {R n : Type} [Field R]
def w882750 (p : Matrix (w613553 g) n R) (q t : Matrix (Fin r) n R) : Matrix (w613553 (g + r)) n R :=
  (fromRows p (fromRows q t)).submatrix (w694113 g r).symm id

omit [Field R] in
theorem w555407 (p : Matrix (w613553 g) n R) (q t : Matrix (Fin r) n R) (x y) :
    w882750 p q t (w694113 g r x) y = fromRows p (fromRows q t) x y := by simp [w882750]

omit [Field R] in
theorem w643723 {A B : Matrix (w613553 (g + r)) n R} (h : ∀ x y, A (w694113 g r x) y = B (w694113 g r x) y) : A = B := by
  ext i j
  obtain ⟨i, rfl⟩ := (w694113 g r).surjective i
  exact h i j

omit [Field R] in
theorem w895926 {p p' : Matrix (w613553 g) n R} {q t q' t' : Matrix (Fin r) n R} (h : w882750 p q t = w882750 p' q' t') :
    p = p' ∧ q = q' ∧ t = t' := by
  have k := fun x y => (w555407 p q t x y).symm.trans
    ((congrFun (congrFun h (w694113 g r x)) y).trans (w555407 p' q' t' x y))
  exact ⟨Matrix.ext fun x y => k (.inl x) y, Matrix.ext fun x y => k (.inr (.inl x)) y,
    Matrix.ext fun x y => k (.inr (.inr x)) y⟩

theorem w303301 (s : R) (p : Matrix (w613553 g) n R) (q t : Matrix (Fin r) n R) :
    s • w882750 p q t = w882750 (s • p) (s • q) (s • t) := w643723 fun x y => by
  rw [Matrix.smul_apply, w555407, w555407]
  rcases x with x | x | x <;> rfl

theorem w371192 (p p' : Matrix (w613553 g) n R) (q t q' t' : Matrix (Fin r) n R) :
    w882750 p q t + w882750 p' q' t' = w882750 (p + p') (q + q') (t + t') := w643723 fun x y => by
  rw [Matrix.add_apply, w555407, w555407, w555407]
  rcases x with x | x | x <;> rfl

theorem w480616 (a : v460876 g R) (v : w772616 g r R) (v' : Matrix (Fin r) (w613553 g) R) (S c d : w228282.w599178 r R)
    (p : Matrix (w613553 g) n R) (q t : Matrix (Fin r) n R) :
    w683382 a v v' S c d * w882750 p q t = w882750 (a * p + v * t) (v' * p + (c * q + S * t)) (d * t) := by
  rw [w683382, w882750, reindex_apply, submatrix_mul_equiv, fromBlocks_mul_fromRows, fromBlocks_mul_fromRows,
    fromCols_mul_fromRows, fromRows_mul, w882750]
  congr 1
  ext (x | x | x) y <;> simp

theorem w139653 (c : R) (a : v460876 g R) (v : w772616 g r R) (S : w228282.w599178 r R) (p : Matrix (w613553 g) n R) (q t : Matrix (Fin r) n R) :
    v602622 c a v S * w882750 p q t = w882750 (a * p + v * t) (-(vᵀ * J (Fin g) R * p) - c • q + S * t) (c • t) := by
  rw [v602622, w480616]
  simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.neg_mul, neg_smul, sub_eq_add_neg, add_assoc]

theorem w380625 (γ : v460876 g R) (b : w772616 g r R) (c : w228282.w599178 r R) (p : Matrix (w613553 g) n R) (q t : Matrix (Fin r) n R) :
    v453658 γ b c * w882750 p q t = w882750 (γ * p + b * t)
      (-(bᵀ * J (Fin g) R * γ * p) + (q + (c - (2 : R)⁻¹ • (bᵀ * J (Fin g) R * b)) * t)) t := by
  rw [v453658, w480616]
  simp only [Matrix.one_mul, Matrix.neg_mul]

theorem w755547 (p : w772616 g r R) : w601501 p 0 = 0 := map_zero (w176804 g r R p)
theorem w467256 (p : w772616 g r R) : w601501 0 p = 0 := by simp [w601501]

theorem w255468 {S : Type} [Field S] (f : R →+* S) (γ : v460876 g R) (b : w772616 g r R) (c : w228282.w599178 r R) :
    (v453658 γ b c).map f = v453658 (γ.map f) (b.map f) (c.map f) := by
  refine w116514 fun x y => ?_
  simp only [v453658, w683382, Matrix.map_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rw [← w551462 f, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul]
  generalize bᵀ * J (Fin g) R * γ = w
  generalize bᵀ * J (Fin g) R * b = w'
  rcases x with x | x | x <;> rcases y with y | y | y <;> simp [one_apply, apply_ite f, map_ofNat]

theorem v969558 {S : Type} [Field S] (f : R →+* S) {γ : v460876 g R} (h : γ ∈ symplecticGroup (Fin g) R) :
    γ.map f ∈ symplecticGroup (Fin g) S := by
  rw [SymplecticGroup.mem_iff] at h ⊢
  rw [← w551462 f, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, h]
end

theorem w136240 (i : Fin g) (j : Fin r) : Fin.castAdd r i ≠ Fin.natAdd g j := fun h => by
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

theorem w159541 {T : w300491 (g + r)} (h : T.IsSymm) :
    (w073643 T).submatrix id (Fin.castAdd r) = w882750 (w073643 (v918804 T)) (w476996 T)ᵀ 0 := w643723 fun x y => by
  rw [w555407]
  rcases x with (x | x) | x | x <;> simp [w073643, w694113, v918804, w476996, one_apply, h.apply, (w136240 _ _).symm]

theorem w018790 (T : w300491 (g + r)) : (w073643 T).submatrix id (Fin.natAdd g) =
    w882750 (fromRows (w476996 T) 0) (T.submatrix (Fin.natAdd g) (Fin.natAdd g)) 1 := w643723 fun x y => by
  rw [w555407]
  rcases x with (x | x) | x | x <;> simp [w073643, w694113, w476996, one_apply, w136240]

theorem w741476 (R : Type) [Field R] : (Matrix.of fun a j => low R g j a) = w882750 (0 : w772616 g r R) 1 0 :=
  w643723 fun x y => by
    rw [w555407]
    rcases x with (x | x) | x | x <;> simp [low, w694113, Pi.single_apply, one_apply, w136240]

theorem w001399 {n : Type} (p : Matrix (w613553 g) n ℂ) (q t : Matrix (Fin r) n ℂ) :
    w391106 (w882750 p q t) = w882750 (w391106 p) (w391106 q) (w391106 t) := w643723 fun x y => by
  rw [w391106, Matrix.map_apply, w555407, w555407]
  rcases x with x | x | x <;> rfl

theorem w919106 {m n : Type} (A : Matrix m n ℝ) : w391106 (v708981 A) = v708981 A := by ext; simp [w391106, v708981]

theorem w187445 {T : w300491 (g + r)} (h : T ∈ w982834 g r) : w476996 T = v708981 (w340883 T).toRows₁ - v918804 T * v708981 (w340883 T).toRows₂ := by
  have k := mul_nonsing_inv_cancel_left ((v918804 T).map im) ((w476996 T).map im)
    ((isUnit_iff_isUnit_det _).1 (show ((v918804 T).map im).PosDef from h.2.2).isUnit)
  rw [w340883, toRows₁_fromRows, toRows₂_fromRows]
  generalize ((v918804 T).map im)⁻¹ * (w476996 T).map im = V at k
  ext a b
  have := congrFun (congrFun k a) b
  apply Complex.ext
  · simp [v708981, Matrix.mul_apply]
  · simpa [v708981, Matrix.mul_apply] using this.symm

theorem w134996 (v : w772616 g r ℝ) : v708981 v = fromRows (v708981 v.toRows₁) (v708981 v.toRows₂) := by
  ext (i | i) j <;> rfl

theorem w737277 {n k : Type} (p q : Matrix (Fin g) n ℂ) (x y : Matrix (Fin g) k ℂ) :
    (fromRows p q)ᵀ * J (Fin g) ℂ * fromRows x y = qᵀ * x - pᵀ * y := by
  simp only [transpose_fromRows, J, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp [sub_eq_add_neg]

theorem w809457 {T : w300491 (g + r)} (h : T ∈ w982834 g r) : (v708981 (w340883 T))ᵀ * J (Fin g) ℂ * w073643 (v918804 T) = -(w476996 T)ᵀ := by
  rw [w187445 h, w134996 (w340883 T), w073643, w737277, transpose_sub, transpose_mul, (show (v918804 T).IsSymm from h.2.1).eq,
    Matrix.mul_one, neg_sub]

def U (T : w300491 (g + r)) : v460876 (g + r) ℂ := v453658 1 (v708981 (w340883 T)) (w833695 T)
def w353905 (T : w300491 (g + r)) : v460876 (g + r) ℂ := v602622 I (v708981 (w040329 (v918804 T))) (I • v708981 (w340883 T) - v708981 (w040329 (v918804 T) * w340883 T))
  ((2 * I) • w833695 T - (2 : ℂ)⁻¹ • v708981 (w601501 (w340883 T) (w040329 (v918804 T) * w340883 T)))

def w847787 (T : w300491 (g + r)) : v460876 (g + r) ℂ := v602622 I (v708981 (w040329 (v918804 T))) 0 0

theorem w838820 {n : Type} (T : w300491 (g + r)) (p : Matrix (w613553 g) n ℂ) (q t : Matrix (Fin r) n ℂ) :
    w847787 T * w882750 p q t = w882750 (v708981 (w040329 (v918804 T)) * p) (-I • q) (I • t) := by
  rw [w847787, w139653]
  simp

theorem w008929 {n : Type} (T : w300491 (g + r)) (p : Matrix (w613553 g) n ℂ) (q : Matrix (Fin r) n ℂ) :
    U T * w882750 p q 0 = w882750 p (q - (v708981 (w340883 T))ᵀ * J (Fin g) ℂ * p) 0 := by
  rw [U, w380625]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, neg_add_eq_sub]

theorem w342319 {T : w300491 (g + r)} (h : T ∈ w982834 g r) :
    U T * w882750 (-(w073643 (v918804 T) * v708981 (w340883 T).toRows₂) : w772616 g r ℂ) 0 (1 : w228282.w599178 r ℂ) =
      (w073643 T).submatrix id (Fin.natAdd g) := by
  rw [w018790]
  refine (w380625 1 (v708981 (w340883 T)) (w833695 T) _ 0 1).trans ?_
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, neg_neg, zero_add, ← Matrix.mul_assoc, w809457 h]
  congr 1
  · rw [w187445 h, w134996 (w340883 T), w073643, fromRows_mul]
    ext (i | i) j <;> simp [neg_add_eq_sub]
  · rw [w833695, w187445 h, w134996 (w340883 T), w737277]
    simp only [transpose_sub, transpose_mul, (show (v918804 T).IsSymm from h.2.1).eq, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.neg_mul, Matrix.mul_assoc]
    module

theorem w223932 (l1 : v804937) (w066881 : w867821) {T : w300491 (g + r)} (h : T ∈ w982834 g r) :
    U T * w847787 T = w353905 T * U T := by
  refine (((w066881 g r).1 ℂ).2.2 1 (one_mem _) _ _).2.2 I (v708981 (w040329 (v918804 T))) 0 0
    (w666946 ofRealHom ((l1 g).1 (v918804 T) h.2).2.1) |>.trans ?_
  refine congrArg (· * U T) (w496237 (by simp) ?_ ?_)
  · simp only [w203413, Matrix.one_mul, inv_one, Matrix.mul_one]
    abel
  · simp only [w203413, w472278, Matrix.one_mul, inv_one, Matrix.mul_one, w755547]
    abel

theorem w575689 (l1 : v804937) (w066881 : w867821) {T : w300491 (g + r)} (h : T ∈ w982834 g r) : w576305 T (w353905 T) := by
  have w506666 : v708981 (w040329 (v918804 T)) * w073643 (v918804 T) = I • w073643 (v918804 T) := (((l1 g).1 (v918804 T) h.2).2.2.2.2 _).2 rfl
  have w648953 : ∀ {n : Type} (μ : ℂ) (X : Matrix (w613553 (g + r)) n ℂ), w847787 T * X = μ • X →
      w353905 T * (U T * X) = μ • (U T * X) := fun μ X e => by
    rw [← Matrix.mul_assoc, ← w223932 l1 w066881 h, Matrix.mul_assoc, e, Matrix.mul_smul]
  have e1 := w648953 I (w882750 (w073643 (v918804 T)) 0 0) (by rw [w838820, w303301]; simp [w506666])
  have e2 := w648953 I (w882750 (-(w073643 (v918804 T) * v708981 (w340883 T).toRows₂) : w772616 g r ℂ) 0 (1 : w228282.w599178 r ℂ)) (by
    rw [w838820, w303301]
    simp [← Matrix.mul_assoc, w506666])
  have w694113 := w648953 (-I) (w882750 (w391106 (w073643 (v918804 T))) 0 0) (by
    have := congrArg w391106 w506666
    rw [w283938, w919106, w545258, conj_I] at this
    rw [w838820, w303301]
    simp [this])
  have w033666 := w648953 (-I) (w882750 (0 : w772616 g r ℂ) 1 0) (by rw [w838820, w303301]; simp)
  have k := congrArg w391106 (w809457 h)
  rw [w283938, w283938, show w391106 (v708981 (w340883 T))ᵀ = (v708981 (w340883 T))ᵀ from w919106 (w340883 T)ᵀ,
    show w391106 (J (Fin g) ℂ) = J (Fin g) ℂ from w551462 _] at k
  rw [w008929, w809457 h, zero_sub, neg_neg, ← w159541 h.1] at e1
  rw [w342319 h] at e2
  rw [w008929, k, show 0 - w391106 (-(w476996 T)ᵀ) = w391106 (w476996 T)ᵀ by ext; simp [w391106], ← w801728, ← w001399, ← w159541 h.1] at w694113
  rw [w008929, Matrix.mul_zero, sub_zero, ← w741476] at w033666
  refine ⟨?_, fun i => funext fun a => congrFun (congrFun w694113 a) i, fun j => funext fun a => congrFun (congrFun w033666 a) j⟩
  ext a b
  induction b using Fin.addCases with
  | left b => exact congrFun (congrFun e1 a) b
  | right b => exact congrFun (congrFun e2 a) b

def w536022 (T : w300491 (g + r)) : Matrix (w613553 (g + r)) (Fin (g + r)) ℂ := Matrix.of fun a =>
  Fin.addCases (fun i => star (w073643 T a (Fin.castAdd r i))) fun j => low ℂ g j a

theorem w487661 (T : w300491 (g + r)) : w676138 T = fromCols (w073643 T) (w536022 T) := rfl

theorem w662334 (T : w300491 (g + r)) (A : v460876 (g + r) ℂ) :
    w576305 T A ↔ A * w073643 T = I • w073643 T ∧ A * w536022 T = -I • w536022 T := by
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ⟨fun i => funext fun a => ?_, fun j => funext fun a => ?_⟩⟩
  · ext a b
    induction b using Fin.addCases with
    | left b =>
      simp only [w536022, Matrix.mul_apply, Matrix.smul_apply, of_apply, Fin.addCases_left]
      exact congrFun (h.1 b) a
    | right b =>
      simp only [w536022, Matrix.mul_apply, Matrix.smul_apply, of_apply, Fin.addCases_right]
      exact congrFun (h.2 b) a
  · have := congrFun (congrFun h a) (Fin.castAdd r i)
    simp only [w536022, Matrix.mul_apply, Matrix.smul_apply, of_apply, Fin.addCases_left] at this
    exact this
  · have := congrFun (congrFun h a) (Fin.natAdd g j)
    simp only [w536022, Matrix.mul_apply, Matrix.smul_apply, of_apply, Fin.addCases_right] at this
    exact this

theorem w401028 {T : w300491 (g + r)} {A : v460876 (g + r) ℂ} (h : w576305 T A) : (w676138 T).det ≠ 0 := by
  obtain ⟨h1, h2⟩ := (w662334 T A).1 h
  intro h0
  obtain ⟨x, x0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  rw [w487661, fromCols_mulVec] at hx
  have k := congrArg (A *ᵥ ·) hx
  simp only [mulVec_add, mulVec_mulVec, h1, h2, Matrix.smul_mulVec, mulVec_zero] at k
  have w456038 : w073643 T *ᵥ (x ∘ Sum.inl) = 0 :=
    v193183 (t := 2 * I) (by simp) (by linear_combination (norm := module) k + I • hx)
  rw [w456038, zero_add] at hx
  have w475049 : ∀ i, x (.inr (Fin.castAdd r i)) = 0 := fun i => by
    simpa [w536022, mulVec, dotProduct, Fin.sum_univ_add, w073643, low, one_apply, apply_ite (starRingEnd ℂ)] using
      congrFun hx (.inr (Fin.castAdd r i))
  apply x0
  funext a
  rcases a with a | a
  · simpa [w073643, fromRows_mulVec] using congrFun w456038 (.inr a)
  · induction a using Fin.addCases with
    | left i => exact w475049 i
    | right j =>
      simpa [w536022, mulVec, dotProduct, Fin.sum_univ_add, w475049, low, Pi.single_apply] using
        congrFun hx (.inl (Fin.natAdd g j))

theorem w211088 {T : w300491 (g + r)} (d : (w676138 T).det ≠ 0) (A : v460876 (g + r) ℂ) : w576305 T A ↔ A = w779923 T := by
  have e : A * w676138 T = w676138 T * (fromBlocks (I • 1) 0 0 (-I • 1) : v460876 (g + r) ℂ) ↔ w576305 T A := by
    rw [w662334, w487661, mul_fromCols, fromCols_mul_fromBlocks, fromCols_ext_iff]
    simp
  rw [← e, w779923]
  exact ⟨fun h => by rw [← h, mul_nonsing_inv_cancel_right _ _ d.isUnit],
    fun h => by rw [h, nonsing_inv_mul_cancel_right _ _ d.isUnit]⟩

theorem w619254 {T : w300491 (g + r)} (d : (w676138 T).det ≠ 0) : w805591 T * w779923 T = -I • w805591 T := by
  have : w805591 T * w676138 T * (fromBlocks (I • 1) 0 0 (-I • 1) : v460876 (g + r) ℂ) = -I • (w805591 T * w676138 T) := by
    rw [w487661, mul_fromCols, w856237, fromCols_mul_fromBlocks]
    ext i (j | j) <;> simp
  rw [w779923, ← Matrix.mul_assoc, ← Matrix.mul_assoc, this, Matrix.smul_mul, mul_nonsing_inv_cancel_right _ _ d.isUnit]

theorem w677806 {G : ℕ} (T T' : w300491 G) : w805591 T' * w073643 T = T - T' := by
  simp [w805591, w073643, fromCols_mul_fromRows, sub_eq_add_neg]

theorem w399674 {T T' : w300491 (g + r)} (d : (w676138 T).det ≠ 0) (d' : (w676138 T').det ≠ 0) (e : w779923 T = w779923 T') : T = T' := by
  have h := Matrix.mul_assoc (w805591 T') (w779923 T') (w073643 T)
  rw [w619254 d', ← e, ((w662334 T _).1 ((w211088 d _).2 rfl)).1, Matrix.smul_mul, Matrix.mul_smul, w677806] at h
  exact sub_eq_zero.1 (v193183 (t := 2 * I) (by simp) (by linear_combination (norm := module) -h))

theorem w504112 {α β : v460876 (g + r) ℚ} (h : v879467 α) (k : v879467 β) : v879467 (α * β) :=
  ⟨mul_mem h.1 k.1, fun j => by rw [← mulVec_mulVec, k.2, h.2]⟩

theorem w349973 (l1 : v804937) (w079641 : v972529) (w066881 : w867821) (w894543 : w907858) : w781981 := by
  intro g r
  have A : ∀ T ∈ w982834 g r, (w676138 T).det ≠ 0 ∧ w779923 T = w353905 T := fun T h =>
    ⟨w401028 (w575689 l1 w066881 h), ((w211088 (w401028 (w575689 l1 w066881 h)) _).1 (w575689 l1 w066881 h)).symm⟩
  have B : ∀ T ∈ w982834 g r, ∀ α, v879467 α → w913766 α T ∈ w982834 g r ∧ w779923 (w913766 α T) = w228282.toC α * w779923 T * (w228282.toC α)⁻¹ := by
    intro T h α hα
    obtain ⟨γ, hγ, b, c, hc, rfl⟩ := (((w066881 g r).1 ℚ).1 α).1 hα
    obtain ⟨t1, t2, -⟩ := (w894543 g r).1 T h
    have w823203 := ((w894543 g r).2.1 (v918804 T) h.2 (w340883 T) (w833695 T) t2).2.2.2.2 γ hγ b c hc
    rw [t1] at w823203
    obtain ⟨s1, s2, -⟩ := ((w079641 g).2.2.2 γ hγ).2 (v918804 T) h.2
    have bs : (w601501 (w343542 b) (toR γ * w340883 T)).IsSymm := by
      simp only [w601501, Matrix.IsSymm, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul,
        Matrix.mul_neg, Matrix.mul_assoc]
      abel
    obtain ⟨u1, w780697, w991243, u4, -⟩ := (w894543 g r).2.1 _ s1 (toR γ * w340883 T + w343542 b) _
      (t2.add (((hc.map (Rat.cast : ℚ → ℝ)).add (bs.smul (2 : ℝ)⁻¹)).map ofReal))
    have w179229 : w913766 (v453658 γ b c) T ∈ w982834 g r := w823203 ▸ u1
    have w345149 : v918804 (w913766 (v453658 γ b c) T) = w913766 γ (v918804 T) := w823203 ▸ w780697
    have w757476 : w340883 (w913766 (v453658 γ b c) T) = toR γ * w340883 T + w343542 b := w823203 ▸ w991243
    have w621438 : w833695 (w913766 (v453658 γ b c) T) = w833695 T + v708981 (w343542 c + (2 : ℝ)⁻¹ • w601501 (w343542 b) (toR γ * w340883 T)) := w823203 ▸ u4
    have hd := SymplecticGroup.symplectic_det (v969558 (Rat.castHom ℂ) hα.1)
    have hγ' : v708981 (toR γ) ∈ symplecticGroup (Fin g) ℂ := v969558 (Rat.castHom ℂ) hγ
    have eα : w228282.toC (v453658 γ b c) = v453658 (v708981 (toR γ)) (v708981 (w343542 b)) (v708981 (w343542 c)) := w255468 (Rat.castHom ℂ) γ b c
    generalize w913766 (v453658 γ b c) T = T' at *
    obtain ⟨w586492, -, w656176⟩ := (w066881 g r).1 ℂ
    have w456038 : w228282.toC (v453658 γ b c) * U T = U T' * v453658 (v708981 (toR γ)) (0 : w772616 g r ℂ) 0 := by
      rw [eα, U, U, (w656176 _ hγ' _ _).2.1, (w656176 1 (one_mem _) _ _).2.1, w757476, w621438, ← w203413, ← w472278]
      simp only [Matrix.mul_one, Matrix.one_mul, w755547, smul_zero, add_zero]
      generalize w601501 (w343542 b) (toR γ * w340883 T) = β
      generalize toR γ * w340883 T = w
      congr 1 <;> ext <;> simp [v708981] <;> ring
    have w475049 : v453658 (v708981 (toR γ)) (0 : w772616 g r ℂ) 0 * w847787 T = w847787 T' * v453658 (v708981 (toR γ)) (0 : w772616 g r ℂ) 0 := by
      rw [w847787, w847787, (w656176 _ hγ' _ _).2.2 I (v708981 (w040329 (v918804 T))) 0 0 (w666946 ofRealHom ((l1 g).1 (v918804 T) h.2).2.1), w345149, s2, w203413,
        w203413, inv_eq_right_inv (B := v708981 (toR γ)⁻¹) (by
          rw [← w203413, mul_nonsing_inv _ (show IsUnit (toR γ).det from
            SymplecticGroup.symplectic_det (v969558 (Rat.castHom ℝ) hγ))]
          exact Matrix.map_one _ ofReal_zero ofReal_one)]
      simp [w755547]
    have w303567 : IsUnit (U T).det := SymplecticGroup.symplectic_det ((w586492 _).2 ⟨1, one_mem _, _, _, t2, rfl⟩).1
    have w824431 : w353905 T' * w228282.toC (v453658 γ b c) * U T = w228282.toC (v453658 γ b c) * w353905 T * U T := by
      rw [mul_assoc, w456038, ← mul_assoc, ← w223932 l1 w066881 w179229, mul_assoc, ← w475049, ← mul_assoc, ← w456038, mul_assoc, w223932 l1 w066881 h,
        mul_assoc]
    have w353047 := congrArg (· * (U T)⁻¹) w824431
    simp only [mul_nonsing_inv_cancel_right _ _ w303567] at w353047
    refine ⟨w179229, ?_⟩
    rw [(A T h).2, (A T' w179229).2, ← w353047]
    exact (mul_nonsing_inv_cancel_right _ _ hd).symm
  refine fun T h => ⟨(A T h).1, w211088 (A T h).1, (A T h).2, fun α hα =>
    ⟨(B T h α hα).1, (B T h α hα).2, fun β hβ => ?_⟩⟩
  refine w399674 (A _ (B T h _ (w504112 hβ hα)).1).1 (A _ (B _ (B T h α hα).1 β hβ).1).1 ?_
  rw [(B T h _ (w504112 hβ hα)).2, (B _ (B T h α hα).1 β hβ).2, (B T h α hα).2, w128584, Matrix.mul_inv_rev]
  simp only [mul_assoc]

end w228282.w129794
