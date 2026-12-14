import P.M76433
import P.M37478

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w175273.w205455
open Matrix Complex w581521
open w810138 (w613553 v460876 w300491 w238469 w499241 w040329 v804937 w805591 w073643)
open w810138.w468798 (w074208 sym)
open w228282 (v602622 w601501 w819929 w907858 w781981 v708981 v918804 w340883 w833695 w982834 w772616 w599178 w694113)
section
variable {g r : ℕ} {R R' : Type} [Field R] [Field R'] (f : R →+* R')
theorem w874362 : (J (Fin g) R).map f = J (Fin g) R' := by ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]
theorem e721402 (c : R) (a : v460876 g R) (v : w772616 g r R) (S : w599178 r R) : (v602622 c a v S).map f = v602622 (f c) (a.map f) (v.map f) (S.map f) := by
  have := fun i j => show f (J (Fin g) R i j) = _ from congrFun (congrFun (w874362 f) i) j
  ext i j
  obtain ⟨i | i | i, rfl⟩ := (w694113 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (w694113 g r).surjective j <;>
    simp [v602622, w228282.w683382, this, mul_apply, one_apply, apply_ite f]
theorem w517237 {a b c : Type} [Fintype b] (A : Matrix a b ℝ) (B : Matrix b c ℝ) : v708981 (A * B) = v708981 A * v708981 B := Matrix.map_mul (f := ofRealHom)
end
section
variable {𝒜 : Type} [Ring 𝒜] [Algebra ℂ 𝒜] {H H₀ X : 𝒜}
theorem w450000 (h : H * H = -1) : (H - I • 1) * H = -I • (H - I • 1) ∧ H * (H + I • 1) = I • (H + I • 1) ∧
    (H - I • 1) * (H + I • 1) = 0 ∧ (H + I • 1) * (H - I • 1) = 0 := by
  simp only [sub_mul, mul_add, add_mul, mul_sub, h, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> match_scalars <;> simp
theorem w456038 (h : H * H = -1) (Z : 𝒜) : (H - I • 1) * (H * Z - Z * H + (2 * I) • Z) * (H + I • 1) = 0 := by
  obtain ⟨a, b, -⟩ := w450000 h
  generalize H - I • 1 = P at *
  generalize H + I • 1 = Q at *
  rw [mul_add, mul_sub, ← mul_assoc, a, add_mul, sub_mul, mul_assoc P (Z * H), mul_assoc Z, b]
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
  module
theorem w475049 (h : H * H = -1) (e : H * X - X * H = -(2 * I) • X) : H * X = -I • X ∧ X * H = I • X := by
  have a : H * _ = H * _ := congrArg (H * ·) e
  have b : _ * H = _ * H := congrArg (· * H) e
  rw [mul_sub, ← mul_assoc, h, mul_smul_comm, neg_one_mul] at a
  rw [sub_mul, mul_assoc X, h, smul_mul_assoc, mul_neg_one, mul_assoc] at b
  have s : H * X + X * H = 0 := (smul_eq_zero_iff_right (mul_ne_zero two_ne_zero I_ne_zero)).1
    (by linear_combination (norm := module) a + b)
  exact ⟨by linear_combination (norm := module) (2 : ℂ)⁻¹ • e + (2 : ℂ)⁻¹ • s,
    by linear_combination (norm := module) (2 : ℂ)⁻¹ • s - (2 : ℂ)⁻¹ • e⟩
theorem w303567 (h : H * H = -1) (h₀ : H₀ * H₀ = -1) (u : IsUnit (H + H₀)) (x : X * H₀ = I • X) {c : ℂ}
    (e : (H - I • 1) * (c • H₀ + X) * (H + I • 1) = 0) : (H - I • 1) * (c • (H₀ + I • 1) + X) = 0 := u.mul_left_eq_zero.1 (by
  rw [show H + H₀ = (H + I • 1) + (H₀ - I • 1) by abel, mul_add _ (H + I • 1), mul_assoc _ _ (H₀ - I • 1), add_mul _ X, smul_mul_assoc,
    (w450000 h₀).2.2.2, mul_sub X, x, mul_smul_comm, mul_one, sub_self, smul_zero, add_zero, mul_zero, add_zero, smul_add, add_right_comm,
    mul_add _ _ (c • I • 1), add_mul _ _ (H + I • 1), e, mul_smul_comm, mul_smul_comm, mul_one, smul_mul_assoc, smul_mul_assoc,
    (w450000 h).2.2.1, smul_zero, smul_zero, add_zero])
end
variable {g r : ℕ} {T T' : w300491 (g + r)}
section
variable {R : Type} [Field R] {c : R} {a : v460876 g R} {v : w772616 g r R} {S : w599178 r R} {X : v460876 (g + r) R}
def w582664 {R : Type} (X : v460876 (g + r) R) : w599178 r R := X.submatrix (fun i => w694113 g r (.inr (.inl i))) fun j => w694113 g r (.inr (.inr j))
theorem w666724 : w582664 (v602622 c a v S) = S := by ext; simp [w582664, v602622, w228282.w683382]
theorem w151301 (i j) : v602622 c a v S (w694113 g r (.inl i)) (w694113 g r (.inl j)) = a i j := by simp [v602622, w228282.w683382]
theorem w974510 (i j) : v602622 c a v S (w694113 g r (.inl i)) (w694113 g r (.inr (.inr j))) = v i j := by simp [v602622, w228282.w683382]
theorem w204728 (hc : c ≠ 0) (ha : a.det ≠ 0) : (v602622 c a v S).det ≠ 0 := by
  rw [v602622, w228282.w683382, det_reindex_self]
  intro e
  obtain ⟨u, ne, h⟩ := exists_mulVec_eq_zero_iff.2 e
  obtain ⟨p, l, t, rfl⟩ : ∃ p l t, u = Sum.elim p (Sum.elim l t) :=
    ⟨u ∘ .inl, u ∘ .inr ∘ .inl, u ∘ .inr ∘ .inr, by ext (i | i | i) <;> rfl⟩
  simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, fromCols_mulVec_sumElim, fromRows_mulVec, zero_mulVec, zero_add,
    smul_mulVec, one_mulVec] at h
  obtain rfl : t = 0 := funext fun j => by simpa [hc] using congrFun h (.inr (.inr j))
  obtain rfl : p = 0 := eq_zero_of_mulVec_eq_zero ha (funext fun i => by simpa using congrFun h (.inl i))
  obtain rfl : l = 0 := funext fun j => by simpa [hc] using congrFun h (.inr (.inl j))
  exact ne (by simp)
theorem v201174 [CharZero R] : X * v602622 1 0 0 0 - v602622 1 0 0 0 * X = (2 : R) • X ↔ X = v602622 0 0 0 (w582664 X) := by
  rw [show (v602622 1 0 0 0 : v460876 (g + r) R) = diagonal (Sum.elim 0 (Sum.elim (-1) 1) ∘ (w694113 g r).symm) by
    ext i j
    obtain ⟨i | i | i, rfl⟩ := (w694113 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (w694113 g r).surjective j <;>
      simp [v602622, w228282.w683382, diagonal_apply, one_apply, apply_ite (Neg.neg : R → R)], ← Matrix.ext_iff, ← Matrix.ext_iff]
  refine forall₂_congr fun i j => ?_
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul, mul_comm (X i j), ← sub_mul, mul_eq_mul_right_iff]
  obtain ⟨i | i | i, rfl⟩ := (w694113 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (w694113 g r).surjective j <;>
    simp [v602622, w228282.w683382, w582664] <;> norm_num
end
section
variable (l : v804937) (M : w819929) (w882884 : w781981) (h : T ∈ w982834 g r)
include w882884 h
theorem w263994 : w228282.w779923 T * w228282.w779923 T = -1 ∧ w228282.w779923 T * w073643 T = I • w073643 T ∧ w805591 T * w228282.w779923 T = -I • w805591 T := by
  have u := (w882884 g r T h).1.isUnit
  refine ⟨?_, (((w882884 g r T h).2.1 _).2 rfl).1, ?_⟩
  · rw [w228282.w779923, mul_assoc, mul_assoc (w228282.w676138 T), mul_assoc (w228282.w676138 T), nonsing_inv_mul_cancel_left _ _ u, ← mul_assoc _ _ (w228282.w676138 T)⁻¹,
      show fromBlocks (I • 1) 0 0 (-I • 1) * fromBlocks (I • 1) 0 0 (-I • 1) = (-1 : v460876 (g + r) ℂ) by
        simp [fromBlocks_multiply, smul_smul, ← fromBlocks_one, fromBlocks_neg], neg_one_mul, mul_neg, mul_nonsing_inv _ u]
  · rw [w228282.w779923, ← Matrix.mul_assoc, ← Matrix.mul_assoc, show w805591 T * w228282.w676138 T * (fromBlocks (I • 1) 0 0 (-I • 1) : v460876 (g + r) ℂ) =
      -I • (w805591 T * w228282.w676138 T) by
      rw [w228282.w676138, mul_fromCols, show w805591 T * w073643 T = 0 by simp [w805591, w073643, fromCols_mul_fromRows], fromCols_mul_fromBlocks]
      ext i (j | j) <;> simp, Matrix.smul_mul, Matrix.mul_assoc, mul_nonsing_inv _ u, Matrix.mul_one]
include M
theorem w129663 : (w228282.w779923 T).map re = v602622 0 (w040329 (v918804 T)) (-(w040329 (v918804 T) * w340883 T))
    (-((2 : ℝ) • (w833695 T).map im) - (2 : ℝ)⁻¹ • w601501 (w340883 T) (w040329 (v918804 T) * w340883 T)) ∧ (w228282.w779923 T).map im = v602622 1 0 (w340883 T) ((2 : ℝ) • (w833695 T).map re) := by
  suffices e : w228282.w779923 T = v708981 _ + I • v708981 _ by rw [e]; constructor <;> ext <;> simp [v708981] <;> rfl
  rw [(w882884 g r T h).2.2.1, show ∀ c a v S, v708981 (v602622 c a v S : v460876 (g + r) ℝ) = _ from e721402 ofRealHom,
    show ∀ c a v S, v708981 (v602622 c a v S : v460876 (g + r) ℝ) = _ from e721402 ofRealHom, ((M g r).1 ℂ _ _ _ _ _ _ _ _ _).1]
  generalize w040329 (v918804 T) * w340883 T = w
  generalize w601501 (w340883 T) w = b
  congr 1
  · simp
  all_goals ext; apply Complex.ext <;> simp [v708981]
include l
theorem w626879 : (w228282.w779923 T).map im * (w228282.w779923 T).map re - (w228282.w779923 T).map re * (w228282.w779923 T).map im = v602622 0 0 0 ((4 : ℝ) • (w833695 T).map im) := by
  rw [(w129663 M w882884 h).1, (w129663 M w882884 h).2, ((M g r).1 ℝ _ _ 0 _ _ _ _ _ _).2.2.2.2 (by simp [w238469]) ((l g).1 (v918804 T) h.2).2.1,
    show ∀ w, w601501 (w340883 T) (-w) = -w601501 (w340883 T) w from fun w => by simp [w601501, sub_eq_add_neg, add_comm]]
  congr 1
  · simp
  · simp
  · module
variable (h' : T' ∈ w982834 g r)
include h'
theorem w462961 : IsUnit (w228282.w779923 T + w228282.w779923 T') := by
  rw [(w882884 g r T h).2.2.1, (w882884 g r T' h').2.2.1, ← one_smul ℂ (v602622 I (v708981 (w040329 (v918804 T'))) _ _), ((M g r).1 ℂ _ _ _ _ _ _ _ _ _).1,
    isUnit_iff_isUnit_det]
  refine (w204728 (by simp [← two_mul]) ?_).isUnit
  have p := (((l g).1 (v918804 T) h.2).2.2.1.add ((l g).1 (v918804 T') h'.2).2.2.1).det_pos.ne'
  rw [w810138.w814766, w810138.w814766, ← neg_add, ← mul_add, ← neg_mul, det_mul] at p
  rw [one_smul, show v708981 (w040329 (v918804 T)) + v708981 (w040329 (v918804 T')) = ofRealHom.mapMatrix (w040329 (v918804 T) + w040329 (v918804 T')) from
    (map_add ofRealHom.mapMatrix _ _).symm,
    ← RingHom.map_det]
  exact ofReal_ne_zero.2 (right_ne_zero_of_mul p)
theorem w560734 {S : w599178 r ℂ} (e : w228282.w779923 T' = w228282.w779923 T + (v602622 0 0 0 S * w228282.w779923 T - w228282.w779923 T * v602622 0 0 0 S)) :
    v918804 T' = v918804 T ∧ w340883 T' = w340883 T ∧ w833695 T' = w833695 T + S := by
  have p : w238469 (v708981 (w040329 (v918804 T))) := by
    have := congrArg ofRealHom.mapMatrix ((l g).1 _ h.2).2.1
    rwa [map_add, map_mul, map_mul, map_zero, RingHom.mapMatrix_apply _ (J _ _), w874362] at this
  rw [(w882884 g r T h).2.2.1, (w882884 g r T' h').2.2.1, ((M g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 (by simp [w238469]) p, ← one_smul ℂ (v602622 0 _ _ _),
    ((M g r).1 ℂ _ _ _ _ _ _ _ _ _).1, ((M g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.1] at e
  have a : v918804 T' = v918804 T := (l g).2.1 h'.2 h.2 (Matrix.map_injective ofReal_injective
    (show v708981 (w040329 (v918804 T')) = v708981 (w040329 (v918804 T)) by simpa using e.2.1))
  have b : w340883 T' = w340883 T := Matrix.ext fun i j => by simpa [v708981] using congrArg im (congrFun (congrFun e.2.2.1 i) j)
  have c := e.2.2.2
  rw [a, b, show ∀ w : w772616 g r ℂ, w601501 0 w = 0 from fun w => by simp [w601501]] at c
  exact ⟨a, b, smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) (by linear_combination (norm := module) c)⟩
end
theorem row (w882884 : w781981) (h : T ∈ w982834 g r) (h' : T' ∈ w982834 g r) {X : v460876 (g + r) ℂ} (p1 : (w228282.w779923 T' + I • 1) * X = 0)
    (p2 : (w228282.w779923 T - I • 1) * (w228282.w779923 T' + I • 1 + X) = 0) (i) : let V := (w228282.w779923 T' + I • 1 + X) * w073643 T'
    V.toRows₂ᵀ.det ≠ 0 ∧ V.toRows₂ᵀ *ᵥ T i = V.toRows₁ i := by
  have w087246 := congrArg (fun P : v460876 (g + r) ℂ => w805591 T * P * w073643 T') p2
  beta_reduce at w087246
  have w105579 : (w228282.w779923 T' + I • 1) * w073643 T' = (I + I) • w073643 T' := by
    rw [Matrix.add_mul, (w263994 w882884 h').2.1, Matrix.smul_mul, Matrix.one_mul, add_smul]
  have w358612 : (w228282.w779923 T' + I • 1) * ((w228282.w779923 T' + I • 1 + X) * w073643 T') = ((I + I) * (I + I)) • w073643 T' := by
    rw [← Matrix.mul_assoc, mul_add _ _ X, p1, add_zero, Matrix.mul_assoc, w105579, Matrix.mul_smul, w105579, smul_smul]
  rw [← Matrix.mul_assoc, Matrix.mul_sub, (w263994 w882884 h).2.2, Matrix.mul_smul, Matrix.mul_one, ← sub_smul, Matrix.mul_assoc, Matrix.smul_mul,
    Matrix.mul_zero, Matrix.zero_mul, smul_eq_zero_iff_right (by simp [Complex.ext_iff]; norm_num)] at w087246
  generalize (w228282.w779923 T' + I • 1 + X) * w073643 T' = V at *
  rw [← fromRows_toRows V, w805591, fromCols_mul_fromRows, one_mul, neg_mul, add_neg_eq_zero] at w087246
  refine ⟨fun d => ?_, by rw [w087246, mulVec_transpose]; rfl⟩
  obtain ⟨c, ne, q⟩ := exists_mulVec_eq_zero_iff.2 ((det_transpose _).symm.trans d)
  have := congrArg (· *ᵥ c) w358612
  beta_reduce at this
  rw [← mulVec_mulVec, ← fromRows_toRows V, fromRows_mulVec, w087246, ← mulVec_mulVec, q, mulVec_zero, Sum.elim_zero_zero, mulVec_zero] at this
  exact ne (funext fun j => by simpa [w073643, smul_mulVec, fromRows_mulVec, ← two_mul] using congrFun this (.inr j))
end w175273.w205455
