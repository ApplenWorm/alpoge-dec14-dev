import Mathlib
import P.M52385
import P.M19542
import P.M50828
import P.M64650
set_option autoImplicit false

noncomputable section
namespace w810138
open Matrix Complex

variable {g : ℕ}

private lemma w128584 (A B : v460876 g ℝ) : toC (A * B) = toC A * toC B := by
  ext i j; simp [toC, Matrix.mul_apply]

private abbrev w813077 (g : ℕ) : v460876 g ℂ →+* v460876 g ℂ := (starRingEnd ℂ).mapMatrix

private lemma w634119 {A B : v460876 g ℂ} (h : A + A = B + B) : A = B := by
  have h2 : (2 : ℂ) • A = (2 : ℂ) • B := by rw [two_smul, two_smul, h]
  exact smul_right_injective _ two_ne_zero h2

private lemma w129020 {A B : v460876 g ℂ} (h : A + A + A + A = B + B + B + B) : A = B :=
  w634119 (w634119 (by rw [show A + A + (A + A) = A + A + A + A by abel, h]; abel))

private lemma w737136 (L : v460876 g ℂ) (hL : L * L = L + L) :
    L + (1 + 1 - L) = 1 + 1 ∧ (1 + 1 - L) * (1 + 1 - L) = (1 + 1 - L) + (1 + 1 - L) ∧
      L * (1 + 1 - L) = 0 ∧ (1 + 1 - L) * L = 0 := by
  refine ⟨by abel, ?_, by rw [mul_sub, mul_add, mul_one, hL, sub_self],
    by rw [sub_mul, add_mul, one_mul, hL, sub_self]⟩
  simp only [sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, hL]
  abel

private lemma w409947 (L : v460876 g ℂ) (E : v460876 g ℂ →ₗ[ℂ] v460876 g ℂ) (hL : L * L = L + L)
    (hE : ∀ X, E (L * X - X * L) = L * E X - E X * L) :
    (∀ X, L * X * (1 + 1 - L) = 0 → L * E X * (1 + 1 - L) = 0) ∧
    (∀ X, L * X = 0 → X * (1 + 1 - L) = 0 → L * E X = 0 ∧ E X * (1 + 1 - L) = 0) := by
  obtain ⟨-, -, w646408, -⟩ := w737136 L hL
  have hL' : ∀ Z : v460876 g ℂ, L * (L * Z) = L * Z + L * Z := fun Z => by rw [← mul_assoc, hL, add_mul]
  set R : v460876 g ℂ := 1 + 1 - L with w726349
  have hA : ∀ Y : v460876 g ℂ, L * Y * R + L * Y * R =
      (L * (L * Y - Y * L) - (L * Y - Y * L) * L) + (L * Y - Y * L) + (L * Y - Y * L) := by
    intro Y; rw [w726349]
    simp only [mul_sub, sub_mul, mul_add, mul_one, mul_assoc, hL, hL']
    abel
  have hB : ∀ Y : v460876 g ℂ, R * Y * L + R * Y * L =
      (L * (L * Y - Y * L) - (L * Y - Y * L) * L) - (L * Y - Y * L) - (L * Y - Y * L) := by
    intro Y; rw [w726349]
    simp only [mul_sub, sub_mul, mul_add, add_mul, one_mul, mul_assoc, hL, hL']
    abel
  have w129952 : ∀ X, E (L * X * R) = L * E X * R := by
    intro X; apply w634119
    rw [← map_add, hA]
    simp only [map_add, hE]
    rw [hA]
  have w374189 : ∀ X, E (R * X * L) = R * E X * L := by
    intro X; apply w634119
    rw [← map_add, hB]
    simp only [map_sub, hE]
    rw [hB]
  refine ⟨fun X hX => by rw [← w129952, hX, map_zero], fun X hX1 hX2 => ?_⟩
  have w430777 : X * L = X + X := by
    have h := hX2
    rw [w726349, mul_sub, mul_add, mul_one] at h
    exact (sub_eq_zero.1 h).symm
  have h4 : R * X * L = X + X + X + X := by
    rw [w726349, mul_assoc, w430777]
    simp only [sub_mul, add_mul, one_mul, mul_add, hX1]
    abel
  have w370334 : E X + E X + E X + E X = R * E X * L := by
    rw [← w374189, h4, map_add, map_add, map_add]
  constructor
  · apply w129020
    rw [add_zero, add_zero, add_zero, ← mul_add, ← mul_add, ← mul_add, w370334, ← mul_assoc,
      ← mul_assoc, w646408, zero_mul, zero_mul]
  · apply w129020
    rw [add_zero, add_zero, add_zero, ← add_mul, ← add_mul, ← add_mul, w370334, mul_assoc, w646408, mul_zero]

private lemma w623074 (L : v460876 g ℂ) (E : v460876 g ℂ →ₗ[ℂ] v460876 g ℂ) (hL : L * L = L + L)
    (w519287 : w813077 g L = 1 + 1 - L) (w454221 : ∀ X, w813077 g (E X) = E (w813077 g X))
    (h0 : ∀ X, L * X * (1 + 1 - L) = 0 → L * E X * (1 + 1 - L) = 0)
    (h1 : ∀ X, L * X = 0 → X * (1 + 1 - L) = 0 → L * E X = 0 ∧ E X * (1 + 1 - L) = 0) :
    ∀ X, E (L * X - X * L) = L * E X - E X * L := by
  obtain ⟨hsum, w181890, w646408, w333706⟩ := w737136 L hL
  have hL' : ∀ Z : v460876 g ℂ, L * (L * Z) = L * Z + L * Z := fun Z => by rw [← mul_assoc, hL, add_mul]
  set R : v460876 g ℂ := 1 + 1 - L with w726349
  have hR' : ∀ Z : v460876 g ℂ, R * (R * Z) = R * Z + R * Z := fun Z => by rw [← mul_assoc, w181890, add_mul]
  have w382580 : ∀ Z : v460876 g ℂ, L * (R * Z) = 0 := fun Z => by rw [← mul_assoc, w646408, zero_mul]
  have w615442 : ∀ Z : v460876 g ℂ, R * (L * Z) = 0 := fun Z => by rw [← mul_assoc, w333706, zero_mul]
  have w466155 : ∀ X, w813077 g (w813077 g X) = X := fun X => by ext i j; simp [w813077]
  have w289206 : w813077 g R = L := by rw [w726349, map_sub, map_add, map_one, w519287, w726349]; abel
  intro X
  have hp := h1 (R * X * L) (by rw [← mul_assoc, ← mul_assoc, w646408, zero_mul, zero_mul])
    (by rw [mul_assoc, w646408, mul_zero])
  have hS := h1 (R * w813077 g X * L) (by rw [← mul_assoc, ← mul_assoc, w646408, zero_mul, zero_mul])
    (by rw [mul_assoc, w646408, mul_zero])
  have hT : E (L * X * R) = w813077 g (E (R * w813077 g X * L)) := by
    rw [w454221, map_mul (w813077 g), map_mul (w813077 g), w289206, w519287, w466155]
  have hn1 : R * E (L * X * R) = 0 := by
    have h := congrArg (w813077 g) hS.1
    rw [map_mul, map_zero, w519287] at h
    rw [hT, h]
  have hn2 : E (L * X * R) * L = 0 := by
    have h := congrArg (w813077 g) hS.2
    rw [map_mul, map_zero, w289206] at h
    rw [hT, h]
  obtain ⟨X₀, w640087⟩ : ∃ X₀ : v460876 g ℂ, X₀ = X + X + X + X - R * X * L - L * X * R := ⟨_, rfl⟩
  have w872827 : L * X₀ * R = 0 := by
    rw [w640087]
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_assoc, w181890, w382580, hL', zero_mul]
    abel
  have w588520 : R * X₀ * L = 0 := by
    rw [w640087]
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_assoc, hL, w615442, hR', zero_mul]
    abel
  have w922698 : L * E X₀ * R = 0 := h0 X₀ w872827
  have hz2 : R * E X₀ * L = 0 := by
    have hc : w813077 g (R * X₀ * L) = L * w813077 g X₀ * R := by rw [map_mul, map_mul, w289206, w519287]
    have h := h0 (w813077 g X₀) (by rw [← hc, w588520, map_zero])
    rw [← w454221] at h
    have h' := congrArg (w813077 g) h
    rwa [map_mul, map_mul, w519287, w289206, w466155, map_zero] at h'
  have hz : L * E X₀ = E X₀ * L := by
    apply w634119
    calc L * E X₀ + L * E X₀ = L * E X₀ * (L + R) := by rw [hsum, mul_add, mul_one]
      _ = (L + R) * E X₀ * L := by rw [mul_add, w922698, add_zero, add_mul, add_mul, hz2, add_zero]
      _ = E X₀ * L + E X₀ * L := by rw [hsum, add_mul, add_mul, one_mul]
  have hpL : E (R * X * L) * L = E (R * X * L) + E (R * X * L) := by
    calc E (R * X * L) * L = E (R * X * L) * (L + R) - E (R * X * L) * R := by rw [mul_add]; abel
      _ = _ := by rw [hsum, hp.2, mul_add, mul_one, sub_zero]
  have w607361 : L * E (L * X * R) = E (L * X * R) + E (L * X * R) := by
    calc L * E (L * X * R) = (L + R) * E (L * X * R) - R * E (L * X * R) := by rw [add_mul]; abel
      _ = _ := by rw [hsum, hn1, add_mul, one_mul, sub_zero]
  have hsplit : R * X * L + L * X * R + X₀ = X + X + X + X := by rw [w640087]; abel
  have h4 : E X + E X + E X + E X = E (R * X * L) + E (L * X * R) + E X₀ := by
    have w370334 : E (X + X + X + X) = E X + E X + E X + E X := by simp only [map_add]
    rw [← w370334, ← hsplit, map_add, map_add]
  have hI : E (L * X - X * L) + E (L * X - X * L) = E (L * X * R) - E (R * X * L) := by
    rw [← map_add, ← map_sub]
    congr 1
    rw [w726349]
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, mul_assoc]
    abel
  have step : L * (E X + E X + E X + E X) - (E X + E X + E X + E X) * L =
      (L * E X - E X * L) + (L * E X - E X * L) + (L * E X - E X * L) + (L * E X - E X * L) := by
    simp only [mul_add, add_mul]; abel
  apply w129020
  rw [← step, h4, show E (L * X - X * L) + E (L * X - X * L) + E (L * X - X * L) +
      E (L * X - X * L) = (E (L * X - X * L) + E (L * X - X * L)) +
      (E (L * X - X * L) + E (L * X - X * L)) by abel, hI]
  simp only [mul_add, add_mul, hp.1, hpL, w607361, hn2, hz]
  abel

private lemma w025908 (c : ℂ) (A B : Matrix (Fin g) (Fin g) ℂ) :
    c • fromCols A B = fromCols (c • A) (c • B) := by
  ext i (j | j) <;> simp

private lemma w003875 (c : ℂ) (A B : Matrix (Fin g) (Fin g) ℂ) :
    c • fromRows A B = fromRows (c • A) (c • B) := by
  ext (i | i) j <;> simp

private lemma w543469 (X Y w428320 : Matrix (Fin g) (Fin g) ℂ) (s : ℂ) (hs : s * s = -1)
    (h : Y * w428320 = 1) :
    fromCols 1 (-(X + s • Y)) * fromBlocks (X * w428320) (-(Y + X * w428320 * X)) w428320 (-(w428320 * X)) =
      -s • fromCols 1 (-(X + s • Y)) := by
  have h' : ∀ Z : Matrix (Fin g) (Fin g) ℂ, Y * (w428320 * Z) = Z := fun Z => by
    rw [← mul_assoc, h, one_mul]
  refine (fromCols_mul_fromBlocks _ _ _ _ _ _).trans ?_
  rw [w025908]
  refine (fromCols_ext_iff _ _ _ _).2 ⟨?_, ?_⟩ <;>
    simp only [one_mul, add_mul, mul_add, neg_mul, mul_neg, smul_mul_assoc, mul_assoc, h, h',
      neg_add_rev, smul_neg, neg_smul, neg_neg, smul_add, smul_smul, hs] <;>
    module

private lemma w566142 (X Y w428320 : Matrix (Fin g) (Fin g) ℂ) (s : ℂ) (hs : s * s = -1)
    (h : w428320 * Y = 1) :
    fromBlocks (X * w428320) (-(Y + X * w428320 * X)) w428320 (-(w428320 * X)) * fromRows (X + s • Y) 1 =
      s • fromRows (X + s • Y) 1 := by
  have h' : ∀ Z : Matrix (Fin g) (Fin g) ℂ, w428320 * (Y * Z) = Z := fun Z => by
    rw [← mul_assoc, h, one_mul]
  refine (fromBlocks_mul_fromRows _ _ _ _ _ _).trans ?_
  rw [w003875]
  refine (fromRows_ext_iff _ _ _ _).2 ⟨?_, ?_⟩ <;>
    simp only [mul_one, mul_add, mul_smul_comm, mul_assoc, h, neg_add_rev, smul_add,
      smul_smul, hs] <;>
    module

private lemma w163282 (X Y w428320 : Matrix (Fin g) (Fin g) ℂ) (s : ℂ) (hs : s * s = -1)
    (h : Y * w428320 = 1) (h₂ : w428320 * Y = 1) :
    1 + s • fromBlocks (X * w428320) (-(Y + X * w428320 * X)) w428320 (-(w428320 * X)) =
      fromRows (X - s • Y) 1 * (fromCols (s • w428320) (-(s • (w428320 * (X + s • Y))))) := by
  have h' : ∀ Z : Matrix (Fin g) (Fin g) ℂ, Y * (w428320 * Z) = Z := fun Z => by
    rw [← mul_assoc, h, one_mul]
  rw [fromRows_mul_fromCols, ← fromBlocks_one, fromBlocks_smul, fromBlocks_add]
  congr 1 <;>
    simp only [one_mul, mul_one, mul_add, sub_mul, mul_neg, smul_mul_assoc,
      mul_smul_comm, mul_assoc, h, h', h₂, neg_add_rev, smul_neg, neg_smul, neg_neg, smul_add,
      smul_sub, smul_smul, hs] <;>
    module

private lemma w485531 (τ : w300491 g) (hτ : τ ∈ w499241 g) :
    w805591 τ * toC (w040329 τ) = -I • w805591 τ ∧ toC (w040329 τ) * w073643 τ = I • w073643 τ ∧
    (∃ M : Matrix (w613553 g) (Fin g) ℂ, 1 + I • toC (w040329 τ) = M * w805591 τ) ∧
    (∃ K : Matrix (Fin g) (w613553 g) ℂ, 1 - I • toC (w040329 τ) = w073643 τ * K) := by
  set x := τ.map re
  set y := τ.map im
  have w557112 : IsUnit y.det := (Matrix.isUnit_iff_isUnit_det _).1 hτ.2.isUnit
  have hC : ∀ A B : Matrix (Fin g) (Fin g) ℝ, (A * B).map ofReal = A.map ofReal * B.map ofReal :=
    fun A B => Matrix.map_mul (f := ofRealHom)
  have h₁ : y.map ofReal * y⁻¹.map ofReal = 1 := by
    rw [← hC, mul_nonsing_inv _ w557112, Matrix.map_one _ ofReal_zero ofReal_one]
  have h₂ : y⁻¹.map ofReal * y.map ofReal = 1 := by
    rw [← hC, nonsing_inv_mul _ w557112, Matrix.map_one _ ofReal_zero ofReal_one]
  have w852509 : τ = x.map ofReal + I • y.map ofReal := by
    ext i j; apply Complex.ext <;> simp [x, y]
  have w513829 : toC (w040329 τ) = fromBlocks (x.map ofReal * y⁻¹.map ofReal)
      (-(y.map ofReal + x.map ofReal * y⁻¹.map ofReal * x.map ofReal)) (y⁻¹.map ofReal)
      (-(y⁻¹.map ofReal * x.map ofReal)) := by
    have hN : ∀ A : Matrix (Fin g) (Fin g) ℝ, (-A).map ofReal = -(A.map ofReal) := fun A => by
      ext; simp
    have hA : ∀ A B : Matrix (Fin g) (Fin g) ℝ, (A + B).map ofReal = A.map ofReal + B.map ofReal :=
      fun A B => by ext; simp
    simp only [toC, w040329, Matrix.fromBlocks_map, hN, hA, hC]
    rfl
  have hQ : w805591 τ = fromCols 1 (-(x.map ofReal + I • y.map ofReal)) := by rw [w805591, ← w852509]
  have hP : w073643 τ = fromRows (x.map ofReal + I • y.map ofReal) 1 := by rw [w073643, ← w852509]
  have w743437 : I * I = -1 := I_mul_I
  have w664796 : -I * -I = -1 := by rw [neg_mul_neg, I_mul_I]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [w513829, hQ]; exact w543469 _ _ _ I w743437 h₁
  · rw [w513829, hP]; exact w566142 _ _ _ I w743437 h₂
  · refine ⟨fromRows (x.map ofReal - I • y.map ofReal) 1 * (I • y⁻¹.map ofReal), ?_⟩
    rw [w513829, w163282 _ _ _ I w743437 h₁ h₂, hQ, Matrix.mul_assoc]
    congr 1
    rw [mul_fromCols, mul_one, mul_neg, smul_mul_assoc]
  · refine ⟨fromCols (-I • y⁻¹.map ofReal)
      (-(-I • (y⁻¹.map ofReal * (x.map ofReal + -I • y.map ofReal)))), ?_⟩
    have := w163282 (x.map ofReal) (y.map ofReal) (y⁻¹.map ofReal) (-I) w664796 h₁ h₂
    rw [neg_smul, ← sub_eq_add_neg, neg_smul, sub_neg_eq_add] at this
    rw [w513829, this, hP]
    simp only [neg_smul]

private lemma w801746 (Q : Matrix (Fin g) (w613553 g) ℂ) (P : Matrix (w613553 g) (Fin g) ℂ) (w121925 : v460876 g ℂ)
    (w686241 : Q * w121925 = -I • Q) (hJP : w121925 * P = I • P)
    (hL : ∃ M : Matrix (w613553 g) (Fin g) ℂ, 1 + I • w121925 = M * Q)
    (hR : ∃ K : Matrix (Fin g) (w613553 g) ℂ, 1 - I • w121925 = P * K) (W : v460876 g ℂ) :
    (Q * W * P = 0 ↔ (1 + I • w121925) * W * (1 - I • w121925) = 0) ∧
    (Q * W = 0 ↔ (1 + I • w121925) * W = 0) ∧ (W * P = 0 ↔ W * (1 - I • w121925) = 0) := by
  obtain ⟨M, hM⟩ := hL
  obtain ⟨K, hK⟩ := hR
  have w928854 : Q * (1 + I • w121925) = (2 : ℂ) • Q := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, w686241, smul_smul, mul_neg, I_mul_I, neg_neg,
      one_smul, two_smul]
  have w586463 : (1 - I • w121925) * P = (2 : ℂ) • P := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hJP, smul_smul, I_mul_I, neg_smul, one_smul,
      sub_neg_eq_add, two_smul]
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [hM, hK, show M * Q * W * (P * K) = M * (Q * W * P) * K by simp only [Matrix.mul_assoc], h,
      Matrix.mul_zero, Matrix.zero_mul]
  · have e : Q * ((1 + I • w121925) * W * (1 - I • w121925)) * P = (2 : ℂ) • (2 : ℂ) • (Q * W * P) := by
      rw [show Q * ((1 + I • w121925) * W * (1 - I • w121925)) * P = Q * (1 + I • w121925) * W * ((1 - I • w121925) * P) by
        simp only [Matrix.mul_assoc], w928854, w586463]
      simp only [Matrix.smul_mul, Matrix.mul_smul]
    rw [h, Matrix.mul_zero, Matrix.zero_mul] at e
    simpa [h2] using e.symm
  · rw [hM, Matrix.mul_assoc, h, Matrix.mul_zero]
  · have e : Q * ((1 + I • w121925) * W) = (2 : ℂ) • (Q * W) := by
      rw [← Matrix.mul_assoc, w928854, Matrix.smul_mul]
    rw [h, Matrix.mul_zero] at e
    simpa [h2] using e.symm
  · rw [hK, ← Matrix.mul_assoc, h, Matrix.zero_mul]
  · have e : W * (1 - I • w121925) * P = (2 : ℂ) • (W * P) := by
      rw [Matrix.mul_assoc, w586463, Matrix.mul_smul]
    rw [h, Matrix.zero_mul] at e
    simpa [h2] using e.symm

private def w302531 (v : w662671 g ℂ) : v460876 g ℂ →ₗ[ℂ] v460876 g ℂ where
  toFun := v987712 v
  map_add' A B := by ext i j; simp [v987712, mul_add, Finset.sum_add_distrib]
  map_smul' c A := by ext i j; simp [v987712, Finset.mul_sum, mul_left_comm]

private lemma w945738 (A B : v460876 g ℝ) : toC (A - B) = toC A - toC B := by
  ext i j; simp [toC]

private lemma w490281 : Function.Injective (toC : v460876 g ℝ → v460876 g ℂ) :=
  Matrix.map_injective ofReal_injective

private lemma w713227 (X : v460876 g ℂ) : X = toC (X.map re) + I • toC (X.map im) := by
  ext i j; apply Complex.ext <;> simp [toC]

private lemma w703214 (v : w662671 g ℤ) (U : v460876 g ℝ) :
    w302531 (v.map (Int.cast : ℤ → ℂ)) (toC U) = toC (v987712 (v.map (Int.cast : ℤ → ℝ)) U) := by
  ext i j; simp [w302531, v987712, toC]

private lemma w557907 (v : w662671 g ℤ) (J : v460876 g ℝ) :
    (∀ X, w302531 (v.map (Int.cast : ℤ → ℂ)) ((1 + I • toC J) * X - X * (1 + I • toC J)) =
      (1 + I • toC J) * w302531 (v.map (Int.cast : ℤ → ℂ)) X -
        w302531 (v.map (Int.cast : ℤ → ℂ)) X * (1 + I • toC J)) ↔
    ∀ Y, v987712 (v.map (Int.cast : ℤ → ℝ)) (J * Y - Y * J) =
      J * v987712 (v.map (Int.cast : ℤ → ℝ)) Y - v987712 (v.map (Int.cast : ℤ → ℝ)) Y * J := by
  have w898405 : ∀ X : v460876 g ℂ,
      (1 + I • toC J) * X - X * (1 + I • toC J) = I • (toC J * X - X * toC J) := by
    intro X
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  have hD : ∀ U : v460876 g ℝ, toC J * toC U - toC U * toC J = toC (J * U - U * J) := by
    intro U; rw [w945738, w128584, w128584]
  have hsplit : ∀ A B : v460876 g ℂ,
      toC J * (A + I • B) - (A + I • B) * toC J = (toC J * A - A * toC J) + I • (toC J * B - B * toC J) := by
    intro A B
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  simp only [w898405, map_smul]
  constructor
  · intro h Y
    have h' := smul_right_injective (v460876 g ℂ) I_ne_zero (h (toC Y))
    simp only [hD, w703214] at h'
    exact w490281 h'
  · intro h X
    congr 1
    rw [w713227 X, hsplit, map_add, map_smul, map_add, map_smul, hD, hD, w703214, w703214,
      w703214, w703214, hsplit, hD, hD, h, h]

theorem w964059 : w502810 := by
  intro g 𝔩 N v τ₀ h₀ hP τ hτ
  set J := w040329 τ with w094489
  set E := w302531 (v.map (Int.cast : ℤ → ℂ)) with w730890
  set L : v460876 g ℂ := 1 + I • toC J with w842274
  have w303204 : J * J = -1 := ((w550940 g).1 τ hτ).1
  have w380577 : toC J * toC J = -1 := by
    rw [← w128584, w303204]; ext i j; simp [toC, Matrix.one_apply]; split_ifs <;> simp
  have hL2 : L * L = L + L := by
    simp only [w842274, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, w380577,
      smul_add, smul_smul, I_mul_I]
    module
  have hR : (1 + 1 - L : v460876 g ℂ) = 1 - I • toC J := by rw [w842274]; abel
  have w519287 : w813077 g L = 1 + 1 - L := by
    rw [hR]; ext i j; simp [w842274, toC, w813077, Matrix.one_apply]; ring
  have w454221 : ∀ X, w813077 g (E X) = E (w813077 g X) := by
    intro X; ext i j; simp [w730890, w302531, v987712, w813077]
  obtain ⟨w686241, hJP, hM, hK⟩ := w485531 τ hτ
  have hf1 : ∀ W, (w805591 τ * W * w073643 τ = 0 ↔ L * W * (1 - I • toC J) = 0) :=
    fun W => (w801746 _ _ _ w686241 hJP hM hK W).1
  have hf2 : ∀ W, (w805591 τ * W = 0 ↔ L * W = 0) := fun W => (w801746 _ _ _ w686241 hJP hM hK W).2.1
  have w698407 : ∀ W, (W * w073643 τ = 0 ↔ W * (1 - I • toC J) = 0) :=
    fun W => (w801746 _ _ _ w686241 hJP hM hK W).2.2
  have hK0 : w746031 (v.map (Int.cast : ℤ → ℂ)) τ ↔
      (∀ X, L * X * (1 + 1 - L) = 0 → L * E X * (1 + 1 - L) = 0) ∧
      (∀ X, L * X = 0 → X * (1 + 1 - L) = 0 → L * E X = 0 ∧ E X * (1 + 1 - L) = 0) := by
    rw [hR]
    simp only [w746031, hf1, hf2, w698407]
    exact ⟨fun h => ⟨fun X hX => (h X).1 hX, fun X h1 h2 => (h X).2 ⟨h1, h2⟩⟩,
      fun h X => ⟨h.1 X, fun hX => h.2 X hX.1 hX.2⟩⟩
  have h5 := (w085930 g 𝔩 τ₀ h₀).2.2.2.2.2 N v hP
  rw [hK0]
  constructor
  · rintro ⟨h0, h1⟩
    have hc := (w557907 v J).1 (w623074 L E hL2 w519287 w454221 h0 h1)
    refine ⟨hτ, h₀.2.1, fun A hA => ?_⟩
    have hY : toR A ∈ w398963 𝔩 := Submodule.subset_span ⟨A, hA, rfl⟩
    have hN : (N : ℝ) ≠ 0 := by exact_mod_cast hP.1.ne'
    have w676859 := h5.2.1 _ hY
    have key : J * toR A - toR A * J =
        (N : ℝ)⁻¹ • v987712 (v.map (Int.cast : ℤ → ℝ)) (J * toR A - toR A * J) := by
      rw [hc, w676859, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul, inv_mul_cancel₀ hN, one_smul]
    rw [key]
    exact Submodule.smul_mem _ _ (h5.1 _)
  · intro hN
    exact w409947 L E hL2 ((w557907 v J).2 ((w085930 g 𝔩 τ hN).2.2.2.2.2 N v hP).2.2.2)

end w810138
