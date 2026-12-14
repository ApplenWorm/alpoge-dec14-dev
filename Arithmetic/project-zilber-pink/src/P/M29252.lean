import Mathlib
import P.M17692
import P.M80857
set_option autoImplicit false

noncomputable section
namespace w810138
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private lemma w253632 (t u : w300491 g) : w805591 t * w073643 u = u - t := by
  simp [w805591, w073643, fromCols_mul_fromRows, sub_eq_add_neg]

private lemma w761364 (u D : w300491 g) (h₁ : D * D⁻¹ = 1) (h₂ : D⁻¹ * D = 1) :
    w073643 (u + D) * D⁻¹ * w805591 u - w073643 u * D⁻¹ * w805591 (u + D) = 1 := by
  have hl : ∀ X : w300491 g, D * (D⁻¹ * X) = X := fun X => by rw [← Matrix.mul_assoc, h₁, Matrix.one_mul]
  simp only [w073643, w805591]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_fromCols D⁻¹, mul_fromCols D⁻¹, fromRows_mul_fromCols,
    fromRows_mul_fromCols, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, ← fromBlocks_one, fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [Matrix.mul_neg, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one, h₁, h₂, hl]
    abel

private lemma w073411 (u D W s : w300491 g) (hD : D⁻¹ * D = 1) (hW : W * (D⁻¹ + s) = 1) :
    (1 + w073643 u * s * w805591 u) * w073643 (u + D) = w073643 (u + W) * (1 + s * D) := by
  have w285079 : W + W * s * D = D := by
    calc W + W * s * D = W * (D⁻¹ + s) * D := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc W D⁻¹ D, hD, Matrix.mul_one]
      _ = D := by rw [hW, Matrix.one_mul]
  have w036682 : (u + W) * (1 + s * D) = u + D + u * s * D := by
    have h : (u + W) * (1 + s * D) = u + u * s * D + (W + W * s * D) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]; abel
    rw [h, w285079]; abel
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc (w073643 u * s), w253632, add_sub_cancel_left]
  simp only [w073643, fromRows_mul, w036682, Matrix.one_mul]
  ext (i | i) j <;> simp [add_assoc]

private lemma w474984 (u D W s : w300491 g) (hD : D * D⁻¹ = 1) (hW : (D⁻¹ + s) * W = 1) :
    w805591 (u + D) * (1 - w073643 u * s * w805591 u) = (1 + D * s) * w805591 (u + W) := by
  have w102958 : W + D * s * W = D := by
    calc W + D * s * W = D * (D⁻¹ + s) * W := by
          rw [Matrix.mul_add, Matrix.add_mul, hD, Matrix.one_mul]
      _ = D := by rw [Matrix.mul_assoc, hW, Matrix.mul_one]
  have w036682 : (1 + D * s) * (-(u + W)) = -(u + D) + D * s * (-u) := by
    have h : (1 + D * s) * (-(u + W)) = -(u + D * s * u) - (W + D * s * W) := by
      simp only [Matrix.mul_neg, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]; abel
    rw [h, w102958, Matrix.mul_neg]; abel
  have h1 : w805591 (u + D) * (w073643 u * s * w805591 u) = -(D * s * w805591 u) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, w253632, sub_add_cancel_left, Matrix.neg_mul,
      Matrix.neg_mul]
  rw [Matrix.mul_sub, Matrix.mul_one, h1, sub_neg_eq_add]
  simp only [w805591, mul_fromCols, w036682, Matrix.mul_one]
  ext i (j | j) <;> simp

private lemma w676593 (u D W s : w300491 g) (hD : D * D⁻¹ = 1) (hW : (D⁻¹ + s) * W = 1) :
    (1 - w073643 u * s * w805591 u) * w073643 (u + W) = w073643 (u + D) * (1 - s * W) := by
  have w102958 : W + D * s * W = D := by
    calc W + D * s * W = D * (D⁻¹ + s) * W := by
          rw [Matrix.mul_add, Matrix.add_mul, hD, Matrix.one_mul]
      _ = D := by rw [Matrix.mul_assoc, hW, Matrix.mul_one]
  have w036682 : (u + D) * (1 - s * W) = u + W - u * s * W := by
    have h : (u + D) * (1 - s * W) = u - u * s * W + (D - D * s * W) := by
      simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]; abel
    rw [h, sub_eq_of_eq_add w102958.symm]; abel
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc (w073643 u * s), w253632, add_sub_cancel_left]
  simp only [w073643, fromRows_mul, w036682, Matrix.one_mul]
  ext (i | i) j <;> simp [sub_eq_add_neg]

private lemma w179576 (τ₀ s : w300491 g) : w596062 τ₀ s * w596062 τ₀ s = 0 := by
  simp only [w596062, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (w805591 (w199037 τ₀)) (w073643 (w199037 τ₀)), w253632, sub_self]
  simp

private lemma w761584 (τ : w300491 g) (hτ : (τ.map im).PosDef) (c : ℂ) (hc : c * c = -1) (z : w300491 g)
    (hz : z = (τ.map re).map ofReal + c • (τ.map im).map ofReal) :
    toC (w040329 τ) * w073643 z = c • w073643 z ∧ w805591 z * toC (w040329 τ) = -c • w805591 z := by
  set F : Matrix (Fin g) (Fin g) ℝ →+* w300491 g := (ofRealHom : ℝ →+* ℂ).mapMatrix
  have hF : ∀ A : Matrix (Fin g) (Fin g) ℝ, A.map ofReal = F A := fun _ => rfl
  have w557112 : IsUnit (τ.map im).det := (Matrix.isUnit_iff_isUnit_det _).1 hτ.isUnit
  have h₁ : F (τ.map im) * F (τ.map im)⁻¹ = 1 := by
    rw [← map_mul, Matrix.mul_nonsing_inv _ w557112, map_one]
  have h₂ : F (τ.map im)⁻¹ * F (τ.map im) = 1 := by
    rw [← map_mul, Matrix.nonsing_inv_mul _ w557112, map_one]
  have h₁' : ∀ M : w300491 g, F (τ.map im) * (F (τ.map im)⁻¹ * M) = M := fun M => by
    rw [← Matrix.mul_assoc, h₁, Matrix.one_mul]
  have h₂' : ∀ M : w300491 g, F (τ.map im)⁻¹ * (F (τ.map im) * M) = M := fun M => by
    rw [← Matrix.mul_assoc, h₂, Matrix.one_mul]
  have hcx : toC (w040329 τ) = fromBlocks (F (τ.map re) * F (τ.map im)⁻¹)
      (-(F (τ.map im) + F (τ.map re) * F (τ.map im)⁻¹ * F (τ.map re))) (F (τ.map im)⁻¹)
      (-(F (τ.map im)⁻¹ * F (τ.map re))) := by
    rw [toC, w040329, fromBlocks_map]
    simp only [hF, map_mul, map_add, map_neg]
  rw [hF, hF] at hz
  subst hz
  have hr : ∀ (A B : w300491 g), c • fromRows A B = fromRows (c • A) (c • B) := fun A B => by
    ext (i | i) j <;> simp
  have hl : ∀ (A B : w300491 g), -c • fromCols A B = fromCols (-c • A) (-c • B) := fun A B => by
    ext i (j | j) <;> simp
  refine ⟨?_, ?_⟩
  · rw [hcx, w073643, fromBlocks_mul_fromRows, hr]
    congr 1
    · simp only [mul_add, Matrix.mul_smul, Matrix.mul_assoc, h₂, Matrix.mul_one, smul_add, smul_smul,
        hc, neg_one_smul, neg_add]
      abel
    · simp only [mul_add, Matrix.mul_smul, h₂, Matrix.mul_one]
      abel
  · rw [hcx, w805591, fromCols_mul_fromBlocks, hl]
    congr 1
    · simp only [Matrix.one_mul, Matrix.neg_mul, add_mul, Matrix.smul_mul, h₁, neg_add, neg_smul]
      abel
    · simp only [Matrix.one_mul, Matrix.mul_neg, add_mul, Matrix.smul_mul, Matrix.mul_assoc,
        h₁', neg_neg, smul_add, smul_neg, smul_smul, hc, neg_smul, one_smul, neg_add, neg_mul]
      abel

private lemma w821709 (τ : w300491 g) : τ = (τ.map re).map ofReal + I • (τ.map im).map ofReal := by
  ext i j
  apply Complex.ext <;> simp

private lemma w869470 (τ : w300491 g) : w199037 τ = (τ.map re).map ofReal + (-I) • (τ.map im).map ofReal := by
  ext i j
  apply Complex.ext <;> simp [w199037]

private lemma w248970 {τ : w300491 g} (hτ : τ ∈ w499241 g) : v665522 τ * w073643 τ = w073643 τ := by
  rw [v665522, Matrix.smul_mul, (w761584 τ hτ.2 I I_mul_I τ (w821709 τ)).1, smul_smul]
  simp

private lemma w359292 {τ : w300491 g} (hτ : τ ∈ w499241 g) : v665522 τ * w073643 (w199037 τ) = -w073643 (w199037 τ) := by
  rw [v665522, Matrix.smul_mul, (w761584 τ hτ.2 (-I) (by simp) (w199037 τ) (w869470 τ)).1, smul_smul]
  simp

private lemma w204585 {τ : w300491 g} (hτ : τ ∈ w499241 g) : w805591 (w199037 τ) * v665522 τ = w805591 (w199037 τ) := by
  rw [v665522, Matrix.mul_smul, (w761584 τ hτ.2 (-I) (by simp) (w199037 τ) (w869470 τ)).2, smul_smul]
  simp

private lemma w385349 {τ₀ : w300491 g} (w242663 : τ₀ ∈ w499241 g) (s : w300491 g) :
    w596062 τ₀ s * v665522 τ₀ = w596062 τ₀ s ∧ v665522 τ₀ * w596062 τ₀ s = -w596062 τ₀ s := by
  refine ⟨?_, ?_⟩
  · rw [w596062, Matrix.mul_assoc, w204585 w242663]
  · simp only [w596062, ← Matrix.mul_assoc, w359292 w242663, Matrix.neg_mul]

private lemma w536040 {τ₀ : w300491 g} (w242663 : τ₀ ∈ w499241 g) (hD : IsUnit (τ₀ - w199037 τ₀).det)
    (s : w300491 g) (hs : IsUnit ((τ₀ - w199037 τ₀)⁻¹ + s).det) (w : w662671 g ℂ) (hw : w746031 w (w840275 τ₀ s)) :
    w805591 τ₀ * (1 - w596062 τ₀ s) * v987712 w (v665522 τ₀ + (2 : ℂ) • w596062 τ₀ s) * (1 + w596062 τ₀ s) * w073643 τ₀ = 0 := by
  have hD1 : (τ₀ - w199037 τ₀) * (τ₀ - w199037 τ₀)⁻¹ = 1 := mul_nonsing_inv _ hD
  have w750152 : (τ₀ - w199037 τ₀)⁻¹ * (τ₀ - w199037 τ₀) = 1 := nonsing_inv_mul _ hD
  have w537358 : ((τ₀ - w199037 τ₀)⁻¹ + s) * ((τ₀ - w199037 τ₀)⁻¹ + s)⁻¹ = 1 := mul_nonsing_inv _ hs
  have w390048 : ((τ₀ - w199037 τ₀)⁻¹ + s)⁻¹ * ((τ₀ - w199037 τ₀)⁻¹ + s) = 1 := nonsing_inv_mul _ hs
  have w952422 : w199037 τ₀ + (τ₀ - w199037 τ₀) = τ₀ := add_sub_cancel _ _
  have hξ : w596062 τ₀ s = w073643 (w199037 τ₀) * s * w805591 (w199037 τ₀) := rfl
  have hτ : w840275 τ₀ s = w199037 τ₀ + ((τ₀ - w199037 τ₀)⁻¹ + s)⁻¹ := rfl
  have hR := w073411 (w199037 τ₀) (τ₀ - w199037 τ₀) _ s w750152 w390048
  have hL := w474984 (w199037 τ₀) (τ₀ - w199037 τ₀) _ s hD1 w537358
  have hR' := w676593 (w199037 τ₀) (τ₀ - w199037 τ₀) _ s hD1 w537358
  rw [w952422, ← hξ, ← hτ] at hR hL hR'
  have w512847 : v665522 τ₀ + (2 : ℂ) • w596062 τ₀ s = (1 + w596062 τ₀ s) * v665522 τ₀ * (1 - w596062 τ₀ s) := by
    obtain ⟨h₁, h₂⟩ := w385349 w242663 s
    rw [add_mul, Matrix.one_mul, h₁, mul_sub, Matrix.mul_one, add_mul, h₂, w179576, add_zero, two_smul]
    abel
  have hk : w805591 (w840275 τ₀ s) * (v665522 τ₀ + (2 : ℂ) • w596062 τ₀ s) * w073643 (w840275 τ₀ s) = 0 := by
    rw [w512847]
    simp only [Matrix.mul_assoc]
    rw [hR', ← Matrix.mul_assoc (v665522 τ₀), w248970 w242663, ← Matrix.mul_assoc (1 + w596062 τ₀ s), hR]
    simp only [← Matrix.mul_assoc, w253632, sub_self, Matrix.zero_mul]
  have hk' := (hw _).1 hk
  rw [Matrix.mul_assoc _ (1 + w596062 τ₀ s), hR, hL]
  calc _ = (1 + (τ₀ - w199037 τ₀) * s) * (w805591 (w840275 τ₀ s) * v987712 w (v665522 τ₀ + (2 : ℂ) • w596062 τ₀ s) *
        w073643 (w840275 τ₀ s)) * (1 + s * (τ₀ - w199037 τ₀)) := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hk', Matrix.mul_zero, Matrix.zero_mul]

private lemma w311449 (v : w662671 g ℂ) (Y Z : v460876 g ℂ) : v987712 v (Y + Z) = v987712 v Y + v987712 v Z := by
  ext i j
  simp [v987712, mul_add, Finset.sum_add_distrib]

private lemma v501751 (v : w662671 g ℂ) (c : ℂ) (Y : v460876 g ℂ) : v987712 v (c • Y) = c • v987712 v Y := by
  ext i j
  simp [v987712, Finset.mul_sum, mul_left_comm]

private lemma w227500 (v : w662671 g ℂ) (Y Z : v460876 g ℂ) : v987712 v (Y - Z) = v987712 v Y - v987712 v Z := by
  ext i j
  simp [v987712, mul_sub, Finset.sum_sub_distrib]

private lemma w703214 (v : w662671 g ℤ) (Y : v460876 g ℝ) :
    v987712 (v.map (Int.cast : ℤ → ℂ)) (toC Y) = toC (v987712 (v.map (Int.cast : ℤ → ℝ)) Y) := by
  ext i j
  simp [v987712, toC]

private lemma w128584 (A B : v460876 g ℝ) : toC (A * B) = toC A * toC B :=
  Matrix.map_mul (f := Complex.ofRealHom)

private lemma w945738 (A B : v460876 g ℝ) : toC (A - B) = toC A - toC B := by
  ext i j
  simp [toC]

private lemma w065168 (r : ℝ) (A : v460876 g ℝ) : toC (r • A) = (r : ℂ) • toC A := by
  ext i j
  simp [toC]

private lemma w056794 (Y : v460876 g ℂ) : Y = toC (Y.map re) + I • toC (Y.map im) := by
  ext i j
  simp [toC, Complex.ext_iff]

private lemma w477117 {μ Q : v460876 g ℂ} {a b : Matrix (w613553 g) (Fin g) ℂ} {a' b' : Matrix (Fin g) (w613553 g) ℂ}
    {E : w300491 g} (hμ : μ * μ = 1) (hQ : μ * Q - Q * μ = -((2 : ℂ) • Q)) (hb : μ * b = -b) (hb' : b' * μ = b')
    (h1 : a * E * b' - b * E * a' = 1) (ha : a' * Q * a = 0) : Q = 0 := by
  have w031709 : μ * Q = Q * μ - (2 : ℂ) • Q := by rw [← sub_eq_zero, ← sub_add, hQ]; simp
  have w214103 : Q * μ = μ * Q + (2 : ℂ) • Q := by rw [w031709]; abel
  have e1 : μ * (Q * b) = (-3 : ℂ) • (Q * b) := by
    rw [← Matrix.mul_assoc, w031709, Matrix.sub_mul, Matrix.mul_assoc, hb, Matrix.smul_mul, Matrix.mul_neg]
    module
  have hQb : Q * b = 0 := by
    have w004267 : Q * b = (9 : ℂ) • (Q * b) := by
      calc Q * b = (μ * μ) * (Q * b) := by rw [hμ, Matrix.one_mul]
        _ = (9 : ℂ) • (Q * b) := by
          rw [Matrix.mul_assoc, e1, Matrix.mul_smul, e1, smul_smul]; norm_num
    have w376869 : (8 : ℂ) • (Q * b) = 0 := by
      rw [show (8 : ℂ) = 9 - 1 by norm_num, sub_smul, ← w004267, one_smul, sub_self]
    exact (smul_eq_zero.1 w376869).resolve_left (by norm_num)
  have e2 : b' * Q * μ = (3 : ℂ) • (b' * Q) := by
    rw [Matrix.mul_assoc, w214103, Matrix.mul_add, ← Matrix.mul_assoc, hb', Matrix.mul_smul]
    module
  have w959584 : b' * Q = 0 := by
    have w004267 : b' * Q = (9 : ℂ) • (b' * Q) := by
      calc b' * Q = b' * Q * (μ * μ) := by rw [hμ, Matrix.mul_one]
        _ = (9 : ℂ) • (b' * Q) := by
          rw [← Matrix.mul_assoc, e2, Matrix.smul_mul, e2, smul_smul]; norm_num
    have w376869 : (8 : ℂ) • (b' * Q) = 0 := by
      rw [show (8 : ℂ) = 9 - 1 by norm_num, sub_smul, ← w004267, one_smul, sub_self]
    exact (smul_eq_zero.1 w376869).resolve_left (by norm_num)
  have w456038 : ∀ X : v460876 g ℂ, b' * (Q * X) = 0 := fun X => by rw [← Matrix.mul_assoc, w959584, Matrix.zero_mul]
  have w475049 : ∀ X : Matrix (Fin g) (w613553 g) ℂ, Q * (b * X) = 0 := fun X => by
    rw [← Matrix.mul_assoc, hQb, Matrix.zero_mul]
  have w303567 : ∀ X : Matrix (Fin g) (w613553 g) ℂ, a' * (Q * (a * X)) = 0 := fun X => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ha, Matrix.zero_mul]
  calc Q = (a * E * b' - b * E * a') * Q * (a * E * b' - b * E * a') := by
        rw [h1, Matrix.one_mul, Matrix.mul_one]
    _ = 0 := by simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, w456038, w475049, w303567, Matrix.mul_zero,
        sub_self]

private lemma w230202 (h1 : v804937) (h3 : w556393) (h5 : w311857) (h7 : w438664) {τ₀ : w300491 g}
    (w242663 : τ₀ ∈ w499241 g) (hD : IsUnit (τ₀ - w199037 τ₀).det) {𝔥 : Lie g} {N : ℕ} {v : w662671 g ℤ}
    (hN : w496948 𝔥 τ₀) (hA : w668408 𝔥 τ₀) (hP : v547096 𝔥 N v) :
    v987712 (v.map (Int.cast : ℤ → ℂ)) (v665522 τ₀) = (N : ℂ) • v665522 τ₀ ∧ ∀ s : w300491 g, s.IsSymm →
      w805591 τ₀ * (v987712 (v.map (Int.cast : ℤ → ℂ)) (w596062 τ₀ s) - (N : ℂ) • w596062 τ₀ s) * w073643 τ₀ = 0 →
        s ∈ slice 𝔥 τ₀ := by
  obtain ⟨-, -, -, -, -, w424751⟩ := h5 g 𝔥 τ₀ hN
  obtain ⟨heR, heN, -, w393926⟩ := w424751 N v hP
  have hK : ∀ A : v460876 g ℝ, v987712 (v.map (Int.cast : ℤ → ℂ)) (toC (w040329 τ₀) * toC A - toC A * toC (w040329 τ₀)) =
      toC (w040329 τ₀) * v987712 (v.map (Int.cast : ℤ → ℂ)) (toC A) -
        v987712 (v.map (Int.cast : ℤ → ℂ)) (toC A) * toC (w040329 τ₀) := by
    intro A
    rw [← w128584, ← w128584, ← w945738, w703214, w393926, w703214, w945738, w128584, w128584]
  have w900903 : ∀ Y : v460876 g ℂ, v987712 (v.map (Int.cast : ℤ → ℂ)) (v665522 τ₀ * Y - Y * v665522 τ₀) =
      v665522 τ₀ * v987712 (v.map (Int.cast : ℤ → ℂ)) Y - v987712 (v.map (Int.cast : ℤ → ℂ)) Y * v665522 τ₀ := by
    intro Y
    have hY := w056794 Y
    have key : toC (w040329 τ₀) * Y - Y * toC (w040329 τ₀) =
        (toC (w040329 τ₀) * toC (Y.map re) - toC (Y.map re) * toC (w040329 τ₀)) +
          I • (toC (w040329 τ₀) * toC (Y.map im) - toC (Y.map im) * toC (w040329 τ₀)) := by
      conv_lhs => rw [hY]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      abel
    have w289126 : v987712 (v.map (Int.cast : ℤ → ℂ)) (toC (w040329 τ₀) * Y - Y * toC (w040329 τ₀)) =
        toC (w040329 τ₀) * v987712 (v.map (Int.cast : ℤ → ℂ)) Y - v987712 (v.map (Int.cast : ℤ → ℂ)) Y * toC (w040329 τ₀) := by
      rw [key, w311449, v501751, hK, hK]
      conv_rhs => rw [hY, w311449, v501751]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      abel
    simp only [v665522, Matrix.smul_mul, Matrix.mul_smul]
    rw [← smul_sub, v501751, w289126, smul_sub]
  have w952903 : v987712 (v.map (Int.cast : ℤ → ℂ)) (v665522 τ₀) = (N : ℂ) • v665522 τ₀ := by
    rw [v665522, v501751, w703214, heN _ hA.2.2, w065168, smul_comm, Complex.ofReal_natCast]
  refine ⟨w952903, fun s hs h => ?_⟩
  have w256839 : v665522 τ₀ * v665522 τ₀ = 1 := by
    have hm1 : toC (-1 : v460876 g ℝ) = -1 := by ext i j; simp [toC, Matrix.one_apply, apply_ite]
    rw [v665522, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← w128584, ((h1 g).1 τ₀ w242663).1, hm1]
    simp
  obtain ⟨hξμ, w450911⟩ := w385349 w242663 s
  have w437290 : v665522 τ₀ * w596062 τ₀ s - w596062 τ₀ s * v665522 τ₀ = (-2 : ℂ) • w596062 τ₀ s := by
    rw [w450911, hξμ]; module
  have w073606 : v665522 τ₀ * v987712 (v.map (Int.cast : ℤ → ℂ)) (w596062 τ₀ s) - v987712 (v.map (Int.cast : ℤ → ℂ)) (w596062 τ₀ s) * v665522 τ₀ =
      (-2 : ℂ) • v987712 (v.map (Int.cast : ℤ → ℂ)) (w596062 τ₀ s) := by
    rw [← w900903, w437290, v501751]
  have hQ : v665522 τ₀ * (v987712 (v.map (Int.cast : ℤ → ℂ)) (w596062 τ₀ s) - (N : ℂ) • w596062 τ₀ s) -
      (v987712 (v.map (Int.cast : ℤ → ℂ)) (w596062 τ₀ s) - (N : ℂ) • w596062 τ₀ s) * v665522 τ₀ =
        -((2 : ℂ) • (v987712 (v.map (Int.cast : ℤ → ℂ)) (w596062 τ₀ s) - (N : ℂ) • w596062 τ₀ s)) := by
    have e : v665522 τ₀ * (v987712 (v.map (Int.cast : ℤ → ℂ)) (w596062 τ₀ s) - (N : ℂ) • w596062 τ₀ s) -
        (v987712 (v.map (Int.cast : ℤ → ℂ)) (w596062 τ₀ s) - (N : ℂ) • w596062 τ₀ s) * v665522 τ₀ =
        (v665522 τ₀ * v987712 (v.map (Int.cast : ℤ → ℂ)) (w596062 τ₀ s) - v987712 (v.map (Int.cast : ℤ → ℂ)) (w596062 τ₀ s) * v665522 τ₀) -
          (N : ℂ) • (v665522 τ₀ * w596062 τ₀ s - w596062 τ₀ s * v665522 τ₀) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      abel
    rw [e, w073606, w437290]
    module
  have hsplit : w073643 τ₀ * (τ₀ - w199037 τ₀)⁻¹ * w805591 (w199037 τ₀) - w073643 (w199037 τ₀) * (τ₀ - w199037 τ₀)⁻¹ * w805591 τ₀ = 1 := by
    have := w761364 (w199037 τ₀) (τ₀ - w199037 τ₀) (Matrix.mul_nonsing_inv _ hD) (Matrix.nonsing_inv_mul _ hD)
    have hb : w199037 τ₀ + (τ₀ - w199037 τ₀) = τ₀ := by abel
    rwa [hb] at this
  have w577378 : v987712 (v.map (Int.cast : ℤ → ℂ)) (w596062 τ₀ s) = (N : ℂ) • w596062 τ₀ s :=
    sub_eq_zero.1 (w477117 w256839 hQ (w359292 w242663) (w204585 w242663) hsplit h)
  have happ : v987712 (v.map (Int.cast : ℤ → ℂ)) (w596062 τ₀ s) =
      toC (v987712 (v.map (Int.cast : ℤ → ℝ)) ((w596062 τ₀ s).map re)) +
        I • toC (v987712 (v.map (Int.cast : ℤ → ℝ)) ((w596062 τ₀ s).map im)) := by
    conv_lhs => rw [w056794 (w596062 τ₀ s)]
    rw [w311449, v501751, w703214, w703214]
  have w023342 : ∀ i j, v987712 (v.map (Int.cast : ℤ → ℝ)) ((w596062 τ₀ s).map re) i j = N * (w596062 τ₀ s).map re i j ∧
      v987712 (v.map (Int.cast : ℤ → ℝ)) ((w596062 τ₀ s).map im) i j = N * (w596062 τ₀ s).map im i j := by
    intro i j
    have := congrFun (congrFun (happ.symm.trans w577378) i) j
    simp only [toC, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Complex.ext_iff] at this
    simpa using this
  have hpos : (N : ℝ) ≠ 0 := by exact_mod_cast hP.1.ne'
  have hmem : ∀ X : v460876 g ℝ, (∀ i j, v987712 (v.map (Int.cast : ℤ → ℝ)) X i j = N * X i j) → X ∈ w398963 𝔥 := by
    intro X hX
    have hX' : X = (N : ℝ)⁻¹ • v987712 (v.map (Int.cast : ℤ → ℝ)) X := by
      ext i j
      rw [Matrix.smul_apply, hX, smul_eq_mul, inv_mul_cancel_left₀ hpos]
    rw [hX']
    exact Submodule.smul_mem _ _ (heR X)
  have hcs : w596062 τ₀ s ∈ v015092 𝔥 := by
    rw [w056794 (w596062 τ₀ s)]
    exact (((h3 g).2.2 𝔥).1 _ _).2 ⟨hmem _ fun i j => (w023342 i j).1, hmem _ fun i j => (w023342 i j).2⟩
  exact (((h7 g τ₀ w242663).2.2.2 𝔥 hN).2.1 s).2 ⟨hs, hcs⟩


theorem w231670.w311706 : v804937 → w556393 → w311857 → w939296 → w438664 → w753698 → w670964 := by
  intro h1 h3 h5 w911673 h7 w206190 g τ₀ w242663
  obtain ⟨w734129, w036863, w448073, -⟩ := w911673 g τ₀ w242663
  have hD : IsUnit (τ₀ - w199037 τ₀).det := by
    have h0 : (0 : w300491 g) ∈ w739387 τ₀ := by rw [← w448073]; exact (w734129 τ₀ w242663).1
    have h := (w036863 0 h0).2.2
    rw [add_zero] at h
    exact isUnit_nonsing_inv_det_iff.1 (isUnit_iff_ne_zero.2 h)
  refine ⟨w385349 w242663, fun s hs w hw =>
    w536040 w242663 hD s (isUnit_iff_ne_zero.2 (w036863 s hs).2.2) w hw, ?_⟩
  intro 𝔥 N v hA hP
  exact w230202 h1 h3 h5 h7 w242663 hD ((w206190 g τ₀).2.1 𝔥 hA).1 hA hP

end w810138
