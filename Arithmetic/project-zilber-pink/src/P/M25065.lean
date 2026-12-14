import P.M08029
import P.M63759

set_option autoImplicit false
noncomputable section
namespace w581521.w418758
open Matrix Complex w810138 w810138.w994896
open scoped Kronecker
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def w427383 {R : Type} (Y : Matrix ι ι R) : Matrix (ι × ι) Unit R := Matrix.of fun p _ => Y p.1 p.2
theorem w140184 {R : Type} [CommRing R] (X Y : Matrix ι ι R) : (X ⊗ₖ (1 : Matrix ι ι R)) * w427383 Y = w427383 (X * Y) := by
  ext ⟨i, j⟩ u; simp [w427383, mul_apply, Fintype.sum_prod_type, one_apply]
omit [DecidableEq ι] in
theorem w258657 (X Y : Matrix ι ι ℚ) : ((w427383 Xᵀ)ᵀ * w427383 Y).trace = (X * Y).trace := by
  simp only [trace, diag, w427383, mul_apply, Fintype.sum_prod_type_right, transpose_apply, of_apply, Fintype.sum_unique]
theorem w794211 (O : Subring (Matrix ι ι ℤ)) {N : ℕ} (hN : 0 < N) (h : ∀ x, N • x ∈ O) :
    ∃ (n : ℕ) (B : Matrix (ι × ι) (Fin n) ℚ) (B' : Matrix (Fin n) (ι × ι) ℚ), w914793 B ∧ B * B' = 1 ∧ B' * B = 1 ∧
      (∀ w ∈ O, w914793 (B' * (w622489 w ⊗ₖ (1 : Matrix ι ι ℚ)) * B)) ∧
      (∀ z : Matrix (Fin n) Unit ℚ, w914793 z → ∃ w ∈ O, B * z = w427383 (w622489 w)) ∧ w914793 (B' * w427383 1) := by
  let cur : (ι × ι → ℤ) →ₗ[ℤ] Matrix ι ι ℤ :=
    { toFun x := Matrix.of fun i j => x (i, j), map_add' _ _ := rfl, map_smul' _ _ := rfl }
  obtain ⟨n, B, C, a, b, m⟩ := w502884 ((AddSubgroup.toIntSubmodule O.toAddSubgroup).comap cur) N fun x => h (cur x)
  replace m : ∀ x, cur x ∈ O ↔ ∃ y, B *ᵥ y = x := m
  have w314287 : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have b' : ((N : ℚ)⁻¹ • w622489 C) * w622489 B = 1 := by
    rw [Matrix.smul_mul, ← w865032, b, w331641, w005516, inv_smul_smul₀ w314287]
  have key : ∀ (μ : Type) (X : Matrix (ι × ι) μ ℤ), (∀ j, cur (fun p => X p j) ∈ O) → w914793 (((N : ℚ)⁻¹ • w622489 C) * w622489 X) :=
    fun μ X hX => by
      choose y hy using fun j => (m _).1 (hX j)
      have : X = B * (Matrix.of y)ᵀ := by ext p j; exact (congrFun (hy j) p).symm
      rw [this, w865032, ← Matrix.mul_assoc, b', Matrix.one_mul]; exact w108499 _
  refine ⟨n, w622489 B, (N : ℚ)⁻¹ • w622489 C, w108499 _, ?_, b', fun w hw => ?_, fun z hz => ?_, ?_⟩
  · rw [Matrix.mul_smul, ← w865032, a, w331641, w005516, inv_smul_smul₀ w314287]
  · have : w622489 w ⊗ₖ (1 : Matrix ι ι ℚ) = w622489 (w ⊗ₖ (1 : Matrix ι ι ℤ)) := by ext p q; simp [w622489, one_apply]
    rw [this, Matrix.mul_assoc, ← w865032]
    refine key _ _ fun j => ?_
    have e : cur (fun p => ((w ⊗ₖ (1 : Matrix ι ι ℤ)) * B) p j) = w * cur fun         p => B p j := by
      ext r s; exact congrFun (congrFun (w140184 w (cur fun p => B p j)) (r, s))      ()
    rw [e]
    exact O.mul_mem hw ((m _).2 ⟨Pi.single j 1, by ext p; simp⟩)
  · obtain ⟨z, rfl⟩ := hz.ex
    exact ⟨_, (m _).2 ⟨fun i => z i (), rfl⟩, by rw [← w865032]; rfl⟩
  · rw [← w005516]; exact key Unit (w427383 1) fun _ => O.one_mem

theorem w947739 {G : ℕ} (f : w613553 G ≃ ι) {Q : Matrix ι (w613553 G) ℚ} {Q' : Matrix (w613553 G) ι ℚ} (h2 : Q' * Q = 1) {Ω : Matrix ι ι ℚ}
    (w976298 : Ω.submatrix f f = J (Fin G) ℚ) (h : Qᵀ * Ω * Q = J (Fin G) ℚ) :
    ∃ α ∈ symplecticGroup (Fin G) ℚ, ∀ X : Matrix ι ι ℚ, α * X.submatrix f f * α⁻¹ = Q' * X * Q := by
  have a : Q'.submatrix id f * Q.submatrix f id = 1 := by rw [submatrix_mul_equiv, h2]; rfl
  have b : (Q.submatrix f id)ᵀ * J (Fin G) ℚ * Q.submatrix f id = J (Fin G) ℚ := by
    nth_rw 1 [← w976298]
    rw [transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, h]; rfl
  refine ⟨Q'.submatrix id f, SymplecticGroup.mem_iff'.2 ?_, fun X => ?_⟩
  · nth_rw 1 [← b]
    rw [← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc, mul_eq_one_comm.1 a, transpose_one, one_mul, mul_one]
  · rw [inv_eq_right_inv a, submatrix_mul_equiv, submatrix_mul_equiv]; rfl
end
variable {g : ℕ}
abbrev w646443 (g : ℕ) := w613553 g × w135023
abbrev w997872 (g : ℕ) := Fintype.card (Fin g × w646443 g)
def f670928 (g : ℕ) : Fin (w997872 g) ≃ Fin g × w646443 g := (Fintype.equivFin _).symm

theorem w346712 (O : Subring (v460876 g ℤ)) {N : ℕ} (hN : 0 < N) (h : ∀ x, N • x ∈ O) :
    ∃ α ∈ symplecticGroup (Fin (w997872 g)) ℚ,
      (∀ w ∈ O, J (Fin g) ℤ * wᵀ * -J (Fin g) ℤ ∈ O → w914793 (α * v231836 (w221971 (f670928 g)) ℚ (v886128 w) * α⁻¹)) ∧
      (∀ Y, w914793 (α * v231836 (w221971 (f670928 g)) ℚ Y * α⁻¹) → ∃ w ∈ O, v886128 w = Y) ∧
      ∀ A : v460876 g ℤ, ∃ A' : v460876 (w997872 g) ℤ, ∀ Y, (v886128 A' * (α * v231836 (w221971 (f670928 g)) ℚ Y * α⁻¹)).trace = (v886128 A * Y).trace := by
  obtain ⟨n, B, B', z, w747348, w583709, w462446, w810668, w623347⟩ := w794211 O hN h
  have w355749 : ∀ {μ : Type} (X : Matrix (w613553 g × w613553 g) μ ℚ), B * (B' * X) = X := fun X => by
    rw [← Matrix.mul_assoc, w747348, Matrix.one_mul]
  obtain ⟨y₀, w623347, w709898⟩ : ∃ y₀ : Matrix (Fin n) Unit ℚ, w914793 y₀ ∧ B * y₀ = w427383 (1 : v460876 g ℚ) := ⟨_, w623347, w355749 _⟩
  have w331617 : ∀ {μ : Type} (X : Matrix (w613553 g × w613553 g) μ ℚ), B'ᵀ * (Bᵀ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, ← transpose_mul, w747348, transpose_one, Matrix.one_mul]
  have km : ∀ {μ : Type} (X Y : v460876 g ℚ) (Z : Matrix (w613553 g × w613553 g) μ ℚ), (X ⊗ₖ (1 : v460876 g ℚ)) * ((Y ⊗ₖ (1 : v460876 g ℚ)) * Z) =
      ((X * Y) ⊗ₖ (1 : v460876 g ℚ)) * Z := fun X Y Z => by rw [← Matrix.mul_assoc, ← mul_kronecker_mul, mul_one]
  obtain ⟨G, Q, Q', w087246, w105579, w358612, w862949, p, i, zp, w174531, w343697, -⟩ := w362200 (Bᵀ * (J (Fin g) ℚ ⊗ₖ (1 : v460876 g ℚ)) * B)
    (B' * ((-J (Fin g) ℚ) ⊗ₖ (1 : v460876 g ℚ)) * B'ᵀ) ((z.v159054.mul ((show w914793 (J (Fin g) ℚ) by rw [← w407383]; exact w108499 _).w595371 w469384)).mul z)
    (by
      have : (-J (Fin g) ℚ) ⊗ₖ (1 : v460876 g ℚ) = -(J (Fin g) ℚ ⊗ₖ (1 : v460876 g ℚ)) := by ext i j; simp
      rw [transpose_mul, transpose_mul, transpose_transpose, w122443, J_transpose, transpose_one, this, Matrix.neg_mul,
        Matrix.mul_neg, Matrix.mul_assoc])
    (by simp only [Matrix.mul_assoc, w331617, km, neg_mul, J_squared, neg_neg, one_kronecker_one, Matrix.one_mul, w583709])
  have r : ∀ (C : Matrix (Fin n) (w613553 g × w613553 g) ℚ) (R : Matrix (w613553 G) (Fin n × w135023) ℚ)
      (X : Matrix (w613553 g × w613553 g) (w613553 g × w613553 g) ℚ),
      R * (C ⊗ₖ (1 : Matrix w135023 w135023 ℚ)) * (X ⊗ₖ (1 : Matrix w135023 w135023 ℚ)) * ((B ⊗ₖ (1 : Matrix w135023 w135023 ℚ)) * Q) =
        R * ((C * X * B) ⊗ₖ (1 : Matrix w135023 w135023 ℚ)) * Q := fun C R X => by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc R, Matrix.mul_assoc R, ← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, mul_one]
  obtain rfl : G = w997872 g := by
    have t1 := trace_mul_comm Q Q'
    have t2 := trace_mul_comm B B'
    rw [w087246, w105579, trace_one, trace_one, Nat.cast_inj] at t1
    rw [w747348, w583709, trace_one, trace_one, Nat.cast_inj] at t2
    simp only [w997872, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at t1 t2 ⊢
    rw [← t2] at t1; nlinarith
  have d : ∀ Y : v460876 g ℚ, ((Y ⊗ₖ (1 : v460876 g ℚ)) ⊗ₖ (1 : Matrix w135023 w135023 ℚ)).submatrix
      ((w221971 (f670928 g)).trans (Equiv.prodAssoc _ _ _).symm) ((w221971 (f670928 g)).trans (Equiv.prodAssoc _ _ _).symm) =
        v231836 (w221971 (f670928 g)) ℚ Y := fun Y => by
    rw [w389470, ← one_kronecker_one (m := w613553 g) (n := w135023)]; ext a b; exact mul_assoc _ _ _
  obtain ⟨α, a1, a2⟩ := w947739 ((w221971 (f670928 g)).trans (Equiv.prodAssoc _ _ _).symm) (Q := (B ⊗ₖ (1 : Matrix w135023 w135023 ℚ)) * Q)
    (Q' := Q' * (B' ⊗ₖ (1 : Matrix w135023 w135023 ℚ))) (by
      have := r B' Q' 1
      rwa [one_kronecker_one, Matrix.mul_one, Matrix.mul_one, w583709, one_kronecker_one, Matrix.mul_one, w105579] at this)
    ((d _).trans (w589499 _ _)) (by rw [transpose_mul, w122443, transpose_one, r, w358612])
  have a3 : ∀ Y, α * v231836 (w221971 (f670928 g)) ℚ Y * α⁻¹ = Q' * ((B' * (Y ⊗ₖ (1 : v460876 g ℚ)) * B) ⊗ₖ (1 : Matrix w135023 w135023 ℚ)) * Q :=
    fun Y => by rw [← d, a2, r]
  have w560602 : ∀ Y : v460876 g ℚ, B * (p * (α * v231836 (w221971 (f670928 g)) ℚ Y * α⁻¹) * i * y₀) = w427383 Y := fun Y => by
    rw [a3, w343697]; simp only [Matrix.mul_assoc, w355749, w709898, w140184, mul_one]
  refine ⟨α, a1, fun w w247127 w187560 => ?_, fun Y y => ?_, fun A => ?_⟩
  · rw [a3]
    refine w862949 _ (w462446 w w247127) ?_
    have := (w462446 _ w187560).v159054
    rw [w865032, w865032, w589972, w407383, show w622489 wᵀ = (v886128 w)ᵀ from rfl] at this
    simpa only [transpose_mul, w122443, transpose_one, transpose_neg, J_transpose, neg_neg, transpose_transpose,
      Matrix.mul_assoc, w355749, km] using this
  · obtain ⟨w, w247127, w187560⟩ := w810668 _ (((zp.mul y).mul w174531).mul w623347)
    rw [w560602] at w187560
    exact ⟨w, w247127, by ext a b; exact (congrFun (congrFun w187560 (a, b)) ()).symm⟩
  · have w470140 : w914793 (w427383 (v886128 A)ᵀ)ᵀ := fun _ _ => w108499 A _ _
    obtain ⟨A', e⟩ := ((w174531.mul w623347).mul (w470140.mul (z.mul zp))).ex
    refine ⟨A', fun Y => ?_⟩
    rw [← w258657 (v886128 A), ← w560602 Y, show v886128 A' = _ from e, Matrix.mul_assoc (i * _), trace_mul_comm]
    simp only [Matrix.mul_assoc]

end w581521.w418758
