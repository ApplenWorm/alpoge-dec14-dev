import P.M80857
import P.M11623

set_option autoImplicit false
noncomputable section
namespace w810138
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace w107632
variable {g : ℕ}

open scoped MatrixOrder in
theorem v263823 {n : Type} [Fintype n] [DecidableEq n] (Q : Matrix n n ℝ) (hQ : Q.PosDef) :
    ∃ P : Matrix n n ℝ, Pᵀ * P = Q := by
  obtain ⟨P, hP⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hQ.posSemidef.nonneg
  exact ⟨P, by rw [hP, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]⟩

theorem w229953 (A B : v460876 g ℚ) : toR (A * B) = toR A * toR B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem w461544 (A B : v460876 g ℚ) : toR (A - B) = toR A - toR B := by ext i j; simp [toR]
theorem w083930 (A B : v460876 g ℚ) : toR (A + B) = toR A + toR B := by ext i j; simp [toR]
theorem w310661 (a : ℚ) (A : v460876 g ℚ) : toR (a • A) = (a : ℝ) • toR A := by ext i j; simp [toR]
theorem w728202 : toR (0 : v460876 g ℚ) = 0 := by ext i j; simp [toR]
theorem w510758 (A : v460876 g ℤ) : toR (v886128 A) = A.map (Int.castRingHom ℝ) := by ext i j; simp [toR, v886128]
theorem w378253 (A : v460876 g ℚ) : (toR A).trace = (A.trace : ℚ) :=
  (AddMonoidHom.map_trace (Rat.castHom ℝ) A).symm
theorem w646576 {𝔩 : Lie g} {A : v460876 g ℚ} (h : A ∈ 𝔩) : toR A ∈ w398963 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩

theorem w572909 {𝔩 : Lie g} (W : Submodule ℝ (v460876 g ℝ)) (h : ∀ A ∈ 𝔩, toR A ∈ W) : w398963 𝔩 ≤ W :=
  Submodule.span_le.2 (by rintro _ ⟨A, hA, rfl⟩; exact h A hA)

theorem w275349 {𝔩 : Lie g} (h : w522554 𝔩) : ∀ Y ∈ w398963 𝔩, w238469 Y := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have h1 := congrArg toR (h A hA)
    have w513829 : toR (J (Fin g) ℚ) = J (Fin g) ℝ := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> simp [toR, J, Matrix.one_apply, apply_ite]
    rw [w083930, w229953, w229953, w513829, w728202] at h1
    exact h1
  | zero => simp [w238469]
  | add x y _ _ hx hy =>
    unfold w238469 at *
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, hx, hy, add_zero]
  | smul a x _ hx =>
    unfold w238469 at *
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]

theorem w480038 {𝔥 𝔫 : Lie g} (h : 𝔥 ≤ 𝔫.normalizer) : ∀ a ∈ w398963 𝔥, ∀ z ∈ w398963 𝔫, a * z - z * a ∈ w398963 𝔫 := by
  intro a ha z hz
  refine w572909 ((w398963 𝔫).comap (LinearMap.mulRight ℝ z - LinearMap.mulLeft ℝ z)) (fun A hA => ?_) ha
  refine w572909 ((w398963 𝔫).comap (LinearMap.mulLeft ℝ (toR A) - LinearMap.mulRight ℝ (toR A)))
    (fun B hB => ?_) hz
  change toR A * toR B - toR B * toR A ∈ w398963 𝔫
  rw [← w229953, ← w229953, ← w461544]
  exact w646576 ((LieSubalgebra.mem_normalizer_iff _ A).1 (h hA) B hB)

theorem w862529 {𝔫 : Lie g}
    (h : ∀ A ∈ 𝔫, A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔫, ∃ B ∈ 𝔫, C = A * B - B * A}) (y : v460876 g ℝ)
    (hy : ∀ z ∈ w398963 𝔫, ∀ z' ∈ w398963 𝔫, (y * (z * z' - z' * z)).trace = 0) : ∀ w ∈ w398963 𝔫, (y * w).trace = 0 := by
  intro w hw
  refine w572909 (LinearMap.ker (Matrix.traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ y)) (fun A hA => ?_) hw
  change (y * toR A).trace = 0
  have hA' := h A hA
  clear hA
  induction hA' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, B, hB, rfl⟩ := hx
    rw [w461544, w229953, w229953]
    exact hy _ (w646576 hA) _ (w646576 hB)
  | zero => rw [w728202, Matrix.mul_zero, Matrix.trace_zero]
  | add x z _ _ hx hz => rw [w083930, Matrix.mul_add, Matrix.trace_add, hx, hz, add_zero]
  | smul a x _ hx => rw [w310661, Matrix.mul_smul, Matrix.trace_smul, hx, smul_zero]

theorem bound (m N : ℕ) : (2 * ((4 * m + 1) * N ^ 2)) ^ m ≤ (N + 2) ^ ((8 * m + 4) * m) := by
  rw [pow_mul]
  refine Nat.pow_le_pow_left ?_ m
  have h1 : 8 * m + 2 ≤ (N + 2) ^ (8 * m + 2) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (Nat.le_add_left 2 N) _)
  have h2 : N ^ 2 ≤ (N + 2) ^ 2 := Nat.pow_le_pow_left (Nat.le_add_right N 2) _
  calc 2 * ((4 * m + 1) * N ^ 2) = (8 * m + 2) * N ^ 2 := by ring
    _ ≤ (N + 2) ^ (8 * m + 2) * (N + 2) ^ 2 := Nat.mul_le_mul h1 h2
    _ = (N + 2) ^ (8 * m + 4) := by rw [← pow_add]

end w107632

open w107632 in
theorem w090654 (h1 : v804937) (h3 : w556393) (h5 : w311857) : w660895 := by
  intro g
  refine ⟨(8 * Fintype.card (w613553 g × w613553 g) + 4) * Fintype.card (w613553 g × w613553 g), ?_⟩
  intro 𝔥 𝔫 τ N w707706 w577662 hle w759487 w560020 hN
  obtain ⟨hcc, -, hQ, w557112, -⟩ := (h1 g).1 τ w707706.1
  obtain ⟨P, hP⟩ := v263823 _ hQ
  have w513159 : IsUnit P.det := by
    rw [← hP, Matrix.det_mul] at w557112
    exact IsUnit.of_mul_eq_one_right _ w557112
  obtain ⟨st, b, I, hst⟩ := v290977 P P⁻¹ (Matrix.mul_nonsing_inv P w513159) (Matrix.nonsing_inv_mul P w513159)
  rw [hP] at hst
  have hstab : ∀ 𝔩 : Lie g, w496948 𝔩 τ → ∀ x ∈ w398963 𝔩, st x ∈ w398963 𝔩 := by
    intro 𝔩 w235144 x hx
    have w217862 : xᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * x) := eq_neg_of_add_eq_zero_left (w275349 w235144.2.1 x hx)
    have e : w814766 τ * st x = w814766 τ * (w040329 τ * x * w040329 τ) := by
      rw [hst, w814766, Matrix.mul_neg, ← Matrix.mul_assoc, w217862, Matrix.neg_mul, Matrix.neg_mul, neg_neg,
        Matrix.mul_assoc (w040329 τ) x, Matrix.mul_assoc _ (w040329 τ), ← Matrix.mul_assoc (w040329 τ) (w040329 τ), hcc,
        Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    rw [hQ.isUnit.mul_left_cancel e]
    exact (h5 g 𝔩 τ w235144).1 x hx
  obtain ⟨-, -, -, w573381, -, hpr⟩ := h5 g 𝔥 τ w707706
  obtain ⟨-, -, ⟨N₀, hN₀⟩, hv₀, -, w699956⟩ := h5 g 𝔫 τ w577662
  obtain ⟨v, w573381⟩ := (w573381 N).1 hN
  obtain ⟨v₀, hv₀⟩ := (hv₀ N₀).1 hN₀
  obtain ⟨e1, e2, w694113, -⟩ := hpr N v w573381
  obtain ⟨p1, p2, w042049, -⟩ := w699956 N₀ v₀ hv₀
  have he : w682678 (w398963 𝔥) N (v.map (Int.castRingHom ℝ)) := ⟨e1, e2, w694113⟩
  have hp₀ : w682678 (w398963 𝔫) N₀ (v₀.map (Int.castRingHom ℝ)) := ⟨p1, p2, w042049⟩
  have w595136 : (N₀ : ℝ) ≠ 0 := by exact_mod_cast hN₀.1.ne'
  have hp : w682678 (w398963 𝔫) 1 ((N₀ : ℝ)⁻¹ • v₀.map (Int.castRingHom ℝ)) := by
    refine ⟨fun x => ?_, fun x hx => ?_, fun x y => ?_⟩
    · rw [w084188]; exact Submodule.smul_mem _ _ (hp₀.mem x)
    · rw [w084188, hp₀.id x hx, smul_smul, inv_mul_cancel₀ w595136]
    · rw [w084188, w084188, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, hp₀.sym]
  obtain ⟨D, hD, w348618, hB⟩ := I.den hN.1 he hp (hstab 𝔥 w707706) (hstab 𝔫 w577662)
    (w572909 _ fun A hA => w646576 (hle hA)) (w480038 w759487) (w862529 w560020)
  refine ⟨D, w348618.trans (bound _ N), hD, fun A => ?_⟩
  obtain ⟨B, hB1, w347809⟩ := hB A
  refine ⟨B, (((h3 g).2.2 𝔫).2.1 _).1 (by rwa [w510758]), fun Y hY => ?_⟩
  have h := w347809 _ (w646576 hY)
  rw [← w510758, ← w510758, ← Rat.cast_natCast, ← w310661, ← w461544, ← w229953, w378253] at h
  exact_mod_cast h

end w810138
