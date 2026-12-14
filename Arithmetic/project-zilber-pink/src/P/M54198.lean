import Mathlib
import P.M52385
import P.M19542
import P.M61749
import P.M50828
import P.M27385
import P.M34245
import P.M11400
set_option autoImplicit false

namespace w810138
open Matrix Polynomial

section Algebra
variable {n : Type} [Fintype n] [DecidableEq n]

private lemma w590587 (M : Matrix n n ℝ) (h : IsUnit M.det) :
    ∃ p : ℝ[X], M⁻¹ = aeval M p := by
  have hc : M.charpoly.coeff 0 ≠ 0 := by
    intro h0
    have w557112 := Matrix.det_eq_sign_charpoly_coeff M
    rw [h0, mul_zero] at w557112
    exact h.ne_zero w557112
  have h2 : aeval M (X * M.charpoly.divX + C (M.charpoly.coeff 0)) = 0 := by
    rw [X_mul_divX_add]; exact Matrix.aeval_self_charpoly M
  simp only [map_add, map_mul, aeval_X, aeval_C] at h2
  refine ⟨-C (M.charpoly.coeff 0)⁻¹ * M.charpoly.divX, Matrix.inv_eq_right_inv ?_⟩
  rw [map_mul, map_neg, aeval_C, Algebra.algebraMap_eq_smul_one, neg_mul, smul_mul_assoc, one_mul,
    mul_neg, mul_smul_comm, eq_neg_of_add_eq_zero_left h2, Algebra.algebraMap_eq_smul_one, smul_neg,
    neg_neg, smul_smul, inv_mul_cancel₀ hc, one_smul]

private lemma w964426 (V : Submodule ℝ (Matrix n n ℝ)) {J₀ Y : Matrix n n ℝ}
    (w751357 : ∀ a ∈ V, ∀ b ∈ V, a * b - b * a ∈ V) (w513829 : ∀ a ∈ V, J₀ * a - a * J₀ ∈ V)
    (hY : Y ∈ V) (hanti : J₀ * Y + Y * J₀ = 0) (p : ℝ[X]) : Y * aeval Y p * J₀ ∈ V := by
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  have w462571 : ∀ k : ℕ, Y ^ (k + 1) * J₀ ∈ V := by
    intro k
    induction k with
    | zero =>
      have h := w513829 Y hY
      rw [hJY, ← neg_add', ← two_smul ℝ, ← smul_neg] at h
      simpa using (V.smul_mem_iff two_ne_zero).mp h
    | succ k ih =>
      have h := w751357 Y hY _ ih
      have hc : Y ^ (k + 1) * J₀ * Y = -(Y ^ (k + 2) * J₀) := by
        rw [mul_assoc, hJY, mul_neg, ← mul_assoc, ← pow_succ]
      rw [hc, sub_neg_eq_add, ← mul_assoc, ← pow_succ', ← two_smul ℝ] at h
      exact (V.smul_mem_iff two_ne_zero).mp h
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, mul_add, add_mul]; exact V.add_mem hp hq
  | monomial k a =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm,
      smul_mul_assoc, ← pow_succ']
    exact V.smul_mem a (w462571 k)


private lemma w492884 {J₀ Y : Matrix n n ℝ} (hanti : J₀ * Y + Y * J₀ = 0)
    (hu : IsUnit (1 - Y * Y).det) : J₀ * (1 - Y * Y)⁻¹ = (1 - Y * Y)⁻¹ * J₀ := by
  set W := (1 - Y * Y)⁻¹
  have hWl : (1 - Y * Y) * W = 1 := mul_nonsing_inv _ hu
  have hWr : W * (1 - Y * Y) = 1 := nonsing_inv_mul _ hu
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  have w093997 : J₀ * (1 - Y * Y) = (1 - Y * Y) * J₀ := by
    rw [mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, hJY, neg_mul, mul_assoc, hJY, mul_neg,
      neg_neg, mul_assoc]
  calc J₀ * W = W * (1 - Y * Y) * J₀ * W := by rw [hWr, one_mul]
    _ = W * (J₀ * (1 - Y * Y)) * W := by rw [w093997]; simp only [mul_assoc]
    _ = W * J₀ * ((1 - Y * Y) * W) := by simp only [mul_assoc]
    _ = W * J₀ := by rw [hWl, mul_one]

private lemma w104268 {J J₀ Y : Matrix n n ℝ} (hanti : J₀ * Y + Y * J₀ = 0)
    (w513829 : J * (1 + Y) = (1 + Y) * J₀) (hu : IsUnit (1 - Y * Y).det) :
    J - J₀ = (2 : ℝ) • (Y + Y * Y) * (1 - Y * Y)⁻¹ * J₀ := by
  have w929143 := w492884 hanti hu
  set W := (1 - Y * Y)⁻¹
  have hWl : (1 - Y * Y) * W = 1 := mul_nonsing_inv _ hu
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  have e1 : J = (1 + Y) * (J₀ * (1 - Y)) * W := by
    calc J = J * ((1 + Y) * (1 - Y) * W) := by
          rw [show (1 + Y) * (1 - Y) = 1 - Y * Y by noncomm_ring, hWl, mul_one]
      _ = J * (1 + Y) * (1 - Y) * W := by simp only [mul_assoc]
      _ = (1 + Y) * (J₀ * (1 - Y)) * W := by rw [w513829]; simp only [mul_assoc]
  have e2 : J₀ * (1 - Y) = (1 + Y) * J₀ := by
    rw [mul_sub, mul_one, hJY, add_mul, one_mul, sub_neg_eq_add]
  have w694113 : (1 + Y) * ((1 + Y) * J₀) * W - J₀ =
      (1 + Y) * ((1 + Y) * J₀) * W - (1 - Y * Y) * W * J₀ := by rw [hWl, one_mul]
  rw [e1, e2, w694113, mul_assoc (1 + Y) _ W, mul_assoc (1 + Y) J₀ W, w929143, two_smul]
  noncomm_ring

private lemma w377426 {J₀ Y : Matrix n n ℝ} (hanti : J₀ * Y + Y * J₀ = 0)
    (hJ₀ : J₀ * J₀ = -1) (hu : IsUnit (1 - Y * Y).det) :
    (2 : ℝ) • (Y + Y * Y) * (1 - Y * Y)⁻¹ * J₀ +
        J₀ * ((2 : ℝ) • (Y + Y * Y) * (1 - Y * Y)⁻¹ * J₀) * J₀ =
      (2 : ℝ) • ((2 : ℝ) • Y * (1 - Y * Y)⁻¹ * J₀) := by
  have w929143 := w492884 hanti hu
  set W := (1 - Y * Y)⁻¹
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  have hY' : ∀ X, J₀ * (Y * X) = -(Y * (J₀ * X)) := fun X => by
    rw [← mul_assoc, hJY, neg_mul, mul_assoc]
  have hW' : ∀ X, J₀ * (W * X) = W * (J₀ * X) := fun X => by
    rw [← mul_assoc, w929143, mul_assoc]
  simp only [mul_assoc, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, hY', hW', hJ₀,
    mul_neg, neg_mul, neg_neg, mul_one, smul_add, smul_neg]
  module

private lemma w664318 {J₀ Y : Matrix n n ℝ} (hanti : J₀ * Y + Y * J₀ = 0)
    (hu : IsUnit (1 - Y * Y).det) :
    J₀ * ((2 : ℝ) • Y * (1 - Y * Y)⁻¹) + (2 : ℝ) • Y * (1 - Y * Y)⁻¹ * J₀ = 0 := by
  have w929143 := w492884 hanti hu
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← mul_assoc, hJY, neg_mul, mul_assoc,
    w929143, mul_assoc, ← smul_add, neg_add_cancel, smul_zero]

private lemma w376916 {J₀ Y : Matrix n n ℝ} (hanti : J₀ * Y + Y * J₀ = 0)
    (hJ₀ : J₀ * J₀ = -1) : J₀ * (Y * J₀) - Y * J₀ * J₀ = (2 : ℝ) • Y := by
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  rw [← mul_assoc, hJY, neg_mul, mul_assoc, hJ₀, two_smul]; noncomm_ring

end Algebra

variable {g : ℕ}


private lemma w412480 {𝔩 : Lie g} {τ : w300491 g} (h : w496948 𝔩 τ) :
    ∀ Y ∈ w398963 𝔩, w040329 τ * Y - Y * w040329 τ ∈ w398963 𝔩 := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact h.2.2 A hA
  | zero => simp
  | add x y _ _ hx hy =>
    have := add_mem hx hy
    rwa [show w040329 τ * x - x * w040329 τ + (w040329 τ * y - y * w040329 τ) = w040329 τ * (x + y) - (x + y) * w040329 τ by
      noncomm_ring] at this
  | smul a x _ hx =>
    have := Submodule.smul_mem _ a hx
    rwa [smul_sub, ← mul_smul_comm, ← smul_mul_assoc] at this

private lemma w840470 {τ : w300491 g} (hτ : τ ∈ w499241 g) {Y : v460876 g ℝ} (hY : w238469 Y)
    (hanti : w040329 τ * Y + Y * w040329 τ = 0) : (w814766 τ * Y).IsSymm := by
  obtain ⟨-, hC, -⟩ := (w550940 g).1 τ hτ
  unfold w238469 at hY hC
  have w706453 : Yᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * Y) := eq_neg_of_add_eq_zero_left hY
  have w039145 : (w040329 τ)ᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * w040329 τ) := eq_neg_of_add_eq_zero_left hC
  have w299347 : Y * w040329 τ = -(w040329 τ * Y) := eq_neg_of_add_eq_zero_right hanti
  unfold IsSymm w814766
  rw [transpose_mul, transpose_neg, transpose_mul, J_transpose]
  calc Yᵀ * -((w040329 τ)ᵀ * -J (Fin g) ℝ) = Yᵀ * ((w040329 τ)ᵀ * J (Fin g) ℝ) := by simp
    _ = -(Yᵀ * J (Fin g) ℝ * w040329 τ) := by rw [w039145]; noncomm_ring
    _ = J (Fin g) ℝ * (Y * w040329 τ) := by rw [w706453]; noncomm_ring
    _ = -(J (Fin g) ℝ * w040329 τ) * Y := by rw [w299347]; noncomm_ring

theorem w322059 : w080348 := by
  intro g 𝔩 τ₀ hN τ hτ
  have w242663 : τ₀ ∈ w499241 g := hN.1
  obtain ⟨w374248, w085813, hQ, -⟩ := (w550940 g).1 τ₀ w242663
  obtain ⟨hs, w916552⟩ := (w083142 g τ₀ w242663).1 τ hτ
  have h7 := w070936 g τ₀ w242663
  set s := co τ₀ τ with w333378
  set Y := w237774 τ₀ s with w474468
  have hsymm : s.IsSymm := hs.1
  obtain ⟨w058771, w500421⟩ := h7.1 s hsymm
  have hanti : w040329 τ₀ * Y + Y * w040329 τ₀ = 0 := by simpa [v034485] using w500421
  obtain ⟨hint, hpos⟩ := h7.2.2.1 s hs
  rw [w916552] at hint
  have w099264 : s ∈ slice 𝔩 τ₀ ↔ Y ∈ w398963 𝔩 := by
    rw [((h7.2.2.2 𝔩 hN).1 s)]; simp [hsymm, w474468]
  have hu : IsUnit (1 - Y * Y).det := by
    have := hpos.det_pos.ne'
    rw [det_mul] at this
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul this)
  have w751357 := ((w495906 g).2.2 𝔩).2.2.1
  have w513829 := w412480 hN
  have hD := w104268 hanti hint hu
  rw [w099264]
  simp only [v460018, Set.mem_ofPred_eq, hτ, true_and, hD]
  constructor
  · intro hmem
    have hconj := (w085930 g 𝔩 τ₀ hN).1 _ hmem
    have h1 := w377426 hanti w374248 hu
    have w691837 : (2 : ℝ) • Y * (1 - Y * Y)⁻¹ * w040329 τ₀ ∈ w398963 𝔩 := by
      have := Submodule.smul_mem _ (1 / 2 : ℝ) (Submodule.add_mem _ hmem hconj)
      rw [h1, smul_smul] at this
      simpa using this
    have ha₁ := w664318 hanti hu
    have w019538 : (2 : ℝ) • Y * (1 - Y * Y)⁻¹ ∈ w398963 𝔩 := by
      have := w513829 _ w691837
      rw [w376916 ha₁ w374248] at this
      simpa using (Submodule.smul_mem_iff _ (two_ne_zero)).mp this
    obtain ⟨q, hq⟩ := w110437 (w613553 g) (w814766 τ₀) Y hQ (w840470 w242663 w058771 hanti) hpos
    have w033702 : Y * w040329 τ₀ ∈ w398963 𝔩 := by
      have := w964426 _ w751357 w513829 w019538 ha₁ q
      rwa [← hq] at this
    have := w513829 _ w033702
    rw [w376916 hanti w374248] at this
    exact (Submodule.smul_mem_iff _ (two_ne_zero)).mp this
  · intro hmem
    obtain ⟨p, hp⟩ := w590587 _ hu
    have := w964426 _ w751357 w513829 hmem hanti (C 2 * (1 + X) * p.comp (1 - X * X))
    convert this using 1
    simp only [map_mul, map_add, map_one, aeval_X, aeval_C, aeval_comp, map_sub, hp]
    simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_add, add_mul, mul_one, mul_assoc, smul_add]

end w810138
