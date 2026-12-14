import Mathlib
import P.M52385
import P.M19542
import P.M27385
import P.M34245
set_option autoImplicit false

noncomputable section
namespace w810138.v415492
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

lemma w770566 {g : ℕ} (J W : v460876 g ℝ) (w513829 : J * J = -1)
    (hW : J * W = -(W * J)) : W.trace = 0 := by
  have h1 : (W * J * J).trace = -W.trace := by
    rw [Matrix.mul_assoc, w513829, Matrix.mul_neg, Matrix.mul_one, Matrix.trace_neg]
  have h2 : (W * J * J).trace = W.trace := by
    rw [Matrix.trace_mul_comm (W * J) J, ← Matrix.mul_assoc, hW, Matrix.neg_mul,
      Matrix.mul_assoc, w513829, Matrix.mul_neg, Matrix.mul_one, neg_neg]
  linarith

lemma w242545 {n : Type} [Fintype n] [DecidableEq n]
    (Z P : Matrix n n ℝ) (hP : P.PosDef) (w512847 : Z ≠ 0) : 0 < (Z * P * Zᵀ).trace := by
  have key : ∀ i, (Z * P * Zᵀ).diag i = Z i ⬝ᵥ (P *ᵥ Z i) := fun i => by
    simp [Matrix.diag, Matrix.mul_mul_apply]
  obtain ⟨i, hi⟩ : ∃ i, Z i ≠ 0 := by
    by_contra h
    push Not at h
    exact w512847 (funext h)
  unfold Matrix.trace
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
  · rw [key]
    by_cases hj : Z j = 0
    · simp [hj]
    · simpa using (hP.dotProduct_mulVec_pos hj).le
  · rw [key]
    simpa using hP.dotProduct_mulVec_pos hi

open scoped MatrixOrder in
lemma w144402 {g : ℕ} (Q Y P : v460876 g ℝ) (hQ : Q.PosDef) (hP : P.PosDef)
    (w941570 : Q * Y = Yᵀ * Q) (hY : Y ≠ 0) : 0 < (Y * Y * (P * Q)).trace := by
  obtain ⟨C, hC⟩ : ∃ C : v460876 g ℝ, Q = Cᵀ * C := by
    refine ⟨CFC.sqrt Q, ?_⟩
    have h0 : 0 ≤ Q := hQ.posSemidef.nonneg
    have hs : (CFC.sqrt Q)ᵀ = CFC.sqrt Q := by
      have := (CFC.sqrt_nonneg Q).posSemidef.isHermitian
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using this
    rw [hs, CFC.sqrt_mul_sqrt_self Q h0]
  have w523108 : C * Y ≠ 0 := by
    intro h
    apply hY
    have w174912 : Q * Y = 0 := by rw [hC, Matrix.mul_assoc, h, Matrix.mul_zero]
    have hu := (Matrix.isUnit_iff_isUnit_det Q).1 hQ.isUnit
    calc Y = Q⁻¹ * Q * Y := by rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
      _ = 0 := by rw [Matrix.mul_assoc, w174912, Matrix.mul_zero]
  have e : (Y * Y * (P * Q)).trace = (C * Y * P * (C * Y)ᵀ).trace := by
    rw [show Y * Y * (P * Q) = (Y * Y * P) * Q by noncomm_ring,
      Matrix.trace_mul_comm (Y * Y * P) Q,
      show Q * (Y * Y * P) = (Q * Y) * Y * P by noncomm_ring, w941570, hC, Matrix.transpose_mul,
      show Yᵀ * (Cᵀ * C) * Y * P = (Yᵀ * Cᵀ) * (C * Y * P) by noncomm_ring,
      Matrix.trace_mul_comm (Yᵀ * Cᵀ) (C * Y * P)]
  rw [e]
  exact w242545 (C * Y) P hP w523108

lemma w084665 {g : ℕ} (J₀ J Y N : v460876 g ℝ) (hJ₀ : J₀ * J₀ = -1)
    (hanti : J₀ * Y + Y * J₀ = 0) (hrel : J * (1 + Y) = (1 + Y) * J₀)
    (hMN : (1 - Y * Y) * N = 1) (hNM : N * (1 - Y * Y) = 1) :
    -(J₀ * J).trace = (2 * g : ℝ) + 2 * (Y * Y * N).trace := by
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  have w093997 : J₀ * (Y * Y) = Y * Y * J₀ := by
    calc J₀ * (Y * Y) = J₀ * Y * Y := by rw [Matrix.mul_assoc]
      _ = -(Y * J₀) * Y := by rw [hJY]
      _ = -(Y * (J₀ * Y)) := by noncomm_ring
      _ = -(Y * -(Y * J₀)) := by rw [hJY]
      _ = Y * Y * J₀ := by noncomm_ring
  have w112325 : J₀ * (1 - Y * Y) = (1 - Y * Y) * J₀ := by
    calc J₀ * (1 - Y * Y) = J₀ - J₀ * (Y * Y) := by noncomm_ring
      _ = J₀ - Y * Y * J₀ := by rw [w093997]
      _ = (1 - Y * Y) * J₀ := by noncomm_ring
  have w368594 : J₀ * N = N * J₀ := by
    calc J₀ * N = (N * (1 - Y * Y)) * J₀ * N := by rw [hNM, Matrix.one_mul]
      _ = N * ((1 - Y * Y) * J₀) * N := by noncomm_ring
      _ = N * (J₀ * (1 - Y * Y)) * N := by rw [w112325]
      _ = N * J₀ * ((1 - Y * Y) * N) := by noncomm_ring
      _ = N * J₀ := by rw [hMN, Matrix.mul_one]
  have w513829 : J = (1 + Y) * J₀ * (1 - Y) * N := by
    calc J = J * ((1 - Y * Y) * N) := by rw [hMN, Matrix.mul_one]
      _ = J * (1 + Y) * (1 - Y) * N := by noncomm_ring
      _ = (1 + Y) * J₀ * (1 - Y) * N := by rw [hrel]
  have w896890 : J₀ * (1 + Y) = (1 - Y) * J₀ := by
    calc J₀ * (1 + Y) = J₀ + (J₀ * Y + Y * J₀) - Y * J₀ := by noncomm_ring
      _ = (1 - Y) * J₀ := by rw [hanti]; noncomm_ring
  have key : J₀ * J = -((1 - Y * Y) * N + Y * Y * N + Y * Y * N - Y * N - Y * N) := by
    rw [w513829]
    calc J₀ * ((1 + Y) * J₀ * (1 - Y) * N) = (J₀ * (1 + Y)) * J₀ * (1 - Y) * N := by noncomm_ring
      _ = (1 - Y) * (J₀ * J₀) * (1 - Y) * N := by rw [w896890]; noncomm_ring
      _ = _ := by rw [hJ₀]; noncomm_ring
  have w212592 : (Y * N).trace = 0 := by
    refine w770566 J₀ (Y * N) hJ₀ ?_
    calc J₀ * (Y * N) = (J₀ * Y) * N := by rw [Matrix.mul_assoc]
      _ = -(Y * J₀) * N := by rw [hJY]
      _ = -(Y * (J₀ * N)) := by noncomm_ring
      _ = -(Y * (N * J₀)) := by rw [w368594]
      _ = -(Y * N * J₀) := by noncomm_ring
  rw [key, Matrix.trace_neg, neg_neg, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_add, hMN, Matrix.trace_one, w212592]
  simp only [Fintype.card_sum, Fintype.card_fin]
  push_cast
  ring

lemma w920416 {g : ℕ} (τ₀ τ : w300491 g) (h₀ : τ₀ ∈ w499241 g) (h : τ ∈ w499241 g)
    (w713276 : τ ≠ τ₀) : (2 * g : ℝ) < -(w040329 τ₀ * w040329 τ).trace := by
  obtain ⟨w340827, w588720, w320212, -⟩ := w083142 g τ₀ h₀
  obtain ⟨w777322, w450493, w559112, -⟩ := w070936 g τ₀ h₀
  obtain ⟨w948124, w098143, w686030, -⟩ := (w550940 g).1 τ₀ h₀
  have w361782 : co τ₀ τ ∈ w739387 τ₀ := (w340827 τ h).1
  have hus : w840275 τ₀ (co τ₀ τ) = τ := (w340827 τ h).2
  obtain ⟨w058771, w440436⟩ := w777322 (co τ₀ τ) w361782.1
  obtain ⟨hrel, hR⟩ := w559112 (co τ₀ τ) w361782
  rw [hus] at hrel
  unfold w814766 at hR w686030
  have hanti : w040329 τ₀ * w237774 τ₀ (co τ₀ τ) + w237774 τ₀ (co τ₀ τ) * w040329 τ₀ = 0 := by
    simpa [v034485, LinearMap.mem_ker] using w440436
  have w597482 : w237774 τ₀ (co τ₀ τ) ≠ 0 := by
    intro hY
    have hz : w237774 τ₀ 0 = 0 := by ext i j; simp [w237774, w596062]
    obtain ⟨s', -, huniq⟩ := w450493 0 (Submodule.zero_mem _) (by simp [w238469])
    have hs0 : co τ₀ τ = 0 :=
      (huniq _ ⟨w361782.1, hY⟩).trans (huniq 0 ⟨Matrix.isSymm_zero, hz⟩).symm
    apply w713276
    calc τ = w840275 τ₀ (co τ₀ τ) := hus.symm
      _ = w840275 τ₀ (co τ₀ τ₀) := by rw [hs0, w320212]
      _ = τ₀ := (w340827 τ₀ h₀).2
  generalize w237774 τ₀ (co τ₀ τ) = Y at w058771 hanti hrel hR w597482
  generalize w040329 τ₀ = J₀ at w948124 w098143 hanti hrel hR w686030 ⊢
  generalize w040329 τ = J at hrel ⊢
  generalize w880091 : -(Matrix.J (Fin g) ℝ * J₀) = Q₀ at hR w686030
  have w941570 : Q₀ * Y = Yᵀ * Q₀ := by
    have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
    have w373371 : Matrix.J (Fin g) ℝ * Y = -(Yᵀ * Matrix.J (Fin g) ℝ) :=
      eq_neg_of_add_eq_zero_right w058771
    rw [← w880091]
    calc -(Matrix.J (Fin g) ℝ * J₀) * Y = -(Matrix.J (Fin g) ℝ * (J₀ * Y)) := by noncomm_ring
      _ = -(Matrix.J (Fin g) ℝ * -(Y * J₀)) := by rw [hJY]
      _ = (Matrix.J (Fin g) ℝ * Y) * J₀ := by noncomm_ring
      _ = -(Yᵀ * Matrix.J (Fin g) ℝ) * J₀ := by rw [w373371]
      _ = Yᵀ * -(Matrix.J (Fin g) ℝ * J₀) := by noncomm_ring
  have w505083 : IsUnit (Q₀ * (1 - Y * Y)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 hR.isUnit
  have hNM : ((Q₀ * (1 - Y * Y))⁻¹ * Q₀) * (1 - Y * Y) = 1 := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ w505083]
  have hMN : (1 - Y * Y) * ((Q₀ * (1 - Y * Y))⁻¹ * Q₀) = 1 := mul_eq_one_comm.1 hNM
  have e := w084665 J₀ J Y _ w948124 hanti hrel hMN hNM
  have hpos := w144402 Q₀ Y _ w686030 hR.inv w941570 w597482
  linarith

end w810138.v415492
