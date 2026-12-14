import Mathlib
import P.M52385
import P.M19542
import P.M61749
import P.M27385
import P.M54198
import P.M11101
set_option autoImplicit false

namespace w810138

open Matrix Complex Polynomial

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private lemma w750193 {𝔩 : Lie g} {τ : w300491 g} (h : w496948 𝔩 τ) {Y : v460876 g ℝ}
    (hY : Y ∈ w398963 𝔩) : w040329 τ * Y - Y * w040329 τ ∈ w398963 𝔩 := by
  unfold w398963 w600514 at hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact h.2.2 A hA
  | zero => simp
  | add x y _ _ hx hy =>
    convert add_mem hx hy using 1
    noncomm_ring
  | smul c x _ hx =>
    convert Submodule.smul_mem _ c hx using 1
    rw [smul_sub, mul_smul_comm, smul_mul_assoc]

private lemma w341294 {𝔩 : Lie g} (h : w522554 𝔩) {Y : v460876 g ℝ} (hY : Y ∈ w398963 𝔩) : w238469 Y := by
  unfold w398963 w600514 at hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have hA' := congrArg (Rat.castHom ℝ).mapMatrix (h A hA)
    rw [map_add, map_mul, map_mul, map_zero] at hA'
    have w513829 : (J (Fin g) ℚ).map (Rat.cast : ℚ → ℝ) = J (Fin g) ℝ := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, one_apply, apply_ite]
    unfold w238469
    simpa [RingHom.mapMatrix_apply, Matrix.transpose_map, w513829] using hA'
  | zero => simp [w238469]
  | add x y _ _ hx hy =>
    unfold w238469 at *
    rw [transpose_add, add_mul, mul_add]
    calc _ = (xᵀ * J (Fin g) ℝ + J (Fin g) ℝ * x) + (yᵀ * J (Fin g) ℝ + J (Fin g) ℝ * y) := by abel
      _ = 0 := by rw [hx, hy, add_zero]
  | smul c x _ hx =>
    unfold w238469 at *
    rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, hx, smul_zero]

private lemma w861077 {S : Matrix (Fin g) (Fin g) ℝ} (h : w238469 (v509967 S)) : S.IsSymm := by
  unfold w238469 v509967 at h
  simp only [Matrix.J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add] at h
  have h' := congrArg Matrix.toBlocks₂₂ h
  have h0 : toBlocks₂₂ (0 : v460876 g ℝ) = 0 := by ext; simp [toBlocks₂₂]
  simp [h0] at h'
  exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg, add_comm] using h')).symm

private lemma w565270 (S : Matrix (Fin g) (Fin g) ℝ) : v509967 S * v509967 S = 0 := by
  simp [v509967, fromBlocks_multiply]

private lemma w382215 (τ : w300491 g) (S : Matrix (Fin g) (Fin g) ℝ) (a : ℝ) :
    w040329 (τ + (a : ℂ) • S.map ofReal) =
      w040329 τ + a • (v509967 S * w040329 τ - w040329 τ * v509967 S) - a ^ 2 • (v509967 S * w040329 τ * v509967 S) := by
  have w795422 : (τ + (a : ℂ) • S.map ofReal).map re = τ.map re + a • S := by ext i j; simp
  have w588651 : (τ + (a : ℂ) • S.map ofReal).map im = τ.map im := by ext i j; simp
  simp only [w040329, v509967, w795422, w588651, fromBlocks_multiply, fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  generalize τ.map re = x
  generalize (τ.map im)⁻¹ = w
  generalize τ.map im = y
  rw [fromBlocks_inj]
  simp only [zero_mul, mul_zero, zero_add, add_zero, neg_zero, smul_zero, neg_add_rev,
    add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_neg, smul_add, smul_neg, smul_smul, mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | module

private lemma w784708 {W : Submodule ℂ (w300491 g)} (w S c : w300491 g)
    (h : ∀ a : ℝ, (w + (a : ℂ) • S).adjugate - (w + (a : ℂ) • S).det • c ∈ W) (z : ℂ) :
    (w + z • S).adjugate - (w + z • S).det • c ∈ W := by
  let M : Matrix (Fin g) (Fin g) ℂ[X] := w.map C + (X : ℂ[X]) • S.map C
  let F : Matrix (Fin g) (Fin g) ℂ[X] := M.adjugate - M.det • c.map C
  have hF : ∀ t : ℂ, F.map (eval t) = (w + t • S).adjugate - (w + t • S).det • c := by
    intro t
    have hM : (evalRingHom t).mapMatrix M = w + t • S := by ext i j; simp [M]; ring
    have h1 := (evalRingHom t).map_adjugate M
    have h2 := (evalRingHom t).map_det M
    rw [hM] at h1 h2
    ext i j
    have h3 := congrFun (congrFun h1 i) j
    simp only [RingHom.mapMatrix_apply, map_apply, coe_evalRingHom] at h3 h2
    simp [F, h3, h2]
  rw [← hF, ← Submodule.Quotient.mk_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  let ψ : w300491 g →ₗ[ℂ] ℂ := φ ∘ₗ W.mkQ
  have hψ : ∀ N : w300491 g, ψ N = ∑ i, ∑ j, N i j * ψ (single i j 1) := by
    intro N
    conv_lhs => rw [matrix_eq_sum_single N]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
  let p : ℂ[X] := ∑ i, ∑ j, F i j * C (ψ (single i j 1))
  have hp : ∀ t, eval t p = ψ (F.map (eval t)) := by
    intro t
    rw [hψ]
    simp only [p, eval_finsetSum, eval_mul, eval_C, map_apply]
  have hp0 : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective ofReal_injective)
    rintro _ ⟨a, rfl⟩
    change eval (a : ℂ) p = 0
    rw [hp, hF]
    simp only [ψ, LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero W).mpr (h a), map_zero]
  have hz := hp z
  rw [hp0, eval_zero] at hz
  exact hz.symm

theorem w798249 : w406144 := by
  intro g 𝔩 τ S hN hn z hz
  have hτ : τ ∈ w499241 g := hN.1
  have hS : S.IsSymm := w861077 (w341294 hN.2.1 hn)
  have h1 : v509967 S * w040329 τ - w040329 τ * v509967 S ∈ w398963 𝔩 := by
    have h := neg_mem (w750193 hN hn)
    rwa [neg_sub] at h
  have h2 : v509967 S * w040329 τ * v509967 S ∈ w398963 𝔩 := by
    have h3 := ((w495906 g).2.2 𝔩).2.2.1 _ hn _ h1
    have hnn := w565270 S
    have e : w040329 τ * v509967 S * v509967 S = 0 := by rw [mul_assoc, hnn, mul_zero]
    have h4 : v509967 S * w040329 τ * v509967 S = (-(1 / 2 : ℝ)) • (v509967 S * (v509967 S * w040329 τ - w040329 τ * v509967 S) -
        (v509967 S * w040329 τ - w040329 τ * v509967 S) * v509967 S) := by
      simp only [mul_sub, sub_mul, ← mul_assoc, hnn, zero_mul, e]
      module
    rw [h4]
    exact Submodule.smul_mem _ _ h3
  have w688553 : ∀ a : ℝ, τ + (a : ℂ) • S.map ofReal ∈ v460018 𝔩 τ := by
    intro a
    have w588651 : (τ + (a : ℂ) • S.map ofReal).map im = τ.map im := by ext i j; simp
    refine ⟨⟨hτ.1.add ((hS.map _).smul _), w588651 ▸ hτ.2⟩, ?_⟩
    rw [w382215]
    have e : w040329 τ + a • (v509967 S * w040329 τ - w040329 τ * v509967 S) - a ^ 2 • (v509967 S * w040329 τ * v509967 S) - w040329 τ =
        a • (v509967 S * w040329 τ - w040329 τ * v509967 S) - a ^ 2 • (v509967 S * w040329 τ * v509967 S) := by abel
    rw [e]
    exact sub_mem (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)
  set w := τ - w199037 τ with hw
  have w734129 : ∀ u : ℂ, co τ (τ + u • S.map ofReal) = (w + u • S.map ofReal)⁻¹ - w⁻¹ := by
    intro u
    rw [co, hw]
    congr 2
    abel
  have w557112 : ∀ u : ℂ, τ + u • S.map ofReal ∈ w499241 g → (w + u • S.map ofReal).det ≠ 0 := by
    intro u hu h0
    have h := ((w083142 g τ hτ).2.1 _ ((w083142 g τ hτ).1 _ hu).1).2.2
    rw [w734129, ← hw, show w⁻¹ + ((w + u • S.map ofReal)⁻¹ - w⁻¹) = (w + u • S.map ofReal)⁻¹ by abel,
      det_nonsing_inv, h0, Ring.inverse_zero] at h
    exact h rfl
  have w036682 : ∀ a : ℝ, (w + (a : ℂ) • S.map ofReal).adjugate -
      (w + (a : ℂ) • S.map ofReal).det • w⁻¹ ∈ slice 𝔩 τ := by
    intro a
    have hs := (w322059 g 𝔩 τ hN _ (w688553 a).1).1 (w688553 a)
    have hd := w557112 a (w688553 a).1
    rw [w734129] at hs
    convert Submodule.smul_mem _ (w + (a : ℂ) • S.map ofReal).det hs using 1
    rw [Matrix.inv_def (w + (a : ℂ) • S.map ofReal), smul_sub, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ hd,
      one_smul]
  have hd := w557112 z hz
  rw [w322059 g 𝔩 τ hN _ hz, w734129]
  convert Submodule.smul_mem (slice 𝔩 τ) ((w + z • S.map ofReal).det)⁻¹
    (w784708 w (S.map ofReal) w⁻¹ w036682 z) using 1
  rw [smul_sub, smul_smul, inv_mul_cancel₀ hd, one_smul, Matrix.inv_def (w + z • S.map ofReal),
    Ring.inverse_eq_inv']

end w810138
