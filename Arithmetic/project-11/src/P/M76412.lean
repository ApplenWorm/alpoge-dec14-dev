import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Pi
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

noncomputable section
namespace w403962.w578840
open IntermediateField Module

open Polynomial in
private def w400037 {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι] (ε : ι → ℕ)
    (φ : (ι → F) →ₗ[F] F) : F[X] :=
  ∑ p, C (φ fun j => if p = j then 1 else 0) * X ^ ε p

open Polynomial in
private theorem w214841 {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι] (ε : ι → ℕ)
    (φ : (ι → F) →ₗ[F] F) (x : F) : (w400037 ε φ).eval x = φ fun p => x ^ ε p := by
  rw [w400037, eval_finsetSum, LinearMap.pi_apply_eq_sum_univ φ]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, smul_eq_mul, mul_comm]

open Polynomial in
private theorem w900237 {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (ε : ι → ℕ) (φ : (ι → F) →ₗ[F] F) : (w400037 ε φ).natDegree ≤ Finset.univ.sup ε :=
  natDegree_sum_le_of_forall_le _ _ fun p _ =>
    natDegree_C_mul_X_pow_le _ _ |>.trans (Finset.le_sup (Finset.mem_univ p))

open Polynomial in
private theorem w798023 {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    {ε : ι → ℕ} (hε : Function.Injective ε) {φ : (ι → F) →ₗ[F] F} (hφ : φ ≠ 0) :
    w400037 ε φ ≠ 0 := by
  have hcoeff : ∀ q, (w400037 ε φ).coeff (ε q) = φ fun j => if q = j then 1 else 0 := by
    intro q
    simp [w400037, hε.eq_iff]
  obtain ⟨q, hq⟩ : ∃ q, (φ fun j => if q = j then 1 else 0) ≠ 0 := by
    by_contra! h
    exact hφ (LinearMap.ext fun x => by simp [LinearMap.pi_apply_eq_sum_univ φ x, h])
  intro h0
  exact hq (by rw [← hcoeff q, h0, coeff_zero])

open Polynomial in
private theorem w052833 {F : Type*} [Field F] [CharZero F] [DecidableEq F]
    {P : F[X]} (hP : P ≠ 0) (T : Finset ℕ) :
    (T.filter fun j : ℕ => P.eval (j : F) = 0).card ≤ P.natDegree := by
  classical
  rw [← Finset.card_image_of_injective _ (Nat.cast_injective (R := F))]
  refine card_le_degree_of_subset_roots fun a ha => ?_
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ha
  exact (mem_roots hP).2 (Finset.mem_filter.1 hj).2

theorem w587849 {F ι κ : Type*} [Field F] [CharZero F] [Fintype ι] (ε : ι → ℕ)
    (hε : Function.Injective ε) (s : Finset κ) (W : κ → Submodule F (ι → F))
    (hW : ∀ l ∈ s, W l ≠ ⊤) :
    ∃ j : ℕ, j ≤ s.card * Finset.univ.sup ε ∧ ∀ l ∈ s, (fun p => (j : F) ^ ε p) ∉ W l := by
  classical
  have hex : ∀ l, ∃ φ : (ι → F) →ₗ[F] F, l ∈ s → φ ≠ 0 ∧ W l ≤ LinearMap.ker φ := by
    intro l
    by_cases hl : l ∈ s
    · obtain ⟨φ, h0, hle⟩ := (W l).exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 (hW l hl))
      exact ⟨φ, fun _ => ⟨h0, hle⟩⟩
    · exact ⟨0, fun h => absurd h hl⟩
  choose φ hφ using hex
  by_contra! h
  set N := s.card * Finset.univ.sup ε
  have hsub : Finset.range (N + 1) ⊆ s.biUnion fun l =>
      (Finset.range (N + 1)).filter fun j : ℕ => (w400037 ε (φ l)).eval (j : F) = 0 := by
    intro j hj
    obtain ⟨l, hl, hmem⟩ := h j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    refine Finset.mem_biUnion.2 ⟨l, hl, Finset.mem_filter.2 ⟨hj, ?_⟩⟩
    rw [w214841]
    exact LinearMap.mem_ker.1 ((hφ l hl).2 hmem)
  have hsum : ∑ l ∈ s, ((Finset.range (N + 1)).filter fun j : ℕ =>
      (w400037 ε (φ l)).eval (j : F) = 0).card ≤ ∑ _l ∈ s, Finset.univ.sup ε :=
    Finset.sum_le_sum fun l hl =>
      (w052833 (w798023 hε (hφ l hl).1) _).trans
        (w900237 ε _)
  have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le |>.trans hsum
  rw [Finset.sum_const, smul_eq_mul, Finset.card_range] at hcard
  omega

end w403962.w578840
