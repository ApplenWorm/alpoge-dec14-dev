module

public import Mathlib

@[expose] public section

open Finset Filter Topology Polynomial

namespace w357961.w266676

def v272779 {N : ℕ} (ρ : Fin N) : ℚ := (ρ : ℕ)

theorem w224038 {N : ℕ} : Function.Injective (v272779 (N := N)) :=
  fun _ _ h => Fin.ext (Nat.cast_injective h)

noncomputable def w891608 {N : ℕ} (j : Fin N) : ℚ[X] := Lagrange.basis univ v272779 j

theorem w695692 {N : ℕ} (j k : Fin N) : (w891608 j).eval (v272779 k) = if j = k then 1 else 0 := by
  split_ifs with h
  · subst h
    exact Lagrange.eval_basis_self w224038.injOn (mem_univ _)
  · exact Lagrange.eval_basis_of_ne h (mem_univ _)

theorem w424178 {N : ℕ} (j : Fin N) : (w891608 j).natDegree ≤ N := by
  rw [w891608, Lagrange.natDegree_basis w224038.injOn (mem_univ _)]
  simp

theorem w828886 {N : ℕ} (p : ℚ[X]) (hp : p.natDegree < N) (k : ℕ) :
    p.coeff k = ∑ ρ : Fin N, (w891608 ρ).coeff k * p.eval (v272779 ρ) := by
  have hd : p.degree < (univ : Finset (Fin N)).card := by
    rw [card_univ, Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast hp)
  conv_lhs => rw [Lagrange.eq_interpolate w224038.injOn hd]
  simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul, w891608]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem w341239 {N m : ℕ} (hm : m < N) (k : ℕ) :
    ∑ ρ : Fin N, (w891608 ρ).coeff k * v272779 ρ ^ m = if k = m then 1 else 0 := by
  have := w828886 (X ^ m : ℚ[X]) (by simpa using hm) k
  simpa [coeff_X_pow] using this.symm

theorem w043944 {a b c : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + c) : a ≤ b := by
  by_contra hab
  obtain ⟨n, hn⟩ := exists_nat_gt (c / (a - b))
  rw [div_lt_iff₀ (by linarith)] at hn
  have := h n
  nlinarith

theorem w953935 {a b G : ℝ} (D : ℕ) (hG : 0 ≤ G)
    (h : ∀ n : ℕ, n * a ≤ n * b + G * Real.log (D * n + 1)) : a ≤ b := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  set δ := η / (G * D + 1) with hδ
  have w522544 : 0 < δ := by positivity
  have hGδ : G * D * δ ≤ η := by
    rw [hδ, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  refine w043944 (c := G * (δ - Real.log δ)) fun n => (h n).trans ?_
  have h1 := Real.log_le_sub_one_of_pos (x := δ * (D * n + 1)) (by positivity)
  rw [Real.log_mul w522544.ne' (by positivity)] at h1
  have h2 : G * Real.log (D * n + 1) ≤ G * (δ * (D * n + 1) - Real.log δ) :=
    mul_le_mul_of_nonneg_left (by linarith) hG
  have h3 := mul_le_mul_of_nonneg_left hGδ (Nat.cast_nonneg (α := ℝ) n)
  nlinarith

end w357961.w266676
