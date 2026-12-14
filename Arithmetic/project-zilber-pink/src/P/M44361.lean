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
  · exact h ▸ Lagrange.eval_basis_self w224038.injOn (mem_univ j)
  · exact Lagrange.eval_basis_of_ne h (mem_univ k)

theorem w424178 {N : ℕ} (j : Fin N) : (w891608 j).natDegree ≤ N := by
  rw [w891608, Lagrange.natDegree_basis w224038.injOn (mem_univ j)]
  simp

theorem w828886 {N : ℕ} (p : ℚ[X]) (hp : p.natDegree < N) (k : ℕ) :
    p.coeff k = ∑ ρ : Fin N, (w891608 ρ).coeff k * p.eval (v272779 ρ) := by
  have hd : p.degree < (univ : Finset (Fin N)).card := by
    rw [card_univ, Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast hp)
  conv_lhs => rw [Lagrange.eq_interpolate w224038.injOn hd]
  rw [Lagrange.interpolate_apply, finsetSum_coeff]
  exact sum_congr rfl fun ρ _ => (coeff_C_mul _).trans (mul_comm _ _)

theorem w341239 {N m : ℕ} (hm : m < N) (k : ℕ) :
    ∑ ρ : Fin N, (w891608 ρ).coeff k * v272779 ρ ^ m = if k = m then 1 else 0 := by
  simpa [coeff_X_pow] using
    (w828886 (X ^ m : ℚ[X]) (by rwa [natDegree_X_pow]) k).symm

theorem w043944 {a b c : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + c) : a ≤ b := by
  by_contra hab
  obtain ⟨n, hn⟩ := exists_nat_gt (c / (a - b))
  rw [div_lt_iff₀ (sub_pos.2 (not_le.1 hab))] at hn
  nlinarith [h n]

theorem w953935 {a b G : ℝ} (D : ℕ) (hG : 0 ≤ G)
    (h : ∀ n : ℕ, n * a ≤ n * b + G * Real.log (D * n + 1)) : a ≤ b := by
  have w378007 : 0 ≤ G * D := mul_nonneg hG D.cast_nonneg
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨δ, hδ, w843660⟩ : ∃ δ > 0, G * D * δ ≤ η :=
    ⟨η / (G * D + 1), div_pos hη (by linarith), by
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)]; nlinarith⟩
  have key : ∀ n : ℕ, n * a ≤ n * (b + G * D * δ) + G * (δ - Real.log δ) := by
    intro n
    have hl := Real.log_le_sub_one_of_pos (mul_pos hδ (by positivity : (0 : ℝ) < D * n + 1))
    rw [Real.log_mul hδ.ne' (by positivity)] at hl
    nlinarith [h n, mul_le_mul_of_nonneg_left hl hG]
  linarith [w043944 key]

end w357961.w266676
