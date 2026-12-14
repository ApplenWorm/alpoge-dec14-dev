module

public import P.M84902

@[expose] public section

namespace w461327.E
open w387988 hiding w708722 w778826 w205162 w603106 w687274 w693188 w070543 w177813 w025190
  w520912 w189312 w274780 w378477 w806003 w793129 w335448 w121813 w699184

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

private theorem w824411 {h : ℝ} (hh : 0 < h) {d : ℕ → ℂ}
    (hd : ∀ τ : ℍ, HasSum (fun m => d m * qParam h τ ^ m) 0) (n : ℕ) : d n = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have key : ∀ τ : ℍ,
        HasSum (fun m => d (m + n) • qParam h τ ^ m) ((fun _ : ℍ => (0 : ℂ)) τ) := by
      intro τ
      have hq : qParam h τ ≠ 0 := qParam_ne_zero _
      have h1 := (hasSum_nat_add_iff' n).mpr (hd τ)
      have hs : ∑ i ∈ Finset.range n, d i * qParam h τ ^ i = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [ih i (Finset.mem_range.mp hi), zero_mul]
      rw [hs, sub_zero] at h1
      have h2 := h1.mul_left ((qParam h τ ^ n)⁻¹)
      rw [mul_zero] at h2
      convert h2 using 1
      funext m
      rw [smul_eq_mul, pow_add]
      field_simp
    have ht := tendsto_atImInfty_of_hasSum_qExpansion hh key
    simpa using tendsto_nhds_unique ht tendsto_const_nhds

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : w708722 p}
  {F : v167553 p → w892617 p → ℍ → ℂ} {ψ : v167553 p}

theorem w778826.v872794 (hF : w286646) (H : w778826 t N₀ m₀ c F) (hψ : ψ.w231743 t)
    (m : ℤ) (X : w892617 p) : c ψ m (-X) = c ψ m X := by
  obtain ⟨-, -, H⟩ := H
  obtain ⟨w354342, hinv, -, w800715, -⟩ := H ψ hψ
  have w962639 : ∀ τ : ℍ, ModularGroup.S • ModularGroup.S • τ = τ := by
    intro τ
    have hS : ModularGroup.S * ModularGroup.S = -1 :=
      Subtype.ext (by simpa using ModularGroup.S_mul_S_eq)
    rw [← mul_smul, hS, ModularGroup.SL_neg_smul, one_smul]
  have hsym : ∀ τ, F ψ (-X) τ = F ψ X τ := by
    intro τ
    have h1 := hinv X (ModularGroup.S • τ)
    rw [w962639] at h1
    simp_rw [hinv _ τ] at h1
    rw [h1, ← (hF p).1 (fun Z => F ψ Z τ) X, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Z _ => ?_
    ring
  rcases lt_or_ge m (-(m₀ : ℤ)) with hm | hm
  · rw [w800715 m _ hm, w800715 m _ hm]
  have hd : ∀ τ : ℍ, HasSum (fun n : ℕ => ((c ψ ((n : ℤ) - m₀) (-X) : ℂ) -
      c ψ ((n : ℤ) - m₀) X) * qParam p τ ^ n) 0 := by
    intro τ
    have h1 := ((w354342 (-X)).2 τ).sub ((w354342 X).2 τ)
    rw [hsym τ, sub_self] at h1
    simpa only [sub_mul] using h1
  have h0 := w824411 (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) hd
    (m + m₀).toNat
  rw [sub_eq_zero, Int.toNat_of_nonneg (by omega), add_sub_cancel_right] at h0
  exact_mod_cast h0

end w461327.E
