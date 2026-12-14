module

public import P.M26907
public import P.M15119

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w430360

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w272756 {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {w231743 : w177254 L β₀ A a c B} {K₀ Q cH w908345 w402844 w066321 : ℕ}
    (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321) (p : R.supp) {κ : Type} [Fintype κ]
    {S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ} (h : (R.L' p).w727536 w231743.a₀ S n J) (k : κ) (τ : L ≃ₐ[ℚ] L) (j : ℕ)
    (hf : (R.L' p).flat w231743.a₀ (S k) τ j ≠ 0) : (R.L' p).w368455 j ≤ w231743.a₀ := by
  set E := R.L' p with hE
  have hη := E.g.w890138
  have hβ := E.g.w751549
  have hN := E.w477225
  have ha0 : 0 < w231743.a₀ := h.w643409
  set μ := E.w368455 j * Real.exp E.w348346 with hμ
  have w380722 : μ ∈ E.w317654 j := w716291.w416854 E j
  have hμ0 : 0 < μ := mul_pos (mul_pos hβ (Real.exp_pos _)) (Real.exp_pos _)
  have hS : S k τ (Real.log (w231743.a₀ / μ)) ≠ 0 := by
    have h1 : 1 ≤ sInf ((fun ν => S k τ (Real.log (w231743.a₀ / ν))) '' E.w317654 j) := by
      by_contra hlt
      push_neg at hlt
      exact hf (Nat.floor_eq_zero.mpr hlt)
    have hbdd : BddBelow ((fun ν => S k τ (Real.log (w231743.a₀ / ν))) '' E.w317654 j) :=
      ⟨0, by rintro _ ⟨ν, -, rfl⟩; exact h.nonneg k τ _⟩
    have h2 : sInf ((fun ν => S k τ (Real.log (w231743.a₀ / ν))) '' E.w317654 j) ≤ S k τ (Real.log (w231743.a₀ / μ)) :=
      csInf_le hbdd ⟨μ, w380722, rfl⟩
    intro h0
    rw [h0] at h2
    linarith
  obtain ⟨-, hsupp⟩ := h.supp k τ _ hS
  have w354342 : w231743.a₀ * Real.exp (-Real.log (w231743.a₀ / μ)) = μ := by
    have w485610 : w231743.a₀ ≠ 0 := ha0.ne'
    have w370043 : μ ≠ 0 := hμ0.ne'
    rw [Real.exp_neg, Real.exp_log (div_pos ha0 hμ0)]
    field_simp
  rw [w354342] at hsupp
  have hk : j + 1 ≤ E.w646443 - E.m₁ := by
    have h4 : Real.exp ((j : ℝ) * E.N₁ * E.g.η + E.w348346) ≤ Real.exp (((E.w646443 - E.m₁ : ℕ) : ℝ) * E.N₁ * E.g.η) := by
      have h3 : E.g.β * Real.exp ((j : ℝ) * E.N₁ * E.g.η + E.w348346) ≤
          E.g.β * Real.exp (((E.w646443 - E.m₁ : ℕ) : ℝ) * E.N₁ * E.g.η) := by
        rw [Real.exp_add, ← mul_assoc]
        exact hsupp
      exact le_of_mul_le_mul_left h3 hβ
    rw [Real.exp_le_exp] at h4
    have hl : E.w348346 = ((E.N₁ : ℝ) - 1) * E.g.η := rfl
    rw [hl] at h4
    have h5 : ((j : ℝ) * E.N₁ + (E.N₁ - 1)) * E.g.η ≤ (((E.w646443 - E.m₁ : ℕ) : ℝ) * E.N₁) * E.g.η := by
      linarith
    have w911673 := le_of_mul_le_mul_right h5 hη
    by_contra hlt
    push_neg at hlt
    have h7 : ((E.w646443 - E.m₁ : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.lt_succ_iff.mp hlt
    have hN' : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast hN
    nlinarith [mul_le_mul_of_nonneg_right h7 (by linarith : (0 : ℝ) ≤ E.N₁)]
  have w627974 : (j : ℝ) ≤ (E.w646443 : ℝ) - 1 - E.m₁ := by
    have w376869 : j + 1 + E.m₁ ≤ E.w646443 := by omega
    have w004267 : ((j + 1 + E.m₁ : ℕ) : ℝ) ≤ E.w646443 := by exact_mod_cast w376869
    push_cast at w004267
    linarith
  have w595136 : (0 : ℝ) ≤ E.N₁ := Nat.cast_nonneg _
  have w668084 : E.g.β = R.β := R.w174129 p.1 p.2
  have hmono : E.w368455 j ≤ E.g.β * Real.exp (((E.w646443 : ℝ) - 1 - E.m₁) * E.N₁ * E.g.η) :=
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w627974 w595136) hη.le)) hβ.le
  have htop : E.g.β * Real.exp (((E.w646443 : ℝ) - 1 - E.m₁) * E.N₁ * E.g.η) < w231743.h * w231743.x := by
    rw [w668084]
    exact R.w183221 p.1 p.2
  have ha : w231743.a₀ = w231743.h * w231743.x := rfl
  rw [ha]
  exact (hmono.trans_lt htop).le

end w920300.w430360
