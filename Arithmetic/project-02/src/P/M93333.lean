import P.M30414

noncomputable section

namespace w439130.w893729.Val

open Polynomial
open scoped NNReal

namespace w085881

variable {k : Type} [Field k] (β : Valuation k ℝ≥0)

def w165452 : AbsoluteValue k ℝ where
  toFun a := (β a : ℝ)
  map_mul' a b := by simp
  nonneg' a := NNReal.coe_nonneg _
  eq_zero' a := by simp
  add_le' a b := by
    have h : β (a + b) ≤ max (β a) (β b) := β.map_add a b
    have h' : (β (a + b) : ℝ) ≤ max (β a : ℝ) (β b : ℝ) := by exact_mod_cast h
    exact h'.trans (max_le_add_of_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))

theorem w578204 (a : k) : w165452 β a = (β a : ℝ) := rfl

theorem w587872 : IsNonarchimedean (w165452 β) := by
  intro a b
  simp only [w578204]
  exact_mod_cast β.map_add a b

theorem w977438 (p : k[X]) (c : k) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    w290733 (v115716 β) p c ρ = (taylor c p).gaussNorm (w165452 β) ρ := by
  unfold w290733
  apply le_antisymm
  · exact ciSup_le fun j => (taylor c p).le_gaussNorm (w165452 β) hρ j
  · obtain ⟨i, hi⟩ := (taylor c p).exists_eq_gaussNorm (w165452 β) ρ
    rw [hi]
    refine le_ciSup (f := fun j => v115716 β ((taylor c p).coeff j) * ρ ^ j)
      ⟨(taylor c p).gaussNorm (w165452 β) ρ, ?_⟩ i
    rintro _ ⟨j, rfl⟩
    exact (taylor c p).le_gaussNorm (w165452 β) hρ j

theorem w985936 (n : ℕ) : β (n : k) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact β.map_add_le ih (by simp)

theorem w623960 (c : k) (p : k[X]) : taylor c (derivative p) = derivative (taylor c p) := by
  simp [taylor_apply, derivative_comp]

theorem w940624 (c : k) {ρ : ℝ} (hρ : 0 ≤ ρ) (p : k[X]) (j : ℕ) :
    β ((taylor c p).coeff j) * ρ ^ j ≤ w290733 (v115716 β) p c ρ := by
  rw [w977438 β p c hρ]
  exact (taylor c p).le_gaussNorm (w165452 β) hρ j

theorem w571671 (c : k) {ρ : ℝ} (hρ : 0 ≤ ρ) (p : k[X]) :
    ∃ j, w290733 (v115716 β) p c ρ = β ((taylor c p).coeff j) * ρ ^ j := by
  rw [w977438 β p c hρ]
  exact (taylor c p).exists_eq_gaussNorm (w165452 β) ρ

end w085881

open w085881 in
theorem w692781 : w069303 := by
  intro k _ β c ρ hρ
  have h0 : (0 : ℝ) ≤ ρ := hρ.le
  refine ⟨w940624 β c h0, w571671 β c h0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    rw [w977438 β p c h0, gaussNorm_eq_zero_iff _ _ (fun x hx => by simpa [w578204] using hx) hρ,
      taylor_eq_zero]
  · intro p q
    rw [w977438 β _ c h0, w977438 β p c h0, w977438 β q c h0, map_add]
    exact isNonarchimedean_gaussNorm _ (w587872 β) h0 _ _
  · intro p q
    rw [w977438 β _ c h0, w977438 β p c h0, w977438 β q c h0, taylor_mul]
    exact gaussNorm_mul (w587872 β) hρ _ _
  · intro a
    rw [w977438 β _ c h0, taylor_C, gaussNorm_C, w578204]
  · intro a
    have ht : taylor c (X - C a) = X + C (c - a) := by
      rw [map_sub, taylor_X, taylor_C, C_sub]; ring
    apply le_antisymm
    · obtain ⟨j, hj⟩ := w571671 β c h0 (X - C a)
      rw [hj, ht]
      rcases j with _ | _ | j
      · simp
      · simp
      · simp only [coeff_add, coeff_X, coeff_C]
        simp
    · apply max_le
      · have h1 := w940624 β c h0 (X - C a) 1
        rw [ht] at h1
        simpa using h1
      · have h1 := w940624 β c h0 (X - C a) 0
        rw [ht] at h1
        simpa using h1
  · intro p
    obtain ⟨j, hj⟩ := w571671 β c h0 (derivative p)
    rw [hj, w623960, coeff_derivative]
    calc (β ((taylor c p).coeff (j + 1) * ((j : k) + 1)) : ℝ) * ρ ^ j * ρ
        ≤ β ((taylor c p).coeff (j + 1)) * ρ ^ (j + 1) := by
          rw [pow_succ, ← mul_assoc, map_mul, NNReal.coe_mul]
          gcongr
          have := w985936 β (j + 1)
          push_cast at this
          calc (β ((taylor c p).coeff (j + 1)) : ℝ) * β ((j : k) + 1)
              ≤ β ((taylor c p).coeff (j + 1)) * 1 := by gcongr; exact_mod_cast this
            _ = _ := mul_one _
      _ ≤ w290733 (v115716 β) p c ρ := w940624 β c h0 p (j + 1)

end w439130.w893729.Val
