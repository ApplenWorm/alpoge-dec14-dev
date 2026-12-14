import P.M84621

noncomputable section
namespace w439130.v819083
open w351061 NumberField Height MvPolynomial Module w439130.V w439130.V.w618655 w439130.w906888
  w439130.w906888.w487073
open w439130.v819083.w842224
open Fintype (card)

private theorem w149400 {S U d : ℝ} {g : ℕ} (hS : 0 ≤ S) (hd : 0 ≤ d)
    (hU : U ≤ g * (g * S + g * d)) :
    1 / (((g + 1) ^ 3 : ℕ) + 1 : ℝ) * (S + U) ≤ 1 / (g + 1) * S + d := by
  push_cast
  set c : ℝ := (g : ℝ)
  have hc : 0 ≤ c := Nat.cast_nonneg g
  have hc1 : (0 : ℝ) < c + 1 := by linarith
  set T := S / (c + 1)
  have hT : 0 ≤ T := div_nonneg hS hc1.le
  have hST : S = T * (c + 1) := by simp only [T]; field_simp
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity), one_div_mul_eq_div]
  change S + U ≤ (T + d) * ((c + 1) ^ 3 + 1)
  rw [hST] at hU ⊢
  nlinarith [mul_nonneg hT hc, mul_nonneg (mul_nonneg hT hc) hc, mul_nonneg hc hc,
    mul_nonneg (mul_nonneg hc hc) hc, mul_nonneg hd hc, mul_nonneg (mul_nonneg hd hc) hc,
    mul_nonneg (mul_nonneg (mul_nonneg hd hc) hc) hc]

private theorem w478101 (hL : w155274) (B : ℕ) (F : Type) [Field F] [NumberField F]
:
    v088870 B F + 1 ≤ v088870 (B + 1) F := by
  obtain ⟨-, h⟩ := hL F
  obtain ⟨h1, hB, hmono⟩ := h B
  obtain ⟨-, hB', -⟩ := h (B + 1)
  have hm := hmono (B + 1) (Nat.le_succ B)
  rw [hB, hB']
  push_cast
  nlinarith [(Nat.cast_nonneg B : (0 : ℝ) ≤ B)]

theorem w947448 : w937335 := by
  intro hL E hF g σ ν κ _ _ _ _ _ ρ p q hcard hρ hpq F _ _ x v u v' hT hu hv'
  classical
  set n := (g + 1) ^ 3 with w910356
  clear_value n
  have hgn : g + 1 ≤ n := by
    rw [w910356]
    exact Nat.le_self_pow (by norm_num) _
  have hn : n ≤ 2 ^ 2 ^ n :=
    (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le)
  have w439582 : card (σ ⊕ (ν ⊕ κ)) ≤ n := by
    simp only [Fintype.card_sum] at hcard ⊢
    omega
  have w694965 : ∀ i, v992012 (2 ^ 2 ^ n) (w063309 ρ p q i) := by
    rintro (i | k)
    · exact w586498 (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega)))
        (w903527 w868765 (hρ i))
    · exact w586498 (hgn.trans hn) (w817619
        (w903527 w868765 (hpq k).1) (w903527 w868765 (hpq k).2) _)
  rcases hF n σ (ν ⊕ κ) (w063309 ρ p q) w439582 w694965 F (v973109 x u) _
    (w633123 hT hu hv') with ⟨H, hH, hb, hz⟩ | hI
  · subst w910356
    exact .inl ⟨H, hH, w586498 (Nat.le_succ _) hb, hz⟩
  refine .inr fun a b ha hb => (hI (fun w s => .inr (.inr (a w s)))
    (fun w s => .inr (.inr (b w s))) ha hb).trans ?_
  have hsum : ∑ l, logHeight₁ (v973109 x u l) =
      ∑ l, logHeight₁ (x l) + ∑ k, logHeight₁ (u k) := by
    simp only [Fintype.sum_sum_type, v973109, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    ring
  set S := ∑ l, logHeight₁ (x l)
  set d : ℝ := (finrank ℚ F : ℝ) with w760176
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hS : 0 ≤ S := Finset.sum_nonneg fun l _ => zero_le_logHeight₁ (x l)
  have w203211 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hk : ∀ k, logHeight₁ (u k) ≤ g * S + g * d := by
    intro k
    have h := w976984 x (hpq k).1 (hpq k).2 (hu k).1 (hu k).2
    have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    have h2 : d * (g * Real.log 2) ≤ g * d := by nlinarith [mul_le_mul_of_nonneg_left w203211 hg]
    linarith
  have hU : ∑ k, logHeight₁ (u k) ≤ g * (g * S + g * d) := by
    refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    have : (card κ : ℝ) ≤ g := by
      simp only [Fintype.card_sum] at hcard
      exact_mod_cast (by omega : card κ ≤ g)
    exact mul_le_mul_of_nonneg_right this (by positivity)
  rw [hsum]
  have key := w149400 hS hd hU
  have w125360 := mul_le_mul_of_nonneg_left (w478101 hL (E n) F) hd
  subst w910356
  push_cast at key w125360 ⊢
  linarith

end w439130.v819083
