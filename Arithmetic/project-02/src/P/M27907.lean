import P.M28458

noncomputable section

namespace w439130.w893729.Val

namespace w706472

open Polynomial Finset
open scoped NNReal Classical

variable {k : Type} [Field k] {β : Valuation k ℝ≥0} {ρ : ℝ}

theorem w091696 (H : w849874 β 0 ρ) (hρ : 0 < ρ) {s : ℕ} (b r : Fin s → k) :
    (β (∑ i with (β (b i) : ℝ) < ρ, r i) : ℝ) * ∏ j, max ρ (β (b j) : ℝ) ≤
      ρ * w290733 (v115716 β) (w348245 b r) 0 ρ := by
  have hsplit := w620041 b r (fun i => (β (b i) : ℝ) < ρ)
  have e1 : ∏ j, max ρ (β (b j) : ℝ) =
      (∏ j with (β (b j) : ℝ) < ρ, max ρ (β (b j) : ℝ)) *
        ∏ j with ¬(β (b j) : ℝ) < ρ, max ρ (β (b j) : ℝ) :=
    (prod_filter_mul_prod_filter_not _ _ _).symm
  rw [e1]
  set I := univ.filter (fun i => (β (b i) : ℝ) < ρ) with hI
  set O := univ.filter (fun i => ¬(β (b i) : ℝ) < ρ) with hO
  set w134700 := ∏ j ∈ I, (X - C (b j)) with w409527
  set w929000 := ∏ j ∈ O, (X - C (b j)) with w445549
  set P := ∑ i ∈ I, C (r i) * ∏ j ∈ I.erase i, (X - C (b j)) with hP
  set R := ∑ i ∈ O, C (r i) * ∏ j ∈ O.erase i, (X - C (b j)) with hR
  rcases I.eq_empty_or_nonempty with hIe | w214098
  · rw [hIe, sum_empty, map_zero, NNReal.coe_zero, zero_mul]
    exact mul_nonneg hρ.le (w789033 H _)
  have w703215 : ∀ j ∈ I, (β (b j) : ℝ) < ρ := fun j hj => (mem_filter.1 hj).2
  have w869306 : ∀ j ∈ O, ρ ≤ (β (b j) : ℝ) := fun j hj => not_lt.1 (mem_filter.1 hj).2
  have hm : 1 ≤ I.card := card_pos.2 w214098
  have w660186 : ∏ j ∈ I, max ρ (β (b j) : ℝ) = ρ ^ I.card := by
    rw [prod_congr rfl fun j hj => max_eq_left (w703215 j hj).le, prod_const]
  have w469378 : w290733 (v115716 β) w134700 0 ρ = ρ ^ I.card := by rw [w430065 H b I, w660186]
  have w566102 : w290733 (v115716 β) w929000 0 ρ = ∏ j ∈ O, (β (b j) : ℝ) := by
    rw [w430065 H b O]
    exact prod_congr rfl fun j hj => max_eq_right (w869306 j hj)
  have hout : ∏ j ∈ O, max ρ (β (b j) : ℝ) = w290733 (v115716 β) w929000 0 ρ := by
    rw [w430065 H b O]
  rw [w660186, hout]
  have hS : (β (∑ i ∈ I, r i) : ℝ) * ρ ^ (I.card - 1) ≤ w290733 (v115716 β) P 0 ρ := by
    have h := w940624 H P (I.card - 1)
    rwa [hP, w178107 b r I w214098] at h
  have hF0 := w789033 H (w348245 b r)
  have w121756 := w789033 H w929000
  have hP0 := w789033 H P
  have w036682 : w290733 (v115716 β) P 0 ρ * w290733 (v115716 β) w929000 0 ρ ≤ w290733 (v115716 β) (w348245 b r) 0 ρ := by
    by_contra hlt
    rw [not_le] at hlt
    have w221876 := w789033 H R
    have hPQ : w290733 (v115716 β) (P * w929000) 0 ρ = w290733 (v115716 β) P 0 ρ * w290733 (v115716 β) w929000 0 ρ :=
      H.mul _ _
    have w582426 : w290733 (v115716 β) (R * w134700) 0 ρ = w290733 (v115716 β) R 0 ρ * ρ ^ I.card := by
      rw [H.mul, w469378]
    have w791086 : P * w929000 = w348245 b r - R * w134700 := by rw [hsplit]; ring
    have w376330 : R * w134700 = w348245 b r - P * w929000 := by rw [hsplit]; ring
    have h1 := w696815 H (w348245 b r) (R * w134700)
    rw [← w791086, hPQ, w582426] at h1
    have h2 := w696815 H (w348245 b r) (P * w929000)
    rw [← w376330, hPQ, w582426, max_eq_right hlt.le] at h2
    have w269618 :
        w290733 (v115716 β) R 0 ρ * ρ ^ I.card ≤ w290733 (v115716 β) P 0 ρ * w290733 (v115716 β) w929000 0 ρ := h2
    have w084758 :
        w290733 (v115716 β) P 0 ρ * w290733 (v115716 β) w929000 0 ρ ≤ w290733 (v115716 β) R 0 ρ * ρ ^ I.card := by
      rcases le_max_iff.1 h1 with h | h
      · linarith
      · exact h
    have w728137 : 0 < w290733 (v115716 β) P 0 ρ * w290733 (v115716 β) w929000 0 ρ := lt_of_le_of_lt hF0 hlt
    have w967377 : 0 < w290733 (v115716 β) R 0 ρ := by
      by_contra h
      rw [not_lt] at h
      have h0 : w290733 (v115716 β) R 0 ρ = 0 := le_antisymm h w221876
      rw [h0, zero_mul] at w084758
      linarith
    have w282145 : 0 < w290733 (v115716 β) P 0 ρ := by
      by_contra h
      rw [not_lt] at h
      have h0 : w290733 (v115716 β) P 0 ρ = 0 := le_antisymm h hP0
      rw [h0, zero_mul] at w728137
      exact lt_irrefl _ w728137
    have w741284 : 0 < w290733 (v115716 β) w929000 0 ρ := by
      by_contra h
      rw [not_lt] at h
      have h0 : w290733 (v115716 β) w929000 0 ρ = 0 := le_antisymm h w121756
      rw [h0, mul_zero] at w728137
      exact lt_irrefl _ w728137
    have hex := w199197 H P
    set w271445 := Nat.find hex with w301534
    have hj0 : (β (P.coeff w271445) : ℝ) * ρ ^ w271445 = w290733 (v115716 β) P 0 ρ := Nat.find_spec hex
    have w159613 : ∀ i < w271445, (β (P.coeff i) : ℝ) * ρ ^ i < w290733 (v115716 β) P 0 ρ :=
      fun i hi => lt_of_le_of_ne (w940624 H P i) (Nat.find_min hex hi)
    have w304019 : w271445 < I.card := by
      by_contra h
      rw [not_lt] at h
      have hc0 : P.coeff w271445 = 0 := w356130 b r I w271445 h
      rw [hc0, map_zero, NNReal.coe_zero, zero_mul] at hj0
      linarith
    have hc : (w348245 b r).coeff w271445 = P.coeff w271445 * w929000.coeff 0 +
        ((∑ x ∈ (antidiagonal w271445).erase (w271445, 0), P.coeff x.1 * w929000.coeff x.2) +
          (R * w134700).coeff w271445) := by
      rw [hsplit, coeff_add, coeff_mul P w929000,
        ← add_sum_erase _ _ (show (w271445, 0) ∈ antidiagonal w271445 from mem_antidiagonal.2 (add_zero w271445))]
      ring
    have w017250 : 0 < ρ ^ w271445 := pow_pos hρ _
    have hc1 : (β (P.coeff w271445 * w929000.coeff 0) : ℝ) * ρ ^ w271445 =
        w290733 (v115716 β) P 0 ρ * w290733 (v115716 β) w929000 0 ρ := by
      rw [map_mul, NNReal.coe_mul, w445549, v271242, ← w566102, ← hj0]
      ring
    have hbound : ∀ y : k, (β y : ℝ) * ρ ^ w271445 < w290733 (v115716 β) P 0 ρ * w290733 (v115716 β) w929000 0 ρ →
        β y < β (P.coeff w271445 * w929000.coeff 0) := by
      intro y hy
      rw [← hc1] at hy
      exact_mod_cast lt_of_mul_lt_mul_right hy w017250.le
    have w290353 : 0 < β (P.coeff w271445 * w929000.coeff 0) := by
      have h : (0 : ℝ) < β (P.coeff w271445 * w929000.coeff 0) := by
        by_contra h
        rw [not_lt] at h
        have h0 : (β (P.coeff w271445 * w929000.coeff 0) : ℝ) = 0 := le_antisymm h (NNReal.coe_nonneg _)
        rw [h0, zero_mul] at hc1
        linarith
      exact_mod_cast h
    have hA : β (∑ x ∈ (antidiagonal w271445).erase (w271445, 0), P.coeff x.1 * w929000.coeff x.2) <
        β (P.coeff w271445 * w929000.coeff 0) := by
      apply Valuation.map_sum_lt' _ w290353
      intro x hx
      apply hbound
      obtain ⟨w713276, hx'⟩ := mem_erase.1 hx
      have hsum := mem_antidiagonal.1 hx'
      have hx1 : x.1 < w271445 := by
        obtain ⟨a, a'⟩ := x
        simp only [ne_eq, Prod.mk.injEq] at w713276 hsum ⊢
        omega
      have e : ρ ^ w271445 = ρ ^ x.1 * ρ ^ x.2 := by rw [← pow_add, hsum]
      have h1 := w159613 x.1 hx1
      have h2 := w940624 H w929000 x.2
      have hn : 0 ≤ (β (P.coeff x.1) : ℝ) * ρ ^ x.1 :=
        mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg hρ.le _)
      rw [map_mul, NNReal.coe_mul, e]
      calc (β (P.coeff x.1) : ℝ) * β (w929000.coeff x.2) * (ρ ^ x.1 * ρ ^ x.2)
          = ((β (P.coeff x.1) : ℝ) * ρ ^ x.1) * ((β (w929000.coeff x.2) : ℝ) * ρ ^ x.2) := by ring
        _ ≤ ((β (P.coeff x.1) : ℝ) * ρ ^ x.1) * w290733 (v115716 β) w929000 0 ρ :=
          mul_le_mul_of_nonneg_left h2 hn
        _ < w290733 (v115716 β) P 0 ρ * w290733 (v115716 β) w929000 0 ρ := mul_lt_mul_of_pos_right h1 w741284
    have hB : β ((R * w134700).coeff w271445) < β (P.coeff w271445 * w929000.coeff 0) := by
      rw [coeff_mul]
      apply Valuation.map_sum_lt' _ w290353
      intro x hx
      apply hbound
      have hsum := mem_antidiagonal.1 hx
      have hx2 : x.2 < I.card := by omega
      have e : ρ ^ w271445 = ρ ^ x.1 * ρ ^ x.2 := by rw [← pow_add, hsum]
      have h1 := w940624 H R x.1
      have h2 : (β (w134700.coeff x.2) : ℝ) * ρ ^ x.2 < ρ ^ I.card :=
        w426629 H hρ b I w703215 x.2 hx2
      have hn : 0 ≤ (β (w134700.coeff x.2) : ℝ) * ρ ^ x.2 :=
        mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg hρ.le _)
      rw [map_mul, NNReal.coe_mul, e]
      calc (β (R.coeff x.1) : ℝ) * β (w134700.coeff x.2) * (ρ ^ x.1 * ρ ^ x.2)
          = ((β (R.coeff x.1) : ℝ) * ρ ^ x.1) * ((β (w134700.coeff x.2) : ℝ) * ρ ^ x.2) := by ring
        _ ≤ w290733 (v115716 β) R 0 ρ * ((β (w134700.coeff x.2) : ℝ) * ρ ^ x.2) :=
          mul_le_mul_of_nonneg_right h1 hn
        _ < w290733 (v115716 β) R 0 ρ * ρ ^ I.card := mul_lt_mul_of_pos_left h2 w967377
        _ ≤ w290733 (v115716 β) P 0 ρ * w290733 (v115716 β) w929000 0 ρ := w269618
    have hfr : β ((w348245 b r).coeff w271445) = β (P.coeff w271445 * w929000.coeff 0) := by
      rw [hc, add_comm]
      exact Valuation.map_add_eq_of_lt_right _ (Valuation.map_add_lt _ hA hB)
    have hlast := w940624 H (w348245 b r) w271445
    rw [hfr, hc1] at hlast
    linarith
  have w462571 : ρ ^ I.card = ρ * ρ ^ (I.card - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [w462571]
  have hS' := mul_le_mul_of_nonneg_right hS w121756
  have hk' := mul_le_mul_of_nonneg_left (le_trans hS' (by nlinarith [w036682])) hρ.le
  calc (β (∑ i ∈ I, r i) : ℝ) * (ρ * ρ ^ (I.card - 1) * w290733 (v115716 β) w929000 0 ρ)
      = ρ * ((β (∑ i ∈ I, r i) : ℝ) * ρ ^ (I.card - 1) * w290733 (v115716 β) w929000 0 ρ) := by ring
    _ ≤ ρ * w290733 (v115716 β) (w348245 b r) 0 ρ := hk'

end w706472

open w706472 in
theorem w269977 : w052348 := by
  intro hPL k _ β s b r c ρ hρ
  have H0 := hPL k β 0 ρ hρ
  have Hc := hPL k β c ρ hρ
  have key := w091696 H0 hρ (fun i => b i - c) r
  rw [w220832 Hc H0, w086872]
  convert key using 2
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Valuation.map_sub_swap]

end w439130.w893729.Val
