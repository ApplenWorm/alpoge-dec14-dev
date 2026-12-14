import P.M30414

noncomputable section

namespace w439130.w893729.Val.w127976

open w439130.w893729 w439130.w893729.Val Module w902588 IntermediateField Polynomial
open scoped NNReal

variable {k : Type} [Field k]

theorem w120740 {β : Valuation k ℝ≥0} {c : k} {ρ : ℝ} (h : w849874 β c ρ) {s : ℕ}
    (b : Fin s → k) :
    w290733 (v115716 β) (∏ j, (Polynomial.X - C (b j))) c ρ = ∏ j, max ρ (v115716 β (c - b j)) := by
  induction (Finset.univ : Finset (Fin s)) using Finset.induction_on with
  | empty => simpa using h.const 1
  | insert a S ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, h.mul, h.lin, ih]

theorem w056786 {s : ℕ} (b r : Fin s → k) (c : k) (h : ∑ i, r i = 0) :
    w348245 b (fun i => r i * (b i - c)) = (Polynomial.X - C c) * w348245 b r := by
  have key : ∀ i, (Polynomial.X - C c) *
      (C (r i) * ∏ j ∈ Finset.univ.erase i, (Polynomial.X - C (b j))) =
      C (r i) * ∏ j, (Polynomial.X - C (b j)) +
        C (r i * (b i - c)) * ∏ j ∈ Finset.univ.erase i, (Polynomial.X - C (b j)) := by
    intro i
    rw [← Finset.mul_prod_erase Finset.univ (fun j => Polynomial.X - C (b j)) (Finset.mem_univ i)]
    simp only [map_mul, map_sub]
    ring
  rw [w348245, w348245, Finset.mul_sum]
  simp_rw [key]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul,
    show ∑ i, C (r i) = C (∑ i, r i) from (map_sum C _ _).symm,
    h, map_zero, zero_mul, zero_add]

end w439130.w893729.Val.w127976

namespace w439130.w893729.Val

open w127976 Module w902588 IntermediateField Polynomial
open scoped NNReal

open scoped Classical in
theorem w461113 : w975414 := by
  intro hPL w230038 hRS w736504 w687013 k K _ _ _ _ X s b hb β η hη c ρ hρ
  have w572634 := hPL k β c ρ hρ
  obtain ⟨-, -, w795580, -⟩ := w230038 k K X s b hb
  obtain ⟨hsum, -⟩ := hRS k K X s b hb η hη
  obtain ⟨-, -, w592256, -⟩ := w736504 k K X s b hb η hη
  set r : Fin s → k := fun i => w398963 X (b i) η with hr
  set P : ℝ := ∏ j, max ρ (v115716 β (c - b j)) with w799076
  set G : ℝ := w290733 (v115716 β) (w348245 b r) c ρ with hG
  have hP : 0 < P := Finset.prod_pos fun j _ => lt_max_of_lt_left hρ
  have h0 : G * P ≤ ⨆ i : Fin (v957260 X), w290733 (v115716 β) (v159054 X ((η * v809484 X b ^ 2) ^ (i.1 + 1))) c ρ ^
      (1 / (i.1 + 1 : ℝ)) := by
    have := le_ciSup (f := fun i : Fin (v957260 X) =>
      w290733 (v115716 β) (v159054 X ((η * v809484 X b ^ 2) ^ (i.1 + 1))) c ρ ^
      (1 / (i.1 + 1 : ℝ))) (Set.finite_range _).bddAbove ⟨0, w795580⟩
    simp only [Nat.cast_zero, zero_add, div_one, Real.rpow_one, pow_one] at this
    rwa [w592256, w572634.mul, w120740 w572634] at this
  have hgs : G * ρ ^ 2 / P ≤ w648733 (v115716 β) X b 2 η c ρ := by
    have e : G * ρ ^ 2 / P = G * P * (ρ / P) ^ 2 := by field_simp
    rw [e, w648733]
    exact mul_le_mul_of_nonneg_right h0 (sq_nonneg _)
  have hM := w687013 k β s b r c ρ hρ
  constructor
  · calc (β (∑ i with β (b i - c) < ρ, r i) : ℝ) * ρ
        = (β (∑ i with β (b i - c) < ρ, r i) * P) * ρ / P := by field_simp
      _ ≤ (ρ * G) * ρ / P := by
        rw [div_le_div_iff_of_pos_right hP]
        exact mul_le_mul_of_nonneg_right hM hρ.le
      _ = G * ρ ^ 2 / P := by ring
      _ ≤ _ := hgs
  · have hM' := w687013 k β s b (fun i => r i * (b i - c)) c ρ hρ
    rw [w056786 b r c hsum, w572634.mul, w572634.lin, sub_self, map_zero, NNReal.coe_zero,
      max_eq_left hρ.le] at hM'
    calc (β (∑ i with β (b i - c) < ρ, r i * (b i - c)) : ℝ)
        = (β (∑ i with β (b i - c) < ρ, r i * (b i - c)) * P) / P := by field_simp
      _ ≤ (ρ * (ρ * G)) / P := by
        rw [div_le_div_iff_of_pos_right hP]
        exact hM'
      _ = G * ρ ^ 2 / P := by ring
      _ ≤ _ := hgs

end w439130.w893729.Val
