import Mathlib
set_option autoImplicit false

open MvPolynomial Matrix

namespace w341306.w276988
variable {n : ℕ} {L : Type} [Field L] (O : ValuationSubring L)

theorem v363833 {d : ℕ} {F₀ : MvPolynomial (Fin n) O} (h : (map O.subtype F₀).IsHomogeneous d) (x : Fin n → O)
    (l : ∀ j, O.valuation (eval (O.subtype ∘ x) (pderiv j (map O.subtype F₀))) < O.valuation d) (i : Fin n) :
    eval₂ (IsLocalRing.residue O) (IsLocalRing.residue O ∘ x) F₀ = 0 ∧ ∀ j, eval₂ (IsLocalRing.residue O) (IsLocalRing.residue O ∘ x) (pderiv j F₀) = 0 := by
  have r : ∀ P : MvPolynomial (Fin n) O, O.valuation (eval (O.subtype ∘ x) (map O.subtype P)) < 1 → eval₂ (IsLocalRing.residue O) (IsLocalRing.residue O ∘ x) P = 0 := fun P p => by
    rw [eval_map, ← eval₂_comp] at p
    rw [← eval₂_comp, IsLocalRing.residue_eq_zero_iff]
    exact (O.valuation_lt_one_iff _).2 p
  have d0 := (zero_le.trans_lt (l i))
  refine ⟨r _ ?_, fun j => r _ (by rw [← pderiv_map]; exact (l j).trans_le ((O.valuation_le_one_iff _).2 (natCast_mem O d)))⟩
  have e := congrArg (eval (O.subtype ∘ x)) h.sum_X_mul_pderiv
  rw [map_sum, map_nsmul, nsmul_eq_mul] at e
  have := O.valuation.map_sum_lt d0.ne' (s := Finset.univ) (f := fun j => eval (O.subtype ∘ x) (X j * pderiv j (map O.subtype F₀))) fun j _ => by
    rw [map_mul, map_mul, eval_X]
    exact (mul_le_of_le_one_left' (O.valuation_le_one (x j))).trans_lt (l j)
  rw [e, map_mul] at this
  exact (mul_lt_iff_lt_one_right d0).1 this

theorem bound {e : ℕ} {P : MvPolynomial (Fin n) L} (h : P.IsHomogeneous e) (c : ∀ α, P.coeff α ∈ O) {z : Fin n → L} {M : O.ValueGroup} (l : ∀ i, O.valuation (z i) ≤ M) :
    O.valuation (eval z P) ≤ M ^ e := by
  rw [eval_eq']
  refine O.valuation.map_sum_le fun α m => ?_
  rw [map_mul, map_prod, ← not_not.1 (mt h.coeff_eq_zero (mem_support_iff.1 m)), Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (c α))).trans (Finset.prod_le_prod fun i _ => ?_)
  rw [map_pow]
  exact pow_le_pow_left' (l i) _

theorem v992182 {d : ℕ} {G : MvPolynomial (Fin n) L} (hG : G.IsHomogeneous d) (c : ∀ α, G.coeff α ∈ O) {g h : Matrix (Fin n) (Fin n) L} (e : h * g = 1) {a : L}
    (lo : ∀ x : Fin n → L, (∀ i, x i ∈ O) → (∃ i, O.valuation (x i) = 1) → ∃ j, O.valuation a ≤ O.valuation (∑ i, h i j * eval (h *ᵥ x) (pderiv i G)))
    {p : Fin n × Fin n} (w382937 : ∀ i j, O.valuation (g i j) ≤ O.valuation (g p.1 p.2)) {μ : O.ValueGroup} (b : ∀ i j, O.valuation (h i j) ≤ μ) (p0 : 0 < O.valuation (g p.1 p.2)) :
    O.valuation a * O.valuation (g p.1 p.2) ^ (d - 1) ≤ μ := by
  obtain ⟨j, l⟩ := lo (fun i => g i p.2 * (g p.1 p.2)⁻¹) (fun i => (O.valuation_le_one_iff _).1 (by
    rw [map_mul, map_inv₀]; exact mul_inv_le_one_of_le₀ (w382937 _ _) zero_le)) ⟨p.1, by rw [map_mul, map_inv₀, mul_inv_cancel₀ p0.ne']⟩
  rw [← le_mul_inv_iff₀ (pow_pos p0 _), ← inv_pow]
  refine l.trans (O.valuation.map_sum_le fun i _ => (map_mul _ _ _).trans_le (mul_le_mul' (b i j) (bound O hG.pderiv
    (fun α => coeff_pderiv G α ▸ mul_mem (c _) (add_mem (natCast_mem O _) (one_mem O))) fun k => ?_)))
  rw [show (h *ᵥ fun i => g i p.2 * (g p.1 p.2)⁻¹) k = (h * g) k p.2 * (g p.1 p.2)⁻¹ by simp [mulVec, dotProduct, mul_apply, Finset.sum_mul, mul_assoc], e, map_mul, map_inv₀, one_apply]
  refine mul_le_of_le_one_left' ?_
  split_ifs <;> simp

theorem v952775 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {α l m : Γ} {e : ℕ} (e2 : 2 ≤ e) (w317976 : α ≤ 1) (p : 0 < l → α * l ^ e ≤ m) (q : 0 < m → α * m ^ e ≤ l) : α * l ≤ 1 := by
  refine not_lt.1 fun c => ?_
  have l1 : 1 < l := c.trans_le (mul_le_of_le_one_left' w317976)
  have w702372 := zero_lt_one.trans l1
  have k : l < α * l ^ e := (lt_mul_of_one_lt_left w702372 c).trans_le (by rw [mul_assoc, ← sq]; exact mul_le_mul_right (pow_le_pow_right₀ l1.le e2) α)
  have lm := k.trans_le (p w702372)
  exact absurd ((mul_le_mul_right (pow_le_pow_left' lm.le e) α).trans (q (w702372.trans lm))) k.not_ge

theorem both {d : ℕ} (d3 : 3 ≤ d) {F G : MvPolynomial (Fin n) L} (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous d) (c : ∀ α, F.coeff α ∈ O ∧ G.coeff α ∈ O)
    {g h : Matrix (Fin n) (Fin n) L} (e : h * g = 1) (e' : g * h = 1) {a : L} (m : a ∈ O)
    (lo : ∀ x : Fin n → L, (∀ i, x i ∈ O) → (∃ i, O.valuation (x i) = 1) → ∃ j, O.valuation a ≤ O.valuation (∑ i, h i j * eval (h *ᵥ x) (pderiv i G)))
    (lo' : ∀ x : Fin n → L, (∀ i, x i ∈ O) → (∃ i, O.valuation (x i) = 1) → ∃ j, O.valuation a ≤ O.valuation (∑ i, g i j * eval (g *ᵥ x) (pderiv i F)))
    (i j : Fin n) : a * g i j ∈ O ∧ a * h i j ∈ O := by
  have : Nonempty (Fin n × Fin n) := ⟨(i, j)⟩
  obtain ⟨p, u⟩ := Finite.exists_max fun p : Fin n × Fin n => O.valuation (g p.1 p.2)
  obtain ⟨q, w⟩ := Finite.exists_max fun p : Fin n × Fin n => O.valuation (h p.1 p.2)
  have s := v992182 O hG (fun α => (c α).2) e lo (fun i j => u (i, j)) fun i j => w (i, j)
  have t := v992182 O hF (fun α => (c α).1) e' lo' (fun i j => w (i, j)) fun i j => u (i, j)
  have a1 := (O.valuation_le_one_iff a).2 m
  exact ⟨(O.valuation_le_one_iff _).1 ((map_mul _ _ _).trans_le ((mul_le_mul_right (u (i, j)) _).trans (v952775 (by omega) a1 s t))),
    (O.valuation_le_one_iff _).1 ((map_mul _ _ _).trans_le ((mul_le_mul_right (w (i, j)) _).trans (v952775 (by omega) a1 t s)))⟩

end w341306.w276988
