import P.M19671

set_option autoImplicit false
noncomputable section
namespace w258468.w248343
open MvPolynomial IsLocalRing
variable {K τ : Type} [Field K] (O : ValuationSubring K)

theorem w043453.val (a : K) {F : MvPolynomial τ O} (h : map (residue O) F ≠ 0) : w902116 O (C a * map O.subtype F) = O.valuation a := by
  have e : ∀ α, O.valuation ((C a * map O.subtype F).coeff α) = O.valuation a * O.valuation (F.coeff α : O) := fun α => by
    rw [coeff_C_mul, coeff_map, map_mul]; rfl
  refine le_antisymm (Finset.sup_le fun α _ => (e α).trans_le (mul_le_of_le_one_right' (O.valuation_le_one _))) ?_
  obtain ⟨α, u⟩ := exists_coeff_ne_zero h
  rw [coeff_map, residue_ne_zero_iff_isUnit, O.valuation_eq_one_iff] at u
  have t := e α
  rw [u, mul_one] at t
  rw [← t]
  by_cases z : (C a * map O.subtype F).coeff α = 0
  · rw [z, map_zero]
    exact zero_le'
  · exact Finset.le_sup (f := fun α => O.valuation ((C a * map O.subtype F).coeff α)) (mem_support_iff.2 z)
theorem w043453.lift {F : MvPolynomial τ K} (h : F ≠ 0) : ∃ (a : K) (F₀ : MvPolynomial τ O), F = C a * map O.subtype F₀ ∧ map (residue O) F₀ ≠ 0 := by
  obtain ⟨α, m, e⟩ := F.support.exists_max_image (fun α => O.valuation (F.coeff α)) (support_nonempty.2 h)
  have a0 := mem_support_iff.1 m
  obtain ⟨F₀, q⟩ : C (F.coeff α)⁻¹ * F ∈ Set.range (map O.subtype) := mem_range_map_iff_coeffs_subset.2 fun c hc => by
    obtain ⟨β, b, rfl⟩ := mem_coeffs_iff.1 hc
    rw [mem_support_iff, coeff_C_mul] at b
    refine ⟨⟨(F.coeff α)⁻¹ * F.coeff β, (O.valuation_le_one_iff _).1 ?_⟩, (coeff_C_mul _ _ _).symm⟩
    rw [map_mul, map_inv₀, inv_mul_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 a0))]
    exact e β (mem_support_iff.2 (right_ne_zero_of_mul b))
  refine ⟨F.coeff α, F₀, by rw [q, ← mul_assoc, ← C_mul, mul_inv_cancel₀ a0, C_1, one_mul], fun z => ?_⟩
  have t : F₀.coeff α = 1 := Subtype.ext ((coeff_map O.subtype F₀ α).symm.trans (by rw [q, coeff_C_mul, inv_mul_cancel₀ a0]; rfl))
  have := coeff_map (residue O) F₀ α
  rw [z, t, map_one] at this
  simp at this

theorem w500014 : w258468.w485410 := fun K τ _ O F G => by
  have z : w902116 O (0 : MvPolynomial τ K) = 0 := rfl
  by_cases f : F = 0
  · rw [f, zero_mul, z, zero_mul]
  by_cases g : G = 0
  · rw [g, mul_zero, z, mul_zero]
  obtain ⟨a, F, rfl, p⟩ := w043453.lift O f
  obtain ⟨b, G, rfl, q⟩ := w043453.lift O g
  rw [mul_mul_mul_comm, ← C_mul, ← map_mul, w043453.val O a p, w043453.val O b q, w043453.val O _ ((map_mul _ F G).trans_ne (mul_ne_zero p q)), map_mul]
end w258468.w248343
