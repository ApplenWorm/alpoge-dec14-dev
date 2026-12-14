import P.M86899
import P.M60451

set_option autoImplicit false
noncomputable section
namespace w258468.w743976
open MvPolynomial IntermediateField Set
open w740347.w196953.J (w707046 w597286)

theorem w045350 (w499272 : w258468.w764964) (w676138 : w803620.w846000) : w258468.w550765 := by
  intro k K _ _ _ _ fg σ _ _ u D w357546 m f pole w113447
  obtain ⟨η, q, χ, A, B, i, D', top, w605472, w403806, z, q0, w087246, w875734, w168633, e⟩ := pole
  have id := ((w499272 k K σ).2 η w605472.tb.1).1 χ z w403806
  obtain ⟨O, w269440, m1, w706241, w066881, st⟩ := v485645 top (o := none) (i := some i) (Option.some_ne_none i).symm (w605472.tb.1.ne_zero i) z
    (fun a p => Ideal.mem_span_singleton.1 (id.le p)) q0 w087246 w168633
  obtain ⟨w, hw, l⟩ := w113447 O ⟨w269440, fun c => by simpa using m1 (C c)⟩
  have ch := ((w676138 k K fg σ u w357546.tb).2 _ D' w605472).2 D w357546 w
  have w630743 : O.valuation (w707046 D' w) ≤ 1 := w597286 w fun τ => Finset.prod_le_one' fun b _ => (O.valuation_le_one_iff _).2 (st _ (fun j p => by
    obtain ⟨j, rfl⟩ := Option.ne_none_iff_exists'.1 p
    rw [show D' (τ b) (η (some j)) = _ from w605472.dual (τ b) j]
    split_ifs
    · exact one_mem _
    · exact zero_mem _) _ (hw b))
  have w894543 : f * w707046 D' u ^ m ∈ O := by
    rw [← O.valuation_le_one_iff, map_mul, map_pow]
    rw [one_mul] at l
    refine (mul_le_mul' l le_rfl).trans ?_
    rw [← mul_pow, ← map_mul, mul_comm, ← ch]
    exact pow_le_one' w630743 m
  obtain ⟨w277002, w734432⟩ := w066881 B w875734
  refine w706241 ?_
  rw [show (η (some i))⁻¹ = aeval η A * (f * w707046 D' u ^ m) * (aeval η B)⁻¹ from inv_eq_of_mul_eq_one_right (by
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← e, mul_inv_cancel₀ w277002])]
  exact mul_mem (mul_mem (m1 A) w894543) w734432
end w258468.w743976
