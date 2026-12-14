module
public import P.M12419

@[expose] public section

noncomputable section
namespace w387988.w897473
open w439130.V

private lemma w390056 {L F : Type} [Field L] [Field F] (z : v294081 L F) : z.val 0 = 0 := by
  rw [v294081.val, dite_eq_left z.A.zero_mem]
  exact map_zero z.φ

private lemma w590253 {L F : Type} [Field L] [Field F] (z : v294081 L F) : z.val 1 = 1 := by
  rw [v294081.val, dite_eq_left z.A.one_mem]
  exact map_one z.φ

private lemma w276910 {L F : Type} [Field L] [Field F] (z : v294081 L F) {a b : L} (ha : a ∈ z.A)
    (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [v294081.val, v294081.val, v294081.val, dite_eq_left ha, dite_eq_left hb,
    dite_eq_left (z.A.mul_mem ha hb), ← map_mul]
  rfl

private lemma w188545 {L F : Type} [Field L] [Field F] (z : v294081 L F) {a : L} (ha : a ∈ z.A)
    (hi : a⁻¹ ∈ z.A) : z.val a⁻¹ = (z.val a)⁻¹ := by
  by_cases h0 : a = 0
  · rw [h0, inv_zero, w390056, inv_zero]
  · have hmul : z.val a * z.val a⁻¹ = 1 := by
      rw [← w276910 z ha hi, mul_inv_cancel₀ h0, w590253]
    exact eq_inv_of_mul_eq_one_right hmul

theorem w980284 : w378866 := by
  intro k L F M _ _ _ _ _ _ D Ξ z a hT hmem hA
  obtain ⟨r, hr, hD⟩ := hT
  let _ : LinearOrder M := LinearOrder.lift' r hr
  rw [Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Matrix.of_apply, div_eq_mul_inv, div_eq_mul_inv,
      w276910 z ((hA i).2.2 i) (hA i).2.1,
      w188545 z (hA i).1 (hA i).2.1]
  · intro s i hlt
    have w579418 : D s (a i) = 0 := (hD i (a i) (hmem i)).2 s hlt
    rw [Matrix.of_apply, w579418, w390056, zero_div]

end w387988.w897473
