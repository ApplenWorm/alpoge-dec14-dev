module
public import P.M88073

@[expose] public section

noncomputable section
namespace w439130.w611278.w561494.w555590
open w905897
open scoped NNReal

variable {Ω : Type} [Field Ω]

private theorem w149892 (w : Valuation Ω ℝ≥0) {x : Ω} (hx : w x ≤ 1) :
    w915798 w x = IsLocalRing.residue w.valuationSubring ⟨x, (w.mem_valuationSubring_iff x).2 hx⟩ :=
  dif_pos hx

private theorem w688505 (w : Valuation Ω ℝ≥0) {x : Ω} (hx : w x ≤ 1) :
    w915798 w x = 0 ↔ w x < 1 := by
  rw [w149892 w hx, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff,
    ← (Valuation.isEquiv_valuation_valuationSubring w).lt_one_iff_lt_one]

private theorem w254696 (w : Valuation Ω ℝ≥0) : w915798 w 0 = 0 :=
  (w688505 w (by simp)).2 (by simp)

private theorem w552920 (w : Valuation Ω ℝ≥0) : w915798 w 1 = 1 := by
  rw [w149892 w (by simp)]
  exact map_one _

private theorem w647733 (w : Valuation Ω ℝ≥0) {x y : Ω} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    w915798 w (x + y) = w915798 w x + w915798 w y := by
  rw [w149892 w ((w.map_add x y).trans (max_le hx hy)), w149892 w hx, w149892 w hy,
    ← map_add (IsLocalRing.residue w.valuationSubring)]
  rfl

private theorem w539692 (w : Valuation Ω ℝ≥0) {x y : Ω} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    w915798 w (x * y) = w915798 w x * w915798 w y := by
  rw [w149892 w ((map_mul w x y).trans_le (mul_le_one' hx hy)), w149892 w hx, w149892 w hy,
    ← map_mul (IsLocalRing.residue w.valuationSubring)]
  rfl

private theorem w152844 (w : Valuation Ω ℝ≥0) {x : Ω} (hx : w x ≤ 1) :
    w915798 w (-x) = -w915798 w x := by
  rw [w149892 w ((Valuation.map_neg w x).trans_le hx), w149892 w hx,
    ← map_neg (IsLocalRing.residue w.valuationSubring)]
  rfl

private def w521200 {Φ : Type} [Field Φ] (l : Φ →+* Ω) (w : Valuation Ω ℝ≥0)
    (K : Subfield (IsLocalRing.ResidueField w.valuationSubring)) : Subring Φ where
  carrier := {y | w (l y) ≤ 1 ∧ w915798 w (l y) ∈ K}
  mul_mem' := by
    rintro y z ⟨hy, hy'⟩ ⟨hz, hz'⟩
    refine ⟨by rw [map_mul, map_mul]; exact mul_le_one' hy hz, ?_⟩
    rw [map_mul, w539692 w hy hz]
    exact K.mul_mem hy' hz'
  one_mem' := ⟨by simp, by rw [map_one, w552920]; exact K.one_mem⟩
  add_mem' := by
    rintro y z ⟨hy, hy'⟩ ⟨hz, hz'⟩
    refine ⟨by rw [map_add]; exact (w.map_add _ _).trans (max_le hy hz), ?_⟩
    rw [map_add, w647733 w hy hz]
    exact K.add_mem hy' hz'
  zero_mem' := ⟨by simp, by rw [map_zero, w254696]; exact K.zero_mem⟩
  neg_mem' := by
    rintro y ⟨hy, hy'⟩
    refine ⟨by rw [map_neg, Valuation.map_neg]; exact hy, ?_⟩
    rw [map_neg, w152844 w hy]
    exact K.neg_mem hy'

private theorem w721874 {Φ : Type} [Field Φ] (l : Φ →+* Ω) (w : Valuation Ω ℝ≥0)
    (K : Subfield (IsLocalRing.ResidueField w.valuationSubring)) {y : Φ} :
    y ∈ w521200 l w K ↔ w (l y) ≤ 1 ∧ w915798 w (l y) ∈ K :=
  Iff.rfl

theorem w920440 : w881732 := by
  intro Φ Ω _ _ _ l w S hS hF x hx
  set K := Subfield.closure (w915798 w '' (l '' S)) with hK
  have hsub : Subring.closure S ≤ w521200 l w K :=
    Subring.closure_le.2 fun y hy => (w721874 l w K).2
      ⟨hS y hy, Subfield.subset_closure ⟨l y, ⟨y, hy, rfl⟩, rfl⟩⟩
  obtain ⟨a, ha, b, hb, hb1, hxb⟩ := hF x (Set.mem_univ x) (by rwa [Valuation.comap_apply])
  rw [Valuation.comap_apply] at hb1
  have haK := ((w721874 l w K).1 (hsub ha)).2
  have w791419 := ((w721874 l w K).1 (hsub hb)).2
  have hmul : w915798 w (l x) * w915798 w (l b) = w915798 w (l a) := by
    rw [← w539692 w hx hb1.le, ← map_mul, hxb]
  have w713276 : w915798 w (l b) ≠ 0 := fun h => by
    have h' := (w688505 w hb1.le).1 h
    rw [hb1] at h'
    exact lt_irrefl _ h'
  have hx' : w915798 w (l x) = w915798 w (l a) * (w915798 w (l b))⁻¹ := by
    rw [← hmul, mul_inv_cancel_right₀ w713276]
  rw [hx']
  exact K.mul_mem haK (K.inv_mem w791419)

end w439130.w611278.w561494.w555590
