module
public import Mathlib.RingTheory.Valuation.ValuationSubring

@[expose] public section

noncomputable section
namespace w387988.w430892
namespace w591293

variable {E : Type} [Field E] (O : ValuationSubring E)

open Classical in
def reduce (a : E) : IsLocalRing.ResidueField O :=
  if h : a ∈ O then IsLocalRing.residue O ⟨a, h⟩ else 0

theorem w014331 {a : E} (h : a ∈ O) : reduce O a = IsLocalRing.residue O ⟨a, h⟩ := by
  unfold reduce
  rw [dif_pos h]

theorem w744838 (a : O) : reduce O a = IsLocalRing.residue O a := w014331 O a.2

theorem w962499 {a b : E} (ha : a ∈ O) (hb : b ∈ O) : reduce O (a + b) = reduce O a + reduce O b := by
  rw [w014331 O (add_mem ha hb), w014331 O ha, w014331 O hb, ← map_add]
  rfl

theorem w705053 {a b : E} (ha : a ∈ O) (hb : b ∈ O) : reduce O (a - b) = reduce O a - reduce O b := by
  rw [w014331 O (sub_mem ha hb), w014331 O ha, w014331 O hb, ← map_sub]
  rfl

theorem w524716 {a b : E} (ha : a ∈ O) (hb : b ∈ O) : reduce O (a * b) = reduce O a * reduce O b := by
  rw [w014331 O (mul_mem ha hb), w014331 O ha, w014331 O hb, ← map_mul]
  rfl

theorem w550280 {a : E} (ha : a ∈ O) (n : ℕ) : reduce O (a ^ n) = reduce O a ^ n := by
  rw [w014331 O (pow_mem ha n), w014331 O ha, ← map_pow]
  rfl

theorem w582239 {a : E} (ha : a ∈ O) : reduce O a = 0 ↔ O.valuation a < 1 := by
  rw [w014331 O ha, IsLocalRing.residue_eq_zero_iff]
  exact ValuationSubring.valuation_lt_one_iff O ⟨a, ha⟩

theorem w437367 {a b : E} (ha : a ∈ O) (hb : b ∈ O) :
    reduce O a = reduce O b ↔ O.valuation (a - b) < 1 := by
  rw [← sub_eq_zero, ← w705053 O ha hb, w582239 O (sub_mem ha hb)]

theorem w833089 {c : IsLocalRing.ResidueField O} (hc : c ≠ 0) :
    ∃ u : E, O.valuation u = 1 ∧ reduce O u = c := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
  exact ⟨a, (ValuationSubring.valuation_eq_one_iff O a).1 ((IsLocalRing.residue_ne_zero_iff_isUnit a).1 hc),
    w744838 O a⟩

end w591293
end w387988.w430892
