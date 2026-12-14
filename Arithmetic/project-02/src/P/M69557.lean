import P.M58254

namespace w439130.v240138
open IsLocalRing
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem w551681 {R : Subring K} {s : Set L} {x : L} (h : x ∈ s) : x ∈ gen R s := Subring.subset_closure (.inr h)

theorem w394308 {R : Subring K} {s : Set L} {a : K} (h : a ∈ R) : algebraMap K L a ∈ gen R s :=
  Subring.subset_closure (.inl ⟨a, h, rfl⟩)

theorem w199476 {R : Subring K} {s : Set L} {C : Subring L} : gen R s ≤ C ↔ (∀ a ∈ R, algebraMap K L a ∈ C) ∧ s ⊆ C := by
  simp [gen, Subring.closure_le, Set.subset_def, or_imp, forall_and]

theorem w095858 {R R' : Subring K} {s s' : Set L} (h : R ≤ R') (h' : s ⊆ s') : gen R s ≤ gen R' s' :=
  w199476.2 ⟨fun _ a => w394308 (h a), fun _ a => w551681 (h' a)⟩

theorem w832222 {R : Subring K} {φ x : L} : x ∈ w163803 R φ ↔ IsIntegral (gen R {φ}) x := Iff.rfl

theorem w725641 {R : Subring K} {s : Set L} (a : R) :
    ((algebraMap R (gen R s) a : gen R s) : L) = algebraMap K L a := rfl

namespace v005280
variable {W : ValuationSubring K} (V : v005280 L W) {x y : L}

theorem w201312 (h : x ∈ V.V) : V.v040221 x = residue V.V ⟨x, h⟩ := dite_eq_left h

theorem w280653 (h : x ∉ V.V) : V.v040221 x = 0 := dite_eq_right h

theorem w932263 (a : V.V) : V.v040221 a = residue V.V a := V.w201312 a.2

theorem w156057 : V.v040221 0 = 0 := (V.w932263 0).trans (map_zero _)

theorem w668737 : V.v040221 1 = 1 := (V.w932263 1).trans (map_one _)

theorem w315292 (h : x ∈ V.V) (h' : y ∈ V.V) : V.v040221 (x + y) = V.v040221 x + V.v040221 y := by
  rw [V.w201312 h, V.w201312 h', ← map_add]; exact V.w932263 (⟨x, h⟩ + ⟨y, h'⟩)

theorem w286203 (h : x ∈ V.V) (h' : y ∈ V.V) : V.v040221 (x - y) = V.v040221 x - V.v040221 y := by
  rw [V.w201312 h, V.w201312 h', ← map_sub]; exact V.w932263 (⟨x, h⟩ - ⟨y, h'⟩)

theorem w574632 (h : x ∈ V.V) (h' : y ∈ V.V) : V.v040221 (x * y) = V.v040221 x * V.v040221 y := by
  rw [V.w201312 h, V.w201312 h', ← map_mul]; exact V.w932263 (⟨x, h⟩ * ⟨y, h'⟩)

theorem w297342 (h : x ∈ V.V) (n : ℕ) : V.v040221 (x ^ n) = V.v040221 x ^ n := by
  rw [V.w201312 h, ← map_pow]; exact V.w932263 (⟨x, h⟩ ^ n)

theorem w369072 (a : W) : V.v040221 (algebraMap K L a) = algebraMap (ResidueField W) V.v760515 (residue W a) :=
  V.w932263 (V.v926054 a)

theorem w149667 (h : x ∈ V.V) : V.v040221 x = 0 ↔ V.V.valuation x < 1 := by
  rw [V.w201312 h, residue_eq_zero_iff, V.V.valuation_lt_one_iff]

theorem w341591 : V.v040221 x ≠ 0 ↔ V.V.valuation x = 1 := by
  by_cases h : x ∈ V.V
  · rw [Ne, V.w149667 h, not_lt, ((V.V.valuation_le_one_iff x).2 h).ge_iff_eq]
  · exact iff_of_false (fun e => e (V.w280653 h)) fun e => h ((V.V.valuation_le_one_iff x).1 e.le)

theorem w032077 (z : V.v760515) : ∃ x ∈ V.V, V.v040221 x = z := by
  obtain ⟨a, rfl⟩ := residue_surjective z
  exact ⟨a, a.2, V.w932263 a⟩

theorem w675989 (h : V.V.valuation x = 1) : V.v040221 x⁻¹ = (V.v040221 x)⁻¹ := by
  have x0 : x ≠ 0 := fun e => by simp [e] at h
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← V.w574632 ((V.V.valuation_le_one_iff _).1 (by simp [h])) ((V.V.valuation_le_one_iff _).1 h.le),
    inv_mul_cancel₀ x0, w668737]

theorem w902229 (h : x ∈ V.V) (h' : V.V.valuation y = 1) : V.v040221 (x / y) = V.v040221 x / V.v040221 y := by
  rw [div_eq_mul_inv, V.w574632 h ((V.V.valuation_le_one_iff _).1 (by simp [h'])), V.w675989 h', div_eq_mul_inv]

end v005280
end w439130.v240138
