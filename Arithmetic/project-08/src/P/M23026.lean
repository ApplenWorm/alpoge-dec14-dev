module
public import P.M24373

@[expose] public section

namespace w387988.w875162.w287950

open w351061 Matrix
open scoped Classical

namespace w165543

theorem w516855 {p : ℕ} [Fact p.Prime] {ν : Fin 2 → ZMod p}
    {g : Matrix (Fin 2) (Fin 2) (ZMod p)} (hν : ν ≠ 0) (hg : g ∈ w859511 ν) (hu : IsUnit g) :
    ∃ c : ZMod p, c ≠ 0 ∧ ν ᵥ* g = c • ν := by
  obtain ⟨c, hc⟩ := hg
  refine ⟨c, ?_, hc⟩
  rintro rfl
  obtain ⟨w, rfl⟩ := hu
  apply hν
  have h0 : ν ᵥ* (w * w⁻¹ : (Matrix (Fin 2) (Fin 2) (ZMod p))ˣ).val = 0 := by
    rw [Units.val_mul, ← Matrix.vecMul_vecMul, hc, zero_smul, Matrix.zero_vecMul]
  simpa using h0

theorem w901728 {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommMonoid M] (ν : Fin 2 → ZMod p)
    (c : ZMod p) (hc : c ≠ 0) (f : (Fin 2 → ZMod p) → M) :
    ∑ t : ZMod p, f (t • c • ν) = ∑ t : ZMod p, f (t • ν) := by
  refine Fintype.sum_equiv (Equiv.mulRight₀ c hc) _ _ fun t => ?_
  simp [smul_smul]

end w165543

open w165543 in
theorem w249769 : w165543 := by
  intro p _ L j Λ ν h hν hG
  obtain ⟨-, -, ⟨u, -, hu, -⟩, x, y, hxy, hσ⟩ := hG
  set s : v864631 := ∑ t : ZMod p, (6 * x h (t • ν) ^ 2 - (u : v864631) / 2) with w333378
  have hs : s ∈ L := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup L, IntermediateField.mem_fixedField_iff]
    intro σ w519287
    obtain ⟨g, hgA, hgu, hg⟩ := hσ σ w519287
    obtain ⟨c, hc, w704548⟩ := w516855 hν hgA hgu
    have w831213 : σ (u : v864631) = u := (IntermediateField.mem_fixingSubgroup_iff _ _).1 w519287 _ u.2
    have w507174 : ∀ t : ZMod p, σ (x h (t • ν)) = x h (t • c • ν) := fun t => by
      rw [(hg h _).1, Matrix.smul_vecMul, w704548]
    simp only [w333378, map_sum, map_sub, map_mul, map_pow, map_div₀, map_ofNat, w831213, w507174]
    exact w901728 ν c hc fun a => 6 * x h a ^ 2 - (u : v864631) / 2
  refine ⟨⟨s, hs⟩, ?_⟩
  simp only [w333378]
  push_cast
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [(hxy h _).1, hu]
  rfl

end w387988.w875162.w287950
