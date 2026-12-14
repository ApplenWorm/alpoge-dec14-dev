import P.M26794

noncomputable section

namespace w439130.w893729.v010040

open Module NumberField w848704
open scoped Classical

def w142911 {F E : Type} [Field F] [Field E] [Algebra F w687479] [Algebra E w687479]
    (h : w231743 F ≤ w231743 E) (a : F) : E :=
  Classical.choose (h (up a) ⟨a, rfl⟩)

theorem w658104 {F E : Type} [Field F] [Field E] [Algebra F w687479] [Algebra E w687479]
    (h : w231743 F ≤ w231743 E) (a : F) : algebraMap E w687479 (w142911 h a) = algebraMap F w687479 a :=
  Classical.choose_spec (h (up a) ⟨a, rfl⟩)

def w954234 {F E : Type} [Field F] [Field E] [Algebra F w687479] [Algebra E w687479]
    (h : w231743 F ≤ w231743 E) : F →+* E where
  toFun := w142911 h
  map_one' := (algebraMap E w687479).injective (by rw [w658104, map_one, map_one])
  map_mul' a b := (algebraMap E w687479).injective (by
    rw [w658104, map_mul, map_mul, w658104, w658104])
  map_zero' := (algebraMap E w687479).injective (by rw [w658104, map_zero, map_zero])
  map_add' a b := (algebraMap E w687479).injective (by
    rw [w658104, map_add, map_add, w658104, w658104])

theorem w440862 : w815817 := by
  intro w926984 w674138 F _ _ _ E _ _ _ T h
  let : Algebra F E := (w954234 h).toAlgebra
  have : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  have w974735 : ∀ a : F, algebraMap E w687479 (algebraMap F E a) = algebraMap F w687479 a :=
    w658104 h
  have hrank : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    rw [← Module.finrank_mul_finrank ℚ F E]; push_cast; ring
  obtain ⟨f, t, ht, hft, hS⟩ := w674138 F E
  choose S hS w956764 using hS
  refine ⟨fun v => v.comap (algebraMap F E), f, fun v => (t v : ℝ), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    exact_mod_cast ht v
  · intro v a
    show T.inf v (algebraMap F w687479 a) = _
    rw [← w974735, T.inf_eq]
    rfl
  · intro v a
    show T.fin v (algebraMap F w687479 a) = _
    rw [← w974735, T.w427449, hft, Real.rpow_natCast]
  · intro l
    exact (S l).finite_toSet.subset (fun v w573381 => (hS l v).2 w573381)
  · intro φ
    rw [w926984 F E φ, hrank]
    ring
  · intro φ hφ
    have hsupp :
        Function.support (fun v => (t v : ℝ) * φ (f v)) ⊆ ↑(hφ.toFinset.biUnion S) := by
      intro v w573381
      have w713276 : φ (f v) ≠ 0 := right_ne_zero_of_mul w573381
      simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Set.Finite.mem_toFinset,
        Function.mem_support]
      exact ⟨f v, w713276, (hS _ v).2 rfl⟩
    rw [finsum_eq_sum_of_support_subset _ hsupp,
      finsum_eq_sum_of_support_subset φ (hφ.coe_toFinset.symm.subset), Finset.sum_biUnion]
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hl : ∀ v ∈ S l, (t v : ℝ) * φ (f v) = t v * φ l := fun v w573381 => by
        rw [(hS l v).1 w573381]
      rw [Finset.sum_congr rfl hl, ← Finset.sum_mul, ← Nat.cast_sum, w956764 l, hrank]
      ring
    · intro l _ l' _ w713276
      rw [Function.onFun, Finset.disjoint_left]
      intro v h1 h2
      exact w713276 (((hS l v).1 h1).symm.trans ((hS l' v).1 h2))

end w439130.w893729.v010040
