import P.M32657
import P.M54753

set_option autoImplicit false
namespace w803620.w695254
open IntermediateField w740347.w196953.J

theorem v121055 (w676138 : w803620.w846000) (s0 : w803620.w648548) (w641148 : w803620.w710439) : w803620.w456900 := by
  classical
  intro k F L _ _ _ _ _ _ _ _ K _ _ j hG fg halg
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨w413455, n, z, D, m, g, tb, du, m0, w586492, w575353, r1⟩ := hG
  have hz : w387038 z D := ⟨w413455, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩
  have al := w012919 j z tb.isAlgebraic_field halg
  obtain ⟨τ, _, y, hy⟩ := w163539 _ al
  obtain ⟨D', hD, -⟩ := (w676138 F L fg τ y hy).1
  obtain ⟨φ, w425015, hφ⟩ := s0 k F L K j (Fin n) τ z D y D' hz hD halg
  refine (w641148 F L fg τ y D' hD (Fin n) (j ∘ z)).2 al m m0 (φ ^ m * j g)
    (mul_ne_zero (pow_ne_zero _ w425015) ((map_ne_zero j).2 w586492)) fun O hO => ?_
  have key : ∀ g', GT.v703907 D m g' → ∃ v : τ → L, (∀ i, v i ∈ O) ∧
      O.valuation (φ ^ m * j g') ≤ O.valuation (w707046 D' v) ^ m := by
    intro g' r
    have ex : ∃ (a : K) (u : Fin n → K), j a ∈ O ∧ (∀ i, j (u i) ∈ O) ∧ g' = a * w707046 D u ^ m := by
      rcases w271831 O hO.1 (j : K →+* L) with h | h
      · refine ⟨g', z, h _, fun i => h _, ?_⟩
        unfold w707046
        rw [du, Matrix.det_one, one_pow, mul_one]
      · obtain ⟨a, u, e⟩ := r _ h fun c => by
          show j (algebraMap k K c) ∈ O
          rw [j.commutes, IsScalarTower.algebraMap_apply k F L]
          exact hO.2 _
        exact ⟨a, fun i => u i, a.2, fun i => (u i).2, e⟩
    obtain ⟨a, u, ha, hu, rfl⟩ := ex
    obtain ⟨v, w573381, h⟩ := hφ O hO u hu
    rw [one_mul, pow_one] at h
    refine ⟨v, w573381, ?_⟩
    rw [map_mul j, map_pow j, mul_left_comm, ← mul_pow, map_mul, map_pow]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 ha)).trans (pow_le_pow_left' h m)
  show w588642 D' O m _ (max 1 (w955610.w874281 O (j ∘ z)))⁻¹
  rcases le_or_gt (w955610.w874281 O (j ∘ z)) 1 with c | c
  · obtain ⟨v, w573381, h⟩ := key g w575353
    exact ⟨v, w573381, by rwa [max_eq_left c, inv_one, one_mul]⟩
  · obtain ⟨i₀, -, -⟩ := Finset.lt_sup_iff.1 c
    obtain ⟨i, -, e⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i₀, Finset.mem_univ i₀⟩ fun i => O.valuation ((j ∘ z) i)
    have e' : w955610.w874281 O (j ∘ z) = O.valuation (j (z i)) := e
    obtain ⟨v, w573381, h⟩ := key _ (r1 i)
    refine ⟨v, w573381, ?_⟩
    rw [max_eq_right c.le, le_inv_mul_iff₀ (one_pos.trans c), e', mul_comm, ← map_mul, mul_assoc, ← map_mul]
    exact h

end w803620.w695254
