import P.M91589

noncomputable section

open Set

namespace w439130.w705092.v746865
open w772194 (w685947)

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem w774889 (O : ValuationSubring K) {q : Polynomial K} (hq : q.Monic) {x : K}
    (hx : q.eval x = 0) {B : O.ValueGroup} (hB : 1 ≤ B)
    (hc : ∀ j < q.natDegree, O.valuation (q.coeff j) ≤ B) : O.valuation x ≤ B := by
  by_contra h
  rw [not_le] at h
  set n := q.natDegree
  have hx1 : 1 < O.valuation x := lt_of_le_of_lt hB h
  have hx0 : 0 < O.valuation x := lt_trans zero_lt_one hx1
  have hsum : q.eval x = x ^ n + ∑ j ∈ Finset.range n, q.coeff j * x ^ j := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hq.coeff_natDegree, one_mul, add_comm]
  have hlt : O.valuation (∑ j ∈ Finset.range n, q.coeff j * x ^ j) < O.valuation x ^ n := by
    refine Valuation.map_sum_lt _ (pow_ne_zero _ hx0.ne') fun j hj => ?_
    have hj' : j < n := Finset.mem_range.mp hj
    rw [map_mul, map_pow]
    calc O.valuation (q.coeff j) * O.valuation x ^ j ≤ B * O.valuation x ^ j :=
          mul_le_mul' (hc j hj') le_rfl
      _ < O.valuation x * O.valuation x ^ j := mul_lt_mul_of_pos_right h (pow_pos hx0 j)
      _ = O.valuation x ^ (j + 1) := by rw [pow_succ, mul_comm]
      _ ≤ O.valuation x ^ n := pow_le_pow_right₀ hx1.le hj'
  have heq : x ^ n = -∑ j ∈ Finset.range n, q.coeff j * x ^ j := eq_neg_of_add_eq_zero_left (hsum ▸ hx)
  have := congrArg O.valuation heq
  rw [Valuation.map_neg, map_pow] at this
  exact (ne_of_lt hlt) this.symm

private def w136874 {d : ℕ} (O : ValuationSubring K) (y : Fin (d + 2) → K) : O.ValueGroup :=
  Finset.univ.sup' Finset.univ_nonempty fun a => O.valuation (y a)

private theorem w625778 {d : ℕ} (O : ValuationSubring K) (y : Fin (d + 2) → K) (a : Fin (d + 2)) :
    O.valuation (y a) ≤ w136874 O y :=
  Finset.le_sup' (fun a => O.valuation (y a)) (Finset.mem_univ a)

private theorem w866713 {d : ℕ} (O : ValuationSubring K) (y : Fin (d + 2) → K) (h1 : y 1 = 1) :
    1 ≤ w136874 O y := by
  simpa [h1] using w625778 O y 1

private theorem w659229 {d : ℕ} (y : Fin (d + 2) → K) (h1 : y 1 = 1) {r : K}
    (hr : r ∈ Algebra.adjoin k (range y)) : ∃ D : ℕ, ∀ O : ValuationSubring K,
      (∀ a : k, algebraMap k K a ∈ O) → O.valuation r ≤ w136874 O y ^ D := by
  induction hr using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨1, fun O _ => by simpa using w625778 O y a⟩
  | algebraMap a =>
    exact ⟨0, fun O hO => by simpa using (O.valuation_le_one_iff _).mpr (hO a)⟩
  | add a b _ _ ha hb =>
    obtain ⟨D, hD⟩ := ha
    obtain ⟨E, hE⟩ := hb
    refine ⟨max D E, fun O hO => (Valuation.map_add _ _ _).trans (max_le ?_ ?_)⟩
    · exact (hD O hO).trans (pow_le_pow_right₀ (w866713 O y h1) (le_max_left _ _))
    · exact (hE O hO).trans (pow_le_pow_right₀ (w866713 O y h1) (le_max_right _ _))
  | mul a b _ _ ha hb =>
    obtain ⟨D, hD⟩ := ha
    obtain ⟨E, hE⟩ := hb
    exact ⟨D + E, fun O hO => by rw [map_mul, pow_add]; exact mul_le_mul' (hD O hO) (hE O hO)⟩

private theorem w387302 {d : ℕ} (y : Fin (d + 2) → K) (S : Finset K)
    (hS : ∀ c ∈ S, c ∈ IntermediateField.adjoin k (range y)) :
    ∃ t ∈ Algebra.adjoin k (range y), t ≠ 0 ∧ ∀ c ∈ S, t * c ∈ Algebra.adjoin k (range y) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, Subalgebra.one_mem _, one_ne_zero, by simp⟩
  | insert a S _ ih =>
    obtain ⟨t, ht, w846707, htS⟩ := ih fun c hc => hS c (Finset.mem_insert_of_mem hc)
    obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp (hS a (Finset.mem_insert_self _ _))
    by_cases hs0 : s = 0
    · refine ⟨t, ht, w846707, fun c hc => ?_⟩
      rcases Finset.mem_insert.mp hc with rfl | hc
      · simp [hs0]
      · exact htS c hc
    refine ⟨t * s, Subalgebra.mul_mem _ ht hs, mul_ne_zero w846707 hs0, fun c hc => ?_⟩
    rcases Finset.mem_insert.mp hc with rfl | hc
    · rw [mul_assoc, mul_div_cancel₀ _ hs0]
      exact Subalgebra.mul_mem _ ht hr
    · rw [mul_comm t s, mul_assoc]
      exact Subalgebra.mul_mem _ hs (htS c hc)

theorem w023916 : w524132 := by
  intro k K _ _ _ d r y x h1 halg
  classical
  set L := IntermediateField.adjoin k (range y)
  let p : Fin r → Polynomial L := fun i => minpoly L (x i)
  let S : Finset K := Finset.univ.biUnion fun i =>
    (Finset.range (p i).natDegree).image fun j => algebraMap L K ((p i).coeff j)
  obtain ⟨t, ht, w846707, htS⟩ := w387302 (k := k) y S fun c hc => by
    simp only [S, Finset.mem_biUnion, Finset.mem_image] at hc
    obtain ⟨i, -, j, -, rfl⟩ := hc
    exact ((p i).coeff j).2
  obtain ⟨w063846, w378312⟩ := w659229 y h1 ht
  choose D hD using fun c : S => w659229 y h1 (htS c c.2)
  let E := max w063846 (Finset.univ.sup D)
  refine ⟨t, E, w846707, fun i O hO => ?_⟩
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun a => O.valuation (y a)
  refine ⟨a, ?_⟩
  rw [map_pow, ← show w136874 O y = O.valuation (y a) from ha]
  set M := w136874 O y
  have hM : 1 ≤ M := w866713 O y h1
  have ht' : 0 < O.valuation t := by
    rw [pos_iff_ne_zero]; exact (Valuation.ne_zero_iff _).mpr w846707
  have w601432 : ∀ c ∈ S, O.valuation (t * c) ≤ M ^ E := fun c hc =>
    (hD ⟨c, hc⟩ O hO).trans (pow_le_pow_right₀ hM ((Finset.le_sup (f := D) (Finset.mem_univ ⟨c, hc⟩)).trans
      (le_max_right _ _)))
  have w021880 : O.valuation t ≤ M ^ E := (w378312 O hO).trans (pow_le_pow_right₀ hM (le_max_left _ _))
  have hint : IsIntegral L (x i) := (Algebra.IsAlgebraic.isAlgebraic (x i)).isIntegral
  let q := (p i).map (algebraMap L K)
  have hqm : q.Monic := (minpoly.monic hint).map _
  have w255491 : q.eval (x i) = 0 := by
    rw [Polynomial.eval_map_algebraMap]; exact minpoly.aeval L (x i)
  have hx := w774889 O hqm w255491 (B := max 1 (M ^ E * (O.valuation t)⁻¹)) (le_max_left _ _)
    fun j hj => by
      rw [Polynomial.natDegree_map, Polynomial.coeff_map] at *
      refine le_max_of_le_right ?_
      rw [le_mul_inv_iff₀ ht', mul_comm, ← map_mul]
      exact w601432 _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩⟩)
  rw [map_mul]
  rcases le_total 1 (M ^ E * (O.valuation t)⁻¹) with hle | hle
  · rw [max_eq_right hle] at hx
    calc O.valuation t * O.valuation (x i) ≤ O.valuation t * (M ^ E * (O.valuation t)⁻¹) :=
          mul_le_mul' le_rfl hx
      _ = M ^ E := by rw [mul_comm, mul_assoc, inv_mul_cancel₀ ht'.ne', mul_one]
  · rw [max_eq_left hle] at hx
    calc O.valuation t * O.valuation (x i) ≤ O.valuation t * 1 := mul_le_mul' le_rfl hx
      _ ≤ M ^ E := by rw [mul_one]; exact w021880

end w439130.w705092.v746865
