import P.M29186
import P.M06740

set_option autoImplicit false
open IntermediateField Set w803620 w803620.w603980 w740347.w196953.J

namespace w675311.K

theorem w352017.iff {k K : Type} [Field k] [Field K] [Algebra k K] (fg : v021549 k K) {n : ℕ} {O : ValuationSubring K} {u : Fin n → K}
    {i : Fin n} {D : Fin n → Derivation k K K} : w600454.w323972 O u i D ↔ w220459 k O u i ∧ w369767 O (u i) ∧ w387038 u D := by
  refine ⟨fun ⟨tb, du, un, w398963⟩ => ?_, fun ⟨w269440, un, w357546⟩ => ⟨w269440.1, Matrix.ext fun a b => (w357546.dual a b).trans Matrix.one_apply.symm,
    fun a => Iff.trans ⟨un.2.2 a, fun h => h.trans_lt un.2.1⟩ (w093269 O un.1).symm, w269440.2.2⟩⟩
  have n0 := tb.1.ne_zero i
  have l : O.valuation (u i) < 1 := (un _).2 (by rw [div_self n0]; exact O.one_mem)
  exact ⟨⟨tb, l, w398963⟩, ⟨n0, l, fun a h => (w093269 O n0).1 ((un a).1 h)⟩, fg, tb,
    fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩

theorem w030009 : w914356 → w277772 → w600454.w277772 := by
  intro o tb k K _ _ _ _ n m q z y μ π w331580 top w007793 m1 fin w837908 t0 t1
  have := w684624 (AlgebraicClosure ℚ) k
  have fg : v021549 k K := fg_def.2 ⟨_, finite_range y, top⟩
  obtain ⟨D, w357546⟩ := v099498 o.w676138 fg w007793
  obtain ⟨M, M0, g, w586492, hg⟩ := tb k K n q z D y μ w357546 ⟨top, m1, fin⟩ n m z π w331580 w007793.isAlgebraic_field w837908
    fun O u i D' w269440 un w338389 I => by
      obtain ⟨β, hβ, w277002, e⟩ := w549013 z O
      have d := (w352017.iff fg).2 ⟨w269440, un, w338389⟩
      beta_reduce
      rw [← e, ← map_inv₀, ← w093269 O (inv_ne_zero w277002), div_inv_eq_mul]
      rcases hβ with rfl | ⟨a, rfl⟩
      · rw [mul_one]
        exact t0 O u i D' d I _ rfl
      · convert t1 a O u i D' d I (wt I i) rfl using 1
        simp only [w668941, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
        ring
  have key : ∀ a, (∀ O : ValuationSubring K, O.valuation a ≤ ht z O) → w600454.w232148 k μ z M (g * a) := by
    intro a ha O u i D' d
    obtain ⟨w269440, un, w338389⟩ := (w352017.iff fg).1 d
    have w726233 := (o.w102785 k K fg _ O u i w269440).1
    have h := ((o.w840570 k K fg _ z D w357546 O w726233).2.1 u i M _ _ w269440 un).1
      ((hg O w726233 _ un).smul (mul_inv_le_one_of_le₀ (ha O) zero_le))
    obtain ⟨w271445, w403562⟩ := w874362 o.w676138 w357546 w338389
    have w630743 : w707046 D z = 1 := by
      rw [w707046, ← Matrix.det_one (n := Fin n)]
      exact congrArg _ (Matrix.ext fun a b => (w357546.dual a b).trans Matrix.one_apply.symm)
    rw [one_mul, ← map_pow, ← w093269 O (pow_ne_zero _ w271445)] at h
    convert h using 1
    rw [show (Matrix.of fun a b => D' a (z b)).det = (w707046 D u)⁻¹ from eq_inv_of_mul_eq_one_right ((w403562 z).symm.trans w630743)]
    ring
  exact ⟨M, M0, g, w586492, by simpa using key 1 fun O => (map_one _).trans_le (w017923 _ _), fun a => key _ fun O => w647261 z O a⟩

end w675311.K
