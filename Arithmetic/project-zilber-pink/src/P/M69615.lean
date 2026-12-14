import P.M68704
import P.M74626

set_option autoImplicit false
namespace w581521.w418758.w643057
theorem low {q : ℕ} (hq : q.Prime) {O : ValuationSubring ℂ} (l : O.valuation (q : ℂ) < 1) {a : ℂ} (h : IsAlgebraic ℚ a) (z : a ≠ 0) :
    ∃ m : ℕ, O.valuation (q : ℂ) ^ m ≤ O.valuation a := by
  obtain ⟨n, n0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h.inv).exists_integral_multiple
  obtain ⟨w, e⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := O) i.tower_top
  obtain ⟨m, n', c, rfl⟩ := WfDvdMonoid.max_power_factor n0 (Nat.prime_iff_prime_int.1 hq).irreducible
  obtain ⟨s, t, u⟩ := (Nat.prime_iff_prime_int.1 hq).irreducible.coprime_iff_not_dvd.2 c
  have k : ∀ b : ℤ, O.valuation b ≤ 1 := fun b => (O.valuation_le_one_iff _).2 (intCast_mem _ b)
  have k' : ∀ b b' : ℤ, O.valuation b' < 1 → O.valuation (b * b') < 1 := fun b b' y =>
    (map_mul _ _ _).trans_lt ((mul_le_of_le_one_left' (k b)).trans_lt y)
  have o : O.valuation n' = 1 := (k n').antisymm (not_lt.1 fun y => by
    have := O.valuation.map_add_lt (k' s q (by simpa using l)) (k' t n' y)
    rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_add, u, Int.cast_one, map_one] at this
    exact this.false)
  rw [zsmul_eq_mul, eq_mul_inv_iff_mul_eq₀ z] at e
  refine ⟨m, le_of_eq_of_le (by simpa [o] using congrArg O.valuation e.symm) (mul_le_of_le_one_left' (O.valuation_le_one w))⟩

theorem w420516 (w685942 : w167885.w024916) : w494866 := fun r q a O al a0 u hq n l => by
  haveI := Fact.mk hq
  have k : ∀ a ∈ O, IsAlgebraic ℚ a → a ≠ 0 → (∀ σ, w167885.w231743 O σ → σ a = a) → ∃ t : ℕ, O.valuation a = O.valuation (q : ℂ) ^ t :=
    fun a m al a0 f => by
    obtain ⟨W, w368920, le, w⟩ := ((w685942 q O hq l).2.2 {a} (by simpa using al)).1 (by simpa using ⟨m, f⟩)
    replace w := w a (Finset.mem_singleton_self a)
    have v1 : ∀ x : W, O.valuation x ≤ 1 := fun x => (O.valuation_le_one_iff _).2 (le x.2).1
    haveI : Algebra.Etale ℤ W := RingHom.etale_algebraMap.1 w368920
    haveI := CharP.quotient W q fun y => y.exists_left_inv.elim fun b e => by
      have := (map_mul _ _ _).trans_lt ((mul_le_of_le_one_left' (v1 b)).trans_lt l)
      rw [show b.1 * q = 1 from congrArg Subtype.val e, map_one] at this
      exact this.false
    letI := ZMod.algebra (W ⧸ Ideal.span {(q : W)}) q
    haveI := Algebra.FormallyUnramified.of_restrictScalars ℤ (ZMod q) (W ⧸ Ideal.span {(q : W)})
    haveI := Algebra.FiniteType.of_restrictScalars_finiteType ℤ (ZMod q) (W ⧸ Ideal.span {(q : W)})
    haveI := Algebra.FormallyUnramified.isReduced_of_field (ZMod q) (W ⧸ Ideal.span {(q : W)})
    haveI := Algebra.FormallyUnramified.finite_of_free (ZMod q) (W ⧸ Ideal.span {(q : W)})
    haveI := Module.finite_of_finite (ZMod q) (M := W ⧸ Ideal.span {(q : W)})
    obtain ⟨M, h⟩ := low hq l al a0
    clear m al a0 f le
    induction M generalizing a with
    | zero => exact ⟨0, ((v1 ⟨a, w⟩).trans_eq (pow_zero _).symm).antisymm h⟩
    | succ M ih =>
      rcases (v1 ⟨a, w⟩).eq_or_lt with e | e
      · exact ⟨0, e.trans (pow_zero _).symm⟩
      obtain ⟨i, j, lt, y⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
        (f := fun i : ℕ => Ideal.Quotient.mk (Ideal.span {(q : W)}) ⟨a, w⟩ ^ i) (fun _ => Set.mem_univ _) Set.finite_univ
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt lt
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 (IsReduced.eq_zero
        (Ideal.Quotient.mk (Ideal.span {(q : W)}) (⟨a, w⟩ * (1 - ⟨a, w⟩ ^ (j + 1)))) ⟨i + 1, by
          rw [map_mul, map_sub, map_pow, map_one]
          generalize Ideal.Quotient.mk (Ideal.span {(q : W)}) ⟨a, w⟩ = x at y ⊢
          rw [mul_pow, pow_succ (1 - _)]
          linear_combination x * (1 - x ^ (j + 1)) ^ i * y⟩))
      have e' := congrArg O.valuation (show a * (1 - a ^ (j + 1)) = q * b from congrArg Subtype.val hb)
      rw [map_mul, map_mul, O.valuation.map_one_sub_of_lt ((map_pow _ _ _).trans_lt (pow_lt_one₀ zero_le' e j.succ_ne_zero)),
        mul_one] at e'
      rw [e', pow_succ'] at h
      obtain ⟨t, ht⟩ := ih b b.2 (le_of_mul_le_mul_left h ((Valuation.pos_iff _).2 (Nat.cast_ne_zero.2 hq.ne_zero)))
      exact ⟨t + 1, by rw [e', ht, pow_succ']⟩
  rcases O.mem_or_inv_mem a with m | m
  · exact (k a m al a0 fun σ => u q O σ hq n l).elim fun t h => ⟨t, h.trans (zpow_natCast _ t).symm⟩
  · obtain ⟨t, h⟩ := k _ m al.inv (inv_ne_zero a0) fun σ i => by rw [map_inv₀, u q O σ hq n l i]
    exact ⟨-t, by rw [zpow_neg, zpow_natCast, ← h, map_inv₀, inv_inv]⟩

end w581521.w418758.w643057
