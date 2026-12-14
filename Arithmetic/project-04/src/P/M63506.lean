import P.M50957
import P.M81897
import P.M99919
set_option autoImplicit false

namespace w258468.w575609.C
open w803620 Set IntermediateField Filter
variable {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {O : ValuationSubring K} {π a : K}

theorem w690472 (d : IsDiscreteValuationRing O) (m : a ∈ O) (a0 : a ≠ 0) : ∃ n : ℕ, ∀ π, w369767 O π → O.valuation a = O.valuation π ^ n := by
  obtain ⟨ϖ, i⟩ := IsDiscreteValuationRing.exists_irreducible O
  have e : ∀ c ∈ O, c ≠ 0 → ∃ n : ℕ, O.valuation c = O.valuation ϖ ^ n := fun c m c0 => by
    obtain ⟨n, u, q⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (x := ⟨c, m⟩) (fun z => c0 (congrArg Subtype.val z)) i
    exact ⟨n, by rw [show c = (u : O) * (ϖ : K) ^ n from congrArg Subtype.val q, map_mul, map_pow, O.valuation_unit, one_mul]⟩
  refine (e a m a0).imp fun n q π u => q.trans (congrArg (· ^ n) (le_antisymm (u.2.2 _ ((O.valuation_lt_one_iff ϖ).1 i.not_isUnit)) ?_))
  obtain ⟨r, w⟩ := e π ((O.valuation_le_one_iff π).1 u.2.1.le) u.1
  exact w.trans_le (pow_le_of_le_one zero_le (O.valuation_le_one ϖ) fun z => u.2.1.ne (by rw [w, z, pow_zero]))
theorem w414643 (d : IsDiscreteValuationRing O) (u : w369767 O π) (m : a ∈ O) (a0 : a ≠ 0) (n : ℕ) :
    (O.valuation a ≤ O.valuation π ^ n → n ≤ sSup {e | ∀ π, w369767 O π → O.valuation a ≤ O.valuation π ^ e}) ∧
      (O.valuation π ^ n ≤ O.valuation a → sSup {e | ∀ π, w369767 O π → O.valuation a ≤ O.valuation π ^ e} ≤ n) := by
  obtain ⟨r, q⟩ := w690472 d m a0
  rw [w001413.P.w006822 u (q π u), q π u]
  exact ⟨(pow_le_pow_iff_right_of_lt_one₀ (O.valuation.pos_iff.2 u.1) u.2.1).1, (pow_le_pow_iff_right_of_lt_one₀ (O.valuation.pos_iff.2 u.1) u.2.1).1⟩
theorem w364621 {m μ w : ℕ} (h : 0 < μ) (l : μ ≤ w) (N : ℕ) : N * m ≤ m ⌈/⌉ μ * (N * w) := by
  rw [mul_left_comm, mul_comm _ w]
  exact Nat.mul_le_mul_left N ((le_smul_ceilDiv h).trans (Nat.mul_le_mul_right _ l))
theorem v745273 {g c : K} {m r : ℕ} (l : r ≤ m) (p : π ≠ 0) (h : (g * π ^ (m - r) * c) ^ 1 / π ^ m ∈ O) : O.valuation (g * c) ≤ O.valuation π ^ r := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le l
  rw [← map_pow, ← w949994.W.w269440 (pow_ne_zero _ p)]
  convert h using 1
  rw [Nat.add_sub_cancel_left]
  field_simp
  ring
variable [CharZero k]
theorem w733844 (w676138 : w846000) (w102785 : w866873) (w420516 : w494866) (fg : v021549 k K) {W : Set K} (f : W.Finite) (a0 : a ≠ 0) :
    {O : ValuationSubring K | O.valuation a < 1 ∧ ∃ (u : σ → K) (i : σ), w220459 k O u i ∧ ∀ j ≠ i, u j ∈ W}.Finite := by
  refine ((Finite.pi' fun _ : σ => f.insert a).biUnion fun y _ => finite_iUnion fun i : σ => (?_ : {O | w220459 k O y i}.Finite)).subset ?_
  · refine (eq_empty_or_nonempty {O | w220459 k O y i}).elim (fun e => finite_empty.subset e.le) fun ⟨O, d⟩ => ?_
    obtain ⟨D, w357546, -⟩ := (w676138 k K fg σ y d.1).1
    have := w357546.fin
    exact finite_of_encard_le_coe (w453556.W.w361913 fun O d => (w420516 k K fg σ O y i d).1.imp fun _ h => h.2)
  · rintro O ⟨l, u, i, d, m⟩
    obtain ⟨w726233, w736026, -⟩ := w102785 k K fg σ O u i d
    exact mem_biUnion (x := Function.update u i a) ((Function.forall_update_iff u fun _ c => c ∈ insert a W).2 ⟨.inl rfl, fun j n => .inr (m j n)⟩)
      (mem_iUnion.2 ⟨i, w949994.W.w215508 w726233.2 d.1 w736026 d.2.2 a0 l⟩)
theorem w375114 (w676138 : w846000) (w102785 : w866873) (w420516 : w494866) (fg : v021549 k K) {W : Set K} (f : W.Finite) : ∃ N ≠ 0, ∀ a ∈ W, a ≠ 0 → ∀ (O : ValuationSubring K) (u : σ → K) i π,
    w220459 k O u i → (∀ j ≠ i, u j ∈ W) → w369767 O π → O.valuation π ^ N ≤ O.valuation a := by
  obtain ⟨N, n, h⟩ := ((eventually_ne_atTop 0).and ((eventually_all_finite (f.subset (sep_subset W (· ≠ 0)))).2 fun a m =>
    (eventually_all_finite (w733844 (σ := σ) w676138 w102785 w420516 fg f m.2)).2 fun O ⟨l, u, i, d, _⟩ => (w690472 (w102785 k K fg σ O u i d).1.1 ((O.valuation_le_one_iff a).1 l.le) m.2).elim
      fun r q => (eventually_ge_atTop r).mono fun N le π (u : w369767 O π) => (pow_le_pow_of_le_one zero_le u.2.1.le le).trans_eq (q π u).symm)).exists
  exact ⟨N, n, fun a m a0 O u i π d w un => (lt_or_ge (O.valuation a) 1).elim (fun l => h a ⟨m, a0⟩ O ⟨l, u, i, d, w⟩ π un) (pow_le_one₀ zero_le un.2.1.le).trans⟩
theorem v418731 {z : σ → K} {D : σ → Derivation k K K} (w357546 : w387038 z D) : ∃ θ, adjoin k (insert θ (range z)) = ⊤ := by
  have := w357546.fin
  have := w357546.v709014
  refine (Field.exists_primitive_element (adjoin k (range z)) K).imp fun θ e => ?_
  rw [← union_singleton, ← adjoin_adjoin_left, e, restrictScalars_top]
omit [CharZero k] in
theorem w347363 {τ : Type} [Fintype τ] [DecidableEq τ] {z : σ → K} {D : σ → Derivation k K K} (w357546 : w387038 z D) (e : τ ≃ σ) : w387038 (z ∘ e) (D ∘ e) :=
  ⟨w357546.fg, w357546.tb.comp_equiv e, fun a b => (w357546.dual _ _).trans (if_congr e.apply_eq_iff_eq rfl rfl)⟩

end w258468.w575609.C
