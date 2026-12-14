import P.M52454

namespace w823596.w439952

open Polynomial IntermediateField Filter

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

def w560785 (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] : Prop :=
  ∀ N, ∃ x : Ω, IsIntegral K x → N < (minpoly K x).natDegree

theorem w831951 [IsAlgClosed Ω] (c : K) (h : ∀ q : ℕ, q.Prime → ∀ y : K, y ^ q ≠ c) : w560785 K Ω := by
  intro N
  obtain ⟨q, w087246, w105579⟩ := Nat.exists_infinite_primes (N + 1)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω c) w105579.pos
  refine ⟨x, fun _ => ?_⟩
  rw [← minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime w105579 (h q w105579))
    (by simp [hx]) (monic_X_pow_sub_C c w105579.ne_zero), natDegree_X_pow_sub_C]
  exact w087246

theorem w560785.v327114 (h : w560785 K Ω) (L : IntermediateField K Ω) [FiniteDimensional K L] : w560785 L Ω := by
  intro N
  obtain ⟨x, hx⟩ := h (Module.finrank K L * N)
  refine ⟨x, fun hi => ?_⟩
  have : FiniteDimensional L L⟮x⟯ := adjoin.finiteDimensional hi
  have : FiniteDimensional K L⟮x⟯ := Module.Finite.trans L _
  have : IsScalarTower K L⟮x⟯ Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Free L L⟮x⟯ := Module.Free.of_divisionRing _ _
  have h2 := minpoly.natDegree_le (A := K) (AdjoinSimple.gen L x)
  rw [← Module.finrank_mul_finrank K L, adjoin.finrank hi,
    ← minpoly.algebraMap_eq (algebraMap L⟮x⟯ Ω).injective] at h2
  exact lt_of_mul_lt_mul_left ((hx (isIntegral_trans x hi)).trans_le h2) (Nat.zero_le _)

theorem w560785.v717013 [IsAlgClosed Ω] (h : w560785 K Ω) (a : Ω) : w560785 K⟮a⟯ Ω := by
  by_cases ha : IsAlgebraic K a
  · have := adjoin.finiteDimensional ha.isIntegral
    exact h.v327114 _
  refine w831951 (AdjoinSimple.gen K a) fun q hq ⟨y, hy⟩ e => ?_
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff K _).1 hy
  have inj := transcendental_iff_injective.1 ha
  have e1 : (aeval a r / aeval a s) ^ q = a := congrArg Subtype.val e
  have a0 : a ≠ 0 := fun k => ha (k ▸ isAlgebraic_zero)
  have s0 : aeval a s ≠ 0 := fun k => a0 (by rw [← e1, k, div_zero, zero_pow hq.ne_zero])
  have e2 : r ^ q = X * s ^ q := inj (by
    rw [div_pow, div_eq_iff (pow_ne_zero _ s0)] at e1
    simpa using e1)
  have w694113 := congrArg natDegree e2
  rw [natDegree_mul X_ne_zero (pow_ne_zero _ fun k => s0 (by rw [k, map_zero])), natDegree_pow,
    natDegree_pow, natDegree_X] at w694113
  exact hq.one_lt.ne' (Nat.dvd_one.1
    ((Nat.dvd_add_left (dvd_mul_right q _)).1 (w694113 ▸ dvd_mul_right q _)))

theorem w560785.v807101 [IsAlgClosed Ω] (h : w560785 K Ω) (S : Finset Ω) : w560785 (adjoin K (S : Set Ω)) Ω :=
  induction_on_adjoin_finset S (fun L => w560785 L Ω) (h.v327114 ⊥) fun _ x _ k => k.v717013 x

theorem w078928 [IsAlgClosed Ω] {p : ℕ} [hp : Fact p.Prime] {O : ValuationSubring K}
    (h : w896417 p O) : w560785 K Ω := by
  have := h.char
  refine w831951 (p : K) fun q hq y e => ?_
  have p0 : (p : K) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have h1 : O.valuation p < 1 := by
    rw [← not_le, O.valuation.one_le_val_iff p0, O.valuation_le_one_iff]
    exact h.proper
  have h2 : O.valuation y < 1 := by
    rw [← e, map_pow] at h1
    exact lt_of_not_ge fun k => h1.not_ge (one_le_pow₀ k)
  have h3 : ∀ z ∈ O, ∀ x, O.valuation x < 1 → O.valuation (x * z) < 1 := fun z hz x hx => by
    rw [map_mul]
    exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff z).2 hz)).trans_lt hx
  obtain ⟨a, a1, z, w617143, e1⟩ := h.residue y ((O.valuation_le_one_iff _).1 h2.le)
  by_cases a0 : a = 0
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hq.two_le
    have e2 : (p : K) * (p ^ k * z ^ (2 + k)) = 1 := mul_left_cancel₀ p0 (by
      rw [mul_one]
      refine Eq.trans ?_ e
      rw [e1, a0]
      ring)
    have := h3 _ (mul_mem (pow_mem (natCast_mem O p) k) (pow_mem w617143 (2 + k))) _ h1
    rw [e2, map_one] at this
    exact this.false
  · have h4 : O.valuation a < 1 := by
      rw [← sub_eq_iff_eq_add.2 e1]
      exact O.valuation.map_sub_lt h2 (h3 z w617143 _ h1)
    obtain ⟨u, w, e2⟩ := Nat.isCoprime_iff_coprime.2 (Nat.coprime_of_lt_prime a0 a1 hp.out)
    have w694113 : (p : K) * u + a * w = 1 := by
      rw [mul_comm, mul_comm _ (w : K)]
      exact_mod_cast congrArg (Int.cast : ℤ → K) e2
    have := O.valuation.map_add_lt (h3 _ (intCast_mem O u) _ h1) (h3 _ (intCast_mem O w) _ h4)
    rw [w694113, map_one] at this
    exact this.false

end

variable {Ω : Type} [Field Ω]

def w153461 (N : ℕ) (P : Set Ω) (b : ℕ → Ω) (x : Ω) : Prop :=
  ∃ y : Fin N → Ω, (∀ j, ∃ c : Fin N → Ω, (∀ i, c i ∈ P) ∧ ∑ i, c i * b i = y j) ∧
    ¬ (∀ j, y j = 0) ∧ ∑ j, y j * x ^ (j : ℕ) = 0

theorem w443898 [IsAlgClosed Ω] {P : Subfield Ω} (h : w560785 P Ω) (b : ℕ → Ω) (m : ℕ) :
    ∃ x, ∀ N < m, ¬ w153461 N P b x := by
  classical
  obtain ⟨x, hx⟩ := h.v807101 ((Finset.range m).image b) m
  refine ⟨x, fun N hN ⟨y, h1, h2, h3⟩ => h2 fun j => ?_⟩
  set L := adjoin P (((Finset.range m).image b : Finset Ω) : Set Ω)
  have h4 : ∀ j, y j ∈ L := fun j => by
    obtain ⟨c, c1, c2⟩ := h1 j
    rw [← c2]
    exact sum_mem fun i _ => mul_mem (L.algebraMap_mem ⟨_, c1 i⟩)
      (subset_adjoin _ _ (Finset.mem_image_of_mem b (Finset.mem_range.2 (i.2.trans hN))))
  let f : L[X] := ∑ j : Fin N, monomial j ⟨y j, h4 j⟩
  have f1 : aeval x f = 0 := by simpa [f] using h3
  have f2 : f.natDegree ≤ m :=
    natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_monomial_le _).trans (j.2.trans hN).le
  by_cases w085608 : f = 0
  · have := congrArg (fun g : L[X] => (g.coeff j).1) w085608
    simpa [f, coeff_monomial, Fin.val_inj] using this
  · exact ((hx (IsAlgebraic.isIntegral ⟨f, w085608, f1⟩)).not_ge
      ((natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ w085608 f1)).trans f2)).elim

theorem w547718 (P : Subfield Ω) (a : ℕ → Ω) : ∃ b : ℕ → Ω, ∀ x : Ω,
    IsAlgebraic (Subfield.closure ((P : Set Ω) ∪ Set.range a)) x → ∃ N, w153461 N P b x := by
  let b := fun n => ((Denumerable.ofNat (List ℕ) n).map a).prod
  refine ⟨b, fun x hx => ?_⟩
  have h1 : ∀ y ∈ Submonoid.closure (Set.range a), ∃ l : List ℕ, (l.map a).prod = y := by
    intro y hy
    induction hy using Submonoid.closure_induction with
    | mem _ h => exact h.elim fun i e => ⟨[i], by simpa using e⟩
    | one => exact ⟨[], rfl⟩
    | mul _ _ _ _ h h' => exact h.elim fun l e => h'.elim fun l' e' => ⟨l ++ l', by simp [e, e']⟩
  have h2 : ∀ y ∈ Submodule.span P (Submonoid.closure (Set.range a) : Set Ω),
      ∀ᶠ N in atTop, y ∈ Submodule.span P (Set.range fun i : Fin N => b i) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y h =>
      obtain ⟨l, rfl⟩ := h1 y h
      exact (eventually_gt_atTop (Encodable.encode l)).mono fun N hN =>
        Submodule.subset_span ⟨⟨_, hN⟩, by simp [b]⟩
    | zero => exact Eventually.of_forall fun _ => zero_mem _
    | add _ _ _ _ h h' => exact (h.and h').mono fun _ k => add_mem k.1 k.2
    | smul c _ _ h => exact h.mono fun _ k => Submodule.smul_mem _ c k
  rw [← show Set.range (algebraMap P Ω) = P from Subtype.range_coe] at hx
  obtain ⟨f, w085608, f1⟩ := (IntermediateField.isAlgebraic_adjoin_iff (F := P) (s := Set.range a)).1 hx
  obtain ⟨N, n1, w570428⟩ := ((eventually_gt_atTop f.natDegree).and ((eventually_all_finset f.support).2
    fun j _ => h2 (f.coeff j) (by rw [← Algebra.adjoin_eq_span]; exact (f.coeff j).2))).exists
  refine ⟨N, fun j => f.coeff j, fun j => ?_, fun k => leadingCoeff_ne_zero.2 w085608
    (Subtype.ext (k ⟨_, n1⟩)), ?_⟩
  · by_cases k : (j : ℕ) ∈ f.support
    · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (w570428 j k)
      exact ⟨fun i => c i, fun i => (c i).2, hc⟩
    · exact ⟨0, fun _ => P.zero_mem, by simp [notMem_support_iff.1 k]⟩
  · rwa [aeval_eq_sum_range' n1, Finset.sum_range] at f1

end w823596.w439952
