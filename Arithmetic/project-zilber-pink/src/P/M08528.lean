module
public import P.M96899

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803
namespace v232698

theorem v728124 {m : ℕ} {ℓ : Nat.Primes} : ℓ ∈ v928440 m ↔ (ℓ : ℕ) ∈ m.primeFactors :=
  Finset.mem_subtype

theorem w300530 (ℓ : Nat.Primes) : v928440 ℓ = {ℓ} := by
  ext q
  rw [v728124, ℓ.2.primeFactors, Finset.mem_singleton, Finset.mem_singleton]
  exact ⟨fun e => Subtype.ext e, fun e => e ▸ rfl⟩

theorem w815776 {m : ℕ} (h : Squarefree m) : ∑ ℓ ∈ v928440 m, Real.log ℓ = Real.log m := by
  have hm : m ≠ 0 := by rintro rfl; exact not_squarefree_zero h
  refine (Finset.sum_subtype_eq_sum_filter (s := m.primeFactors) (fun p : ℕ => Real.log p)).trans ?_
  rw [Finset.filter_true_of_mem fun p hp => Nat.prime_of_mem_primeFactors hp,
    ← Real.log_prod fun p hp => Nat.cast_ne_zero.2 (Nat.pos_of_mem_primeFactors hp).ne',
    ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree h]

theorem w239379 {s : Finset ℕ} (h : ∀ P ∈ s, P.Prime) : Squarefree (∏ P ∈ s, P) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ P ∈ s, P.Prime := fun P hP => h P (Finset.mem_insert_of_mem hP)
    have hcop : a.Coprime (∏ P ∈ s, P) := Nat.Coprime.prod_right fun P hP =>
      (Nat.coprime_primes (h a (Finset.mem_insert_self a s)) (hs P hP)).2 fun e => ha (e ▸ hP)
    rw [Finset.prod_insert ha, Nat.squarefree_mul hcop]
    exact ⟨(h a (Finset.mem_insert_self a s)).prime.squarefree, ih hs⟩

variable {R : w913560} (S : v232698 R)

abbrev w191636 (u : ℕ → ℕ) (y : ℕ → S.A.M.F) : S.w703009 :=
  fun i ℓ => (S.A.pl ℓ).v885041 (((u i).factorization ℓ : ℝ≥0) • y i)

theorem w736985 {u : ℕ → ℕ} (h : (v921748.fin u).v364617 R) {x z : S.X} {y y'} (hy : S.v208099 y x.1)
    (hy' : S.v208099 y' z.1) : Tendsto (S.w506045 u (S.w191636 u y) (S.w191636 u y')) (R.U : Filter ℕ)
      (𝓝 (dist ((S.v485645 (.fin u)).ν x) ((S.v485645 (.fin u)).ν z) ^ 2)) := by
  have L := S.w797018 h
  obtain ⟨hb, hx⟩ := L.w284144 x y hy
  obtain ⟨hb', hz⟩ := L.w284144 z y' hy'
  rw [hx, hz]
  exact L.w832431 _ _ hb hb'

theorem w160291 {u : ℕ → ℕ} {i : ℕ} (h : Squarefree (u i)) (y y' : ℕ → S.A.M.F) :
    S.w506045 u (S.w191636 u y) (S.w191636 u y') i =
      (∑ ℓ ∈ v928440 (u i), Real.log ℓ * dist ((S.A.pl ℓ).v885041 (y i)) ((S.A.pl ℓ).v885041 (y' i)) ^ 2) /
        (Real.log (u i) * (S.lam i : ℝ) ^ 2) := by
  unfold w506045 w191636
  congr 1
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  have hf : (u i).factorization ℓ = 1 :=
    Nat.factorization_eq_one_of_squarefree h ℓ.2 (Nat.dvd_of_mem_primeFactors (v728124.1 hℓ))
  simp [hf]

theorem w889702 {u P : ℕ → ℕ} {i : ℕ} (h : Squarefree (u i)) (h2 : 2 ≤ u i) {y y' : ℕ → S.A.M.F}
    {w046085 : Nat.Primes} (hP : P i = w046085) (w941062 : ∀ ℓ ∈ v928440 (u i),
      dist ((S.A.pl ℓ).v885041 (y i)) ((S.A.pl ℓ).v885041 (y' i)) ≤ dist ((S.A.pl w046085).v885041 (y i)) ((S.A.pl w046085).v885041 (y' i))) :
    S.w506045 u (S.w191636 u y) (S.w191636 u y') i ≤ S.w506045 P (S.w191636 P y) (S.w191636 P y') i := by
  have hPi : Squarefree (P i) := hP ▸ w046085.2.prime.squarefree
  rw [S.w160291 h y y', S.w160291 hPi y y', hP, w300530, Finset.sum_singleton]
  have hl : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast h2)
  have hl₀ : 0 < Real.log (w046085 : ℕ) := Real.log_pos (by exact_mod_cast w046085.2.one_lt)
  have hsum : ∑ ℓ ∈ v928440 (u i), Real.log ℓ * dist ((S.A.pl ℓ).v885041 (y i)) ((S.A.pl ℓ).v885041 (y' i)) ^ 2 ≤
      Real.log (u i) * dist ((S.A.pl w046085).v885041 (y i)) ((S.A.pl w046085).v885041 (y' i)) ^ 2 := by
    rw [← w815776 h, Finset.sum_mul]
    exact Finset.sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ dist_nonneg (w941062 ℓ hℓ) 2) (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
  calc _ ≤ Real.log (u i) * dist ((S.A.pl w046085).v885041 (y i)) ((S.A.pl w046085).v885041 (y' i)) ^ 2 /
        (Real.log (u i) * (S.lam i : ℝ) ^ 2) := div_le_div_of_nonneg_right hsum (mul_nonneg hl.le (sq_nonneg _))
    _ = _ := by rw [mul_div_mul_left _ _ hl.ne', mul_div_mul_left _ _ hl₀.ne']

theorem w453101 {u : ℕ → ℕ} (h : (v921748.fin u).v364617 R) {ℓ : ℕ → Nat.Primes}
    (hℓ : ∀ᶠ i in (R.U : Filter ℕ), ℓ i ∈ v928440 (u i)) : (v921748.fin fun i => (ℓ i : ℕ)).v364617 R := by
  obtain ⟨h2, ⟨C, hC⟩, -⟩ := h
  refine ⟨Filter.Eventually.of_forall fun i => (ℓ i).2.two_le, ⟨C, ?_⟩, fun v w573381 => v921748.noConfusion w573381⟩
  filter_upwards [hC, hℓ, h2] with i hi hl h2i
  have hu : (u i : ℕ) ≠ 0 := by change 2 ≤ u i at h2i; omega
  have hle : (ℓ i : ℕ) ≤ u i :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hu) (Nat.dvd_of_mem_primeFactors (v728124.1 hl))
  change |(((u i : ℕ) : ℤ) : ℝ)| ≤ _ at hi
  change |((((ℓ i : ℕ)) : ℤ) : ℝ)| ≤ _
  rw [Int.cast_natCast, Nat.abs_cast] at hi ⊢
  exact le_trans (by exact_mod_cast hle) hi

theorem w124151 {u : ℕ → ℕ} (h : (v921748.fin u).v364617 R) (sq : ∀ i, Squarefree (u i)) (x z : S.X) :
    ∃ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ (u i).primeFactors) ∧
      dist ((S.v485645 (.fin u)).ν x) ((S.v485645 (.fin u)).ν z) ≤
        dist ((S.v485645 (.fin P)).ν x) ((S.v485645 (.fin P)).ν z) := by
  have key : ∀ i, ∃ w046085 : Nat.Primes, (v928440 (u i)).Nonempty → w046085 ∈ v928440 (u i) ∧ ∀ ℓ ∈ v928440 (u i),
      dist ((S.A.pl ℓ).v885041 (S.rep x i)) ((S.A.pl ℓ).v885041 (S.rep z i)) ≤
        dist ((S.A.pl w046085).v885041 (S.rep x i)) ((S.A.pl w046085).v885041 (S.rep z i)) := by
    intro i
    by_cases hs : (v928440 (u i)).Nonempty
    · obtain ⟨w046085, hm, hmax⟩ := Finset.exists_max_image _
        (fun ℓ : Nat.Primes => dist ((S.A.pl ℓ).v885041 (S.rep x i)) ((S.A.pl ℓ).v885041 (S.rep z i))) hs
      exact ⟨w046085, fun _ => ⟨hm, hmax⟩⟩
    · exact ⟨⟨2, Nat.prime_two⟩, fun h' => absurd h' hs⟩
  choose ℓ hℓ using key
  have h2 : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i := h.1
  have w713276 : ∀ᶠ i in (R.U : Filter ℕ), (v928440 (u i)).Nonempty := h2.mono fun i hi =>
    ⟨⟨(u i).minFac, Nat.minFac_prime (by omega)⟩,
      v728124.2 (Nat.mem_primeFactors.2 ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩)⟩
  have hmem : ∀ᶠ i in (R.U : Filter ℕ), ℓ i ∈ v928440 (u i) := w713276.mono fun i hi => (hℓ i hi).1
  refine ⟨fun i => ℓ i, hmem.mono fun i hi => v728124.1 hi, ?_⟩
  have hle := le_of_tendsto_of_tendsto (S.w736985 h (S.w851747 x) (S.w851747 z))
    (S.w736985 (w453101 h hmem) (S.w851747 x) (S.w851747 z)) (by
      filter_upwards [h2, w713276] with i hi hn
      exact S.w889702 (sq i) hi rfl (hℓ i hn).2)
  exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 hle

end v232698
end w357961.w075803
