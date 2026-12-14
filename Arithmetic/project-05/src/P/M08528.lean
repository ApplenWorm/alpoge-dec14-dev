module

public import P.M96899

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803
namespace v232698

theorem v728124 {m : ℕ} {ℓ : Nat.Primes} : ℓ ∈ v928440 m ↔ (ℓ : ℕ) ∈ m.primeFactors := Finset.mem_subtype

theorem w300530 (ℓ : Nat.Primes) : v928440 ℓ = {ℓ} := by
  ext w336998
  rw [v728124, ℓ.2.primeFactors, Finset.mem_singleton, Finset.mem_singleton]
  exact Subtype.ext_iff.symm

theorem w815776 {m : ℕ} (h : Squarefree m) : ∑ ℓ ∈ v928440 m, Real.log ℓ = Real.log m := by
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p) (p := Nat.Prime)
    fun p hp => Nat.prime_of_mem_primeFactors hp
  refine e.trans ?_
  rw [← Real.log_prod fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero, ← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree h]

theorem w239379 {s : Finset ℕ} (h : ∀ P ∈ s, P.Prime) : Squarefree (∏ P ∈ s, P) :=
  Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq ne => Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (h p hp) (h q hq)).2 ne))
    fun p hp => (h p hp).squarefree

variable {R : w913560} (S : v232698 R)

abbrev w191636 (u : ℕ → ℕ) (y : ℕ → S.A.M.F) : S.w703009 :=
  fun i ℓ => (S.A.pl ℓ).v885041 (((u i).factorization ℓ : ℝ≥0) • y i)

theorem w736985 {u : ℕ → ℕ} (h : (v921748.fin u).v364617 R) {x z : S.X} {y y'} (hy : S.v208099 y x.1)
    (hy' : S.v208099 y' z.1) : Tendsto (S.w506045 u (S.w191636 u y) (S.w191636 u y')) (R.U : Filter ℕ)
      (𝓝 (dist ((S.v485645 (.fin u)).ν x) ((S.v485645 (.fin u)).ν z) ^ 2)) := by
  obtain ⟨b, e⟩ := (S.w797018 h).w284144 x y hy
  obtain ⟨b', e'⟩ := (S.w797018 h).w284144 z y' hy'
  rw [e, e']
  exact (S.w797018 h).w832431 _ _ b b'

theorem w160291 {u : ℕ → ℕ} {i : ℕ} (h : Squarefree (u i)) (y y' : ℕ → S.A.M.F) :
    S.w506045 u (S.w191636 u y) (S.w191636 u y') i =
      (∑ ℓ ∈ v928440 (u i), Real.log ℓ * dist ((S.A.pl ℓ).v885041 (y i)) ((S.A.pl ℓ).v885041 (y' i)) ^ 2) /
        (Real.log (u i) * (S.lam i : ℝ) ^ 2) := by
  rw [w506045]
  congr 1
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  simp only [w191636, Nat.factorization_eq_one_of_squarefree h ℓ.2 (Nat.dvd_of_mem_primeFactors (v728124.1 hℓ)),
    Nat.cast_one, div_one, one_smul]

theorem w889702 {u P : ℕ → ℕ} {i : ℕ} (h : Squarefree (u i)) (h2 : 2 ≤ u i) {y y' : ℕ → S.A.M.F}
    {w046085 : Nat.Primes} (hP : P i = w046085) (w941062 : ∀ ℓ ∈ v928440 (u i),
      dist ((S.A.pl ℓ).v885041 (y i)) ((S.A.pl ℓ).v885041 (y' i)) ≤ dist ((S.A.pl w046085).v885041 (y i)) ((S.A.pl w046085).v885041 (y' i))) :
    S.w506045 u (S.w191636 u y) (S.w191636 u y') i ≤ S.w506045 P (S.w191636 P y) (S.w191636 P y') i := by
  have hu : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast h2)
  have hℓ : 0 < Real.log w046085 := Real.log_pos (by exact_mod_cast w046085.2.one_lt)
  rw [S.w160291 h, S.w160291 (hP ▸ w046085.2.squarefree), hP, w300530, Finset.sum_singleton,
    mul_div_mul_left _ _ hℓ.ne', ← mul_div_mul_left _ ((S.lam i : ℝ) ^ 2) hu.ne']
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← w815776 h, Finset.sum_mul]
  exact Finset.sum_le_sum fun ℓ hℓ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (w941062 ℓ hℓ) 2) (Real.log_natCast_nonneg _)

theorem w453101 {u : ℕ → ℕ} (h : (v921748.fin u).v364617 R) {ℓ : ℕ → Nat.Primes}
    (hℓ : ∀ᶠ i in (R.U : Filter ℕ), ℓ i ∈ v928440 (u i)) : (v921748.fin fun i => (ℓ i : ℕ)).v364617 R := by
  obtain ⟨-, ⟨C, hC⟩, -⟩ := h
  refine ⟨.of_forall fun i => (ℓ i).2.two_le, ⟨C, ?_⟩, fun _ e => by cases e⟩
  filter_upwards [hC, hℓ] with i hi mem
  refine le_trans ?_ hi
  simp only [v921748.u, w220534, Int.cast_natCast, Nat.abs_cast, Nat.cast_le]
  exact Nat.le_of_mem_primeFactors (v728124.1 mem)

theorem w124151 {u : ℕ → ℕ} (h : (v921748.fin u).v364617 R) (sq : ∀ i, Squarefree (u i)) (x z : S.X) :
    ∃ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ (u i).primeFactors) ∧
      dist ((S.v485645 (.fin u)).ν x) ((S.v485645 (.fin u)).ν z) ≤
        dist ((S.v485645 (.fin P)).ν x) ((S.v485645 (.fin P)).ν z) := by
  have pick : ∀ i, ∃ w046085 : Nat.Primes, 2 ≤ u i → w046085 ∈ v928440 (u i) ∧ ∀ ℓ ∈ v928440 (u i),
      dist ((S.A.pl ℓ).v885041 (S.rep x i)) ((S.A.pl ℓ).v885041 (S.rep z i)) ≤
        dist ((S.A.pl w046085).v885041 (S.rep x i)) ((S.A.pl w046085).v885041 (S.rep z i)) := fun i => by
    by_cases h2 : 2 ≤ u i
    · obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.2 h2
      obtain ⟨w046085, h₀⟩ := (v928440 (u i)).exists_max_image
        (fun ℓ => dist ((S.A.pl ℓ).v885041 (S.rep x i)) ((S.A.pl ℓ).v885041 (S.rep z i)))
        ⟨⟨p, Nat.prime_of_mem_primeFactors hp⟩, v728124.2 hp⟩
      exact ⟨w046085, fun _ => h₀⟩
    · exact ⟨⟨2, Nat.prime_two⟩, fun h => absurd h h2⟩
  choose ℓ hℓ using pick
  have mem : ∀ᶠ i in (R.U : Filter ℕ), ℓ i ∈ v928440 (u i) := h.1.mono fun i hi => (hℓ i hi).1
  refine ⟨fun i => ℓ i, mem.mono fun i hi => v728124.1 hi, ?_⟩
  refine (sq_le_sq₀ dist_nonneg dist_nonneg).1 (le_of_tendsto_of_tendsto
    (S.w736985 h (S.w851747 x) (S.w851747 z))
    (S.w736985 (w453101 h mem) (S.w851747 x) (S.w851747 z)) ?_)
  exact h.1.mono fun i hi => S.w889702 (sq i) hi rfl (hℓ i hi).2

end v232698
end w357961.w075803
