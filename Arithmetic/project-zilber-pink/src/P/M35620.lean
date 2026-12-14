module

public import P.M58920
public import Mathlib.NumberTheory.EulerProduct.ExpLog
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

@[expose] public section

namespace w883580

open Filter Ideal NumberField UniqueFactorizationMonoid

variable (K : Type*) [Field K] [NumberField K]

theorem w220857 : Countable (𝓞 K) :=
  (Module.Free.chooseBasis ℤ (𝓞 K)).equivFun.toEquiv.injective.countable

theorem w451887 : Countable (Ideal (𝓞 K)) := by
  have := w220857 K
  refine Function.Surjective.countable
    (f := fun s : Finset (𝓞 K) ↦ Ideal.span (s : Set (𝓞 K))) fun I ↦ ?_
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : I.FG)
  exact ⟨s, hs⟩

noncomputable def w649400 : Ideal (𝓞 K) → ℕ :=
  (@exists_injective_nat _ (w451887 K)).choose

theorem w163145 : Function.Injective (w649400 K) :=
  (@exists_injective_nat _ (w451887 K)).choose_spec

noncomputable def w456063 (I : Ideal (𝓞 K)) : ℕ :=
  Nat.nth Nat.Prime (w649400 K I)

theorem w283466 : Function.Injective (w456063 K) :=
  (Nat.nth_injective Nat.infinite_setOfPred_prime).comp (w163145 K)

theorem w695509 (I : Ideal (𝓞 K)) : (w456063 K I).Prime :=
  Nat.prime_nth_prime _

noncomputable def w071291 (I : Ideal (𝓞 K)) : ℕ :=
  ((normalizedFactors I).map (w456063 K)).prod

omit [NumberField K] in
theorem w361813 {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) : I ≠ 0 := by
  rwa [Ideal.zero_eq_bot]

theorem w980569 {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (w513829 : J ≠ ⊥) :
    w071291 K (I * J) = w071291 K I * w071291 K J := by
  simp [w071291, normalizedFactors_mul (w361813 K hI) (w361813 K w513829)]

theorem w094680 {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h0 : P ≠ ⊥) :
    w071291 K P = w456063 K P := by
  simp [w071291, normalizedFactors_irreducible (Ideal.prime_of_isPrime h0 hP).irreducible]

theorem w909069 : w071291 K ⊤ = 1 := by
  simp [w071291, ← Ideal.one_eq_top, normalizedFactors_one]

theorem w105820 (I : Ideal (𝓞 K)) :
    normalizedFactors (w071291 K I) = (normalizedFactors I).map (w456063 K) :=
  normalizedFactors_prod_of_prime fun p hp ↦ by
    obtain ⟨P, -, rfl⟩ := Multiset.mem_map.1 hp
    exact (w695509 K P).prime

theorem w806270 : Function.Injective
    (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ w071291 K I.1) := by
  intro I J h
  have h1 := congrArg normalizedFactors h
  simp only [w105820] at h1
  have h2 := Multiset.map_injective (w283466 K) h1
  refine Subtype.ext ?_
  rw [← associated_iff_eq.mp (prod_normalizedFactors (w361813 K I.2)),
    ← associated_iff_eq.mp (prod_normalizedFactors (w361813 K J.2)), h2]

open scoped Classical in
noncomputable def w894430 (w : ℂ) (p : ℕ) : ℂ :=
  if h : ∃ P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, w456063 K P.1 = p then
    (absNorm h.choose.1 : ℂ) ^ (-w)
  else 0

theorem w036288 (w : ℂ) (P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}) :
    w894430 K w (w456063 K P.1) = (absNorm P.1 : ℂ) ^ (-w) := by
  have h : ∃ Q : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, w456063 K Q.1 = w456063 K P.1 :=
    ⟨P, rfl⟩
  rw [w894430, dite_eq_left_of_eq_true (eq_true h), w283466 K h.choose_spec]

theorem w156455 {w : ℂ} {p : ℕ} (h : w894430 K w p ≠ 0) :
    ∃ P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, w456063 K P.1 = p := by
  by_contra hn
  exact h (by rw [w894430, dite_eq_right_of_eq_false (eq_false hn)])

noncomputable def w546589 (w : ℂ) : ℕ →*₀ ℂ where
  toFun n := if n = 0 then 0 else n.factorization.prod fun p k ↦ w894430 K w p ^ k
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    simp only [mul_eq_zero, hm, hn, or_self, ↓reduceIte, Nat.factorization_mul hm hn]
    exact Finsupp.prod_add_index' (fun _ ↦ pow_zero _) fun _ _ _ ↦ pow_add _ _ _

theorem w659244 (w : ℂ) {p : ℕ} (hp : p.Prime) :
    w546589 K w p = w894430 K w p := by
  simp [w546589, hp.ne_zero, hp.factorization]

noncomputable def w370617 (w : ℂ) : Ideal (𝓞 K) →* ℂ where
  toFun I := (absNorm I : ℂ) ^ (-w)
  map_one' := by simp
  map_mul' I J := by simp [map_mul, Complex.natCast_mul_natCast_cpow]

theorem w073600 (w : ℂ) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    w546589 K w (w071291 K I) = (absNorm I : ℂ) ^ (-w) := by
  have h1 : (absNorm I : ℂ) ^ (-w) = w370617 K w I := rfl
  conv_rhs => rw [h1, ← associated_iff_eq.mp (prod_normalizedFactors (w361813 K hI))]
  rw [w071291, map_multiset_prod, map_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun P hP ↦ ?_
  have hp := prime_of_normalized_factor P hP
  have h0 : P ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact hp.ne_zero
  simp only [Function.comp_apply]
  rw [w659244 K w (w695509 K P),
    w036288 K w ⟨P, Ideal.isPrime_of_prime hp, h0⟩]
  rfl

theorem w360962 (w : ℂ) (n : ℕ) (hn : w546589 K w n ≠ 0) :
    ∃ I : {I : Ideal (𝓞 K) // I ≠ ⊥}, w071291 K I.1 = n := by
  induction n using Nat.recOnMul with
  | zero => exact absurd (map_zero _) hn
  | one => exact ⟨⟨⊤, top_ne_bot⟩, w909069 K⟩
  | prime p hp =>
    obtain ⟨P, hP⟩ := w156455 K (w659244 K w hp ▸ hn)
    exact ⟨⟨P.1, P.2.2⟩, (w094680 K P.2.1 P.2.2).trans hP⟩
  | mul a b ha hb =>
    rw [map_mul, mul_ne_zero_iff] at hn
    obtain ⟨I, hI⟩ := ha hn.1
    obtain ⟨J, w513829⟩ := hb hn.2
    refine ⟨⟨I.1 * J.1, fun h ↦ ?_⟩, ?_⟩
    · rcases Ideal.mul_eq_bot.mp h with h | h
      exacts [I.2 h, J.2 h]
    · rw [w980569 K I.2 J.2, hI, w513829]

theorem w391236 (w : ℂ) (n : ℕ)
    (hn : n ∉ Set.range fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ w071291 K I.1) :
    w546589 K w n = 0 := by
  by_contra h
  obtain ⟨I, hI⟩ := w360962 K w n h
  exact hn ⟨I, hI⟩

theorem w040883 {w : ℂ} (hw : 1 < w.re) :
    Summable fun n ↦ ‖w546589 K w n‖ := by
  rw [← (w806270 K).summable_iff fun n hn ↦ by
    rw [w391236 K w n hn, norm_zero]]
  refine (w366413 K hw).congr fun I ↦ ?_
  simp only [Function.comp_apply, w073600 K w I.2]
  rw [Complex.norm_natCast_cpow_of_pos (w657468 K I), Complex.neg_re]

theorem w269964 (w : ℂ) :
    ∑' n, w546589 K w n = ∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥}, (absNorm I.1 : ℂ) ^ (-w) := by
  rw [← (w806270 K).tsum_eq (f := fun n ↦ w546589 K w n) fun n hn ↦ by
    by_contra h
    exact hn (w391236 K w n h)]
  exact tsum_congr fun I ↦ w073600 K w I.2

theorem w836755 (w : ℂ) :
    ∑' p : Nat.Primes, -Complex.log (1 - w546589 K w p) =
      ∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥},
        -Complex.log (1 - (absNorm P.1 : ℂ) ^ (-w)) := by
  have hg : Function.Injective fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦
      (⟨w456063 K P.1, w695509 K P.1⟩ : Nat.Primes) := fun P Q h ↦
    Subtype.ext (w283466 K (congrArg Subtype.val h))
  refine Eq.trans (hg.tsum_eq (f := fun p : Nat.Primes ↦ -Complex.log (1 - w546589 K w p))
    fun p hp ↦ ?_).symm ?_
  rotate_left
  · refine tsum_congr fun P ↦ ?_
    simp only
    rw [w659244 K w (w695509 K P.1), w036288]
  · have h1 : w894430 K w p ≠ 0 := by
      intro h
      apply hp
      simp only
      rw [w659244 K w p.2, h, sub_zero, Complex.log_one, neg_zero]
    obtain ⟨P, hP⟩ := w156455 K h1
    exact ⟨P, Subtype.ext hP⟩

theorem w346645 {w : ℂ} (hw : 1 < w.re) :
    Complex.exp (∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥},
      -Complex.log (1 - (absNorm P.1 : ℂ) ^ (-w))) = dedekindZeta K w := by
  rw [← w836755 K w,
    EulerProduct.exp_tsum_primes_log_eq_tsum (w040883 K hw), w269964 K w,
    w171681 K hw]

end w883580
