module
public import P.M93393

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.w738162

def w234090 {n : ℕ} (p : n.primeFactors) : Nat.Primes :=
  ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩

def w225059 (v : ℤ) : Finset Nat.Primes :=
  v.natAbs.primeFactors.attach.map
    ⟨w234090, fun _ _ h => Subtype.ext (congrArg Subtype.val h :)⟩

theorem w183155 {v : ℤ} (w573381 : v ≠ 0) (q : Nat.Primes) :
    q ∈ w225059 v ↔ ((q : ℕ) : ℤ) ∣ v := by
  rw [w225059, Finset.mem_map, Int.natCast_dvd]
  constructor
  · rintro ⟨p, -, rfl⟩
    exact Nat.dvd_of_mem_primeFactors p.2
  · intro h
    exact ⟨⟨q, Nat.mem_primeFactors.2 ⟨q.2, h, Int.natAbs_ne_zero.2 w573381⟩⟩,
      Finset.mem_attach _ _, rfl⟩

theorem w312821 (v : ℤ) (g : ℕ → ℝ) :
    ∑ q ∈ w225059 v, g q = ∑ n ∈ v.natAbs.primeFactors, g n := by
  rw [w225059, Finset.sum_map]
  exact Finset.sum_attach _ _

theorem w854690 {v : ℤ} (w573381 : v ≠ 0) :
    ∑ q ∈ w225059 v, (padicValInt q v : ℝ) * Real.log (q : ℕ) = v023688 v := by
  have h1 : (1 : ℝ) ≤ |(v : ℝ)| := by exact_mod_cast Int.one_le_abs w573381
  have h2 : ((v.natAbs : ℕ) : ℝ) = |(v : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have h3 : v023688 v = ∑ n ∈ v.natAbs.primeFactors, (v.natAbs.factorization n : ℝ) * Real.log n := by
    rw [v023688, max_eq_right h1, ← h2, Real.log_nat_eq_sum_factorization, Finsupp.sum,
      Nat.support_factorization]
  rw [h3, w312821 v fun n => (padicValInt n v : ℝ) * Real.log n]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Nat.factorization_def _ (Nat.prime_of_mem_primeFactors hn), padicValInt]

def w015206 {φ : Type} [DecidableEq φ] (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ)
    (w433707 : Nat.Primes → ℕ) (f : φ) : ℕ :=
  ∏ q ∈ Ps.filter (fun q => cls q = f), (q : ℕ) ^ w433707 q

variable {φ : Type} [DecidableEq φ]

theorem w736915 (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ) (w433707 : Nat.Primes → ℕ)
    (f : φ) : 0 < w015206 Ps cls w433707 f :=
  Finset.prod_pos fun q _ => pow_pos q.2.pos _

theorem w664934 (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ) (w433707 : Nat.Primes → ℕ)
    (f : φ) : Real.log (w015206 Ps cls w433707 f) =
      ∑ q ∈ Ps.filter (fun q => cls q = f), (w433707 q : ℝ) * Real.log (q : ℕ) := by
  rw [w015206, Nat.cast_prod,
    Real.log_prod fun q _ => by exact_mod_cast (pow_pos q.2.pos (w433707 q)).ne']
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Nat.cast_pow, Real.log_pow]

theorem w166744 {v : ℤ} (w573381 : v ≠ 0) (cls : Nat.Primes → φ) {w433707 : Nat.Primes → ℕ}
    (hk : ∀ q : Nat.Primes, ((q : ℕ) : ℤ) ∣ v → w433707 q ≤ 2 * padicValInt q v) (f : φ) :
    Real.log (w015206 (w225059 v) cls w433707 f) ≤ 2 * v023688 v := by
  have w463900 : ∀ q : Nat.Primes, 0 ≤ Real.log (q : ℕ) := fun q =>
    Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  rw [w664934, ← w854690 w573381, Finset.mul_sum]
  calc ∑ q ∈ (w225059 v).filter (fun q => cls q = f), (w433707 q : ℝ) * Real.log (q : ℕ)
      ≤ ∑ q ∈ (w225059 v).filter (fun q => cls q = f),
          2 * ((padicValInt q v : ℝ) * Real.log (q : ℕ)) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have h := hk q ((w183155 w573381 q).1 (Finset.mem_filter.1 hq).1)
        have h' : (w433707 q : ℝ) ≤ 2 * padicValInt q v := by exact_mod_cast h
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h' (w463900 q)
    _ ≤ ∑ q ∈ w225059 v, 2 * ((padicValInt q v : ℝ) * Real.log (q : ℕ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q _ _ =>
          mul_nonneg zero_le_two (mul_nonneg (Nat.cast_nonneg _) (w463900 q))

theorem w053985 (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ)
    (w433707 : Nat.Primes → ℕ) {q : Nat.Primes} (hq : q ∈ Ps) :
    padicValNat q (w015206 Ps cls w433707 (cls q)) = w433707 q := by
  rw [← Nat.factorization_def _ q.2, w015206,
    Nat.factorization_prod fun q' _ => (pow_pos q'.2.pos (w433707 q')).ne', Finsupp.finsetSum_apply,
    Finset.sum_eq_single q]
  · simp [Nat.factorization_pow, q.2.factorization]
  · intro q' _ w713276
    have h : (q' : ℕ) ≠ q := fun h => w713276 (Subtype.ext h)
    simp [Nat.factorization_pow, q'.2.factorization, h]
  · exact fun h => (h (Finset.mem_filter.2 ⟨hq, rfl⟩)).elim

theorem w915998 {v : ℤ} (w573381 : v ≠ 0) (cls : Nat.Primes → φ) {w433707 : Nat.Primes → ℕ}
    (hk : ∀ q : Nat.Primes, ((q : ℕ) : ℤ) ∣ v → w433707 q ≤ 2 * padicValInt q v) :
    (∀ q, q ∈ w225059 v ↔ ((q : ℕ) : ℤ) ∣ v) ∧
    ∑ q ∈ w225059 v, (padicValInt q v : ℝ) * Real.log (q : ℕ) = v023688 v ∧
    (∀ f, 0 < w015206 (w225059 v) cls w433707 f ∧
      Real.log (w015206 (w225059 v) cls w433707 f) ≤ 2 * v023688 v) ∧
    ∀ q ∈ w225059 v,
      padicValNat q (w015206 (w225059 v) cls w433707 (cls q)) = w433707 q :=
  ⟨w183155 w573381, w854690 w573381,
    fun f => ⟨w736915 _ cls w433707 f, w166744 w573381 cls hk f⟩,
    fun _ hq => w053985 _ cls w433707 hq⟩

theorem w036980 : w784899 := fun _ _ _ cls _ w573381 hk =>
  ⟨_, _, w915998 w573381 cls hk⟩

end w439130.w966260.w738162
