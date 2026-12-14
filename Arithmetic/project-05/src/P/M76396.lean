module
public import P.M43053

@[expose] public section

open scoped BigOperators
noncomputable section

namespace w439130.w966260.w249689.w817670

variable {φ : Type} (cls : Nat.Primes → φ) (a : φ → ℤ) (b : ℤ) (f : φ)

theorem w796135 (x : ℤ) : 0 ≤ v023688 x := Real.log_nonneg (le_max_left _ _)

theorem w089074 {x y : ℤ} (h : |x| ≤ |y|) : v023688 x ≤ v023688 y := by
  unfold v023688
  apply Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
  apply max_le_max le_rfl
  rw [← Int.cast_abs, ← Int.cast_abs]
  exact_mod_cast h

theorem w291279 (x y : ℤ) : v023688 (x * y) ≤ v023688 x + v023688 y := by
  unfold v023688
  have h1 : (1 : ℝ) ≤ max 1 |(x : ℝ)| := le_max_left _ _
  have h2 : (1 : ℝ) ≤ max 1 |(y : ℝ)| := le_max_left _ _
  rw [← Real.log_mul (by linarith) (by linarith)]
  apply Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le h1 h2)
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by linarith))

theorem w154764 {n : ℕ} (hn : 1 ≤ n) : v023688 (n : ℤ) = Real.log n := by
  unfold v023688
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Int.cast_natCast, abs_of_nonneg (by positivity), max_eq_right h]

theorem w093458 {x y : ℤ} (h : x ∣ y) (hy : y ≠ 0) : |x| ≤ |y| :=
  Int.le_of_dvd (abs_pos.mpr hy) ((abs_dvd_abs _ _).mpr h)

theorem w302645 {n : ℕ} (hn : n ≠ 0) :
    (Function.support fun q : Nat.Primes => (n.factorization q : ℝ) * Real.log (q : ℕ)).Finite ∧
      ∑ᶠ q : Nat.Primes, (n.factorization q : ℝ) * Real.log (q : ℕ) = Real.log n := by
  have hs : (Function.support fun q : Nat.Primes => (n.factorization q : ℝ) * Real.log (q : ℕ)) ⊆
      ↑(n.primeFactors.preimage (fun q : Nat.Primes => (q : ℕ)) (Function.Injective.injOn (f := fun q : Nat.Primes => (q : ℕ)) fun _ _ h => Subtype.ext h)) := by
    intro q hq
    rw [Finset.mem_coe]
    refine Finset.mem_preimage.mpr ?_
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    intro h0
    apply hq
    simp [h0]
  refine ⟨(Finset.finite_toSet _).subset hs, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hs]
  refine (Finset.sum_preimage (fun q : Nat.Primes => (q : ℕ)) n.primeFactors _
    (fun p : ℕ => (n.factorization p : ℝ) * Real.log p)
    fun p hp hr => (hr ⟨⟨p, Nat.prime_of_mem_primeFactors hp⟩, rfl⟩).elim).trans ?_
  rw [Real.log_nat_eq_sum_factorization n, Finsupp.sum, Nat.support_factorization]

def w435420 (m : ℤ) (n : ℕ) : ℤ := Int.gcdA m n % n

def w525668 (m : ℤ) (n : ℕ) : ℤ := Int.gcdB m n + Int.gcdA m n / n * m

theorem w698141 {m : ℤ} {n : ℕ} (hm : m ≠ 0) (hn : 0 < n) (h : IsCoprime m n) :
    w435420 m n * m + w525668 m n * n = 1 ∧ 0 ≤ w435420 m n ∧ w435420 m n < n ∧
      |w525668 m n| ≤ |m| := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have h1 : (1 : ℤ) = m * Int.gcdA m n + n * Int.gcdB m n := by
    rw [← Int.gcd_eq_gcd_ab, Int.isCoprime_iff_gcd_eq_one.mp h, Nat.cast_one]
  have h2 : Int.gcdA m n % n + n * (Int.gcdA m n / n) = Int.gcdA m n := by
    first
      | exact Int.emod_add_mul_ediv _ _
      | exact Int.w765909 _ _
      | (rw [Int.emod_def]; ring)
  have w308160 : 0 ≤ w435420 m n := Int.emod_nonneg _ hn'.ne'
  have w239942 : w435420 m n < n := Int.emod_lt_of_pos _ hn'
  have hsum : w435420 m n * m + w525668 m n * n = 1 := by
    unfold w435420 w525668
    linear_combination m * h2 - h1
  refine ⟨hsum, w308160, w239942, ?_⟩
  have hM : 1 ≤ |m| := Int.one_le_abs hm
  have hm1 := le_abs_self m
  have w304552 := neg_abs_le m
  have p1 : 0 ≤ w435420 m n * (|m| + m) := mul_nonneg w308160 (by linarith)
  have p2 : 0 ≤ w435420 m n * (|m| - m) := mul_nonneg w308160 (by linarith)
  have w042049 : 0 ≤ ((n : ℤ) - 1 - w435420 m n) * |m| := mul_nonneg (by linarith) (by linarith)
  rw [abs_le]
  constructor
  · by_contra hc
    push_neg at hc
    have w182631 : 0 ≤ (-|m| - 1 - w525668 m n) * (n : ℤ) := mul_nonneg (by linarith) hn'.le
    nlinarith
  · by_contra hc
    push_neg at hc
    have w182631 : 0 ≤ (w525668 m n - |m| - 1) * (n : ℤ) := mul_nonneg (by linarith) hn'.le
    nlinarith

open Classical in
def w124946 : ℕ →₀ ℕ :=
  ((a f).natAbs.factorization - b.natAbs.factorization).filter fun p => ∃ h : p.Prime, cls ⟨p, h⟩ = f

def v804236 : ℕ := (w124946 cls a b f).prod (· ^ ·)

def w810337 : ℤ := a f / (v804236 cls a b f : ℤ)

def v927822 : ℕ := Int.gcd (w810337 cls a b f) b

def w136368 : ℤ := w810337 cls a b f / (v927822 cls a b f : ℤ)

def v198511 : ℤ := b / (v927822 cls a b f : ℤ)

variable {cls a b f}

theorem w538514 {p : ℕ} (hp : p ∈ (w124946 cls a b f).support) :
    ∃ h : p.Prime, cls ⟨p, h⟩ = f := by
  classical
  unfold w124946 at hp
  rw [Finsupp.support_filter, Finset.mem_filter] at hp
  exact hp.2

variable (cls a b f)

theorem w817855 : (v804236 cls a b f).factorization = w124946 cls a b f :=
  Nat.prod_pow_factorization_eq_self fun _ hp => (w538514 hp).1

theorem w343682 : 0 < v804236 cls a b f := by
  unfold v804236 Finsupp.prod
  exact Finset.prod_pos fun p hp => pow_pos (w538514 hp).1.pos _

theorem w431353 (q : Nat.Primes) :
    w124946 cls a b (cls q) q = (a (cls q)).natAbs.factorization q - b.natAbs.factorization q := by
  unfold w124946
  rw [Finsupp.filter_apply, if_pos ⟨q.prop, rfl⟩, Finsupp.tsub_apply]

variable {cls a b f}

theorem w722435 (ha : a f ≠ 0) : v804236 cls a b f ∣ (a f).natAbs := by
  refine (Nat.factorization_le_iff_dvd (w343682 cls a b f).ne' (Int.natAbs_ne_zero.mpr ha)).mp ?_
  rw [w817855, Finsupp.le_def]
  intro p
  unfold w124946
  rw [Finsupp.filter_apply]
  split_ifs
  · rw [Finsupp.tsub_apply]
    exact Nat.sub_le _ _
  · exact Nat.zero_le _

theorem w847517 {p : ℕ} (hp : p.Prime) (h : p ∣ v804236 cls a b f) :
    cls ⟨p, hp⟩ = f ∧ b.natAbs.factorization p < (a f).natAbs.factorization p ∧
      (v804236 cls a b f).factorization p = (a f).natAbs.factorization p - b.natAbs.factorization p := by
  have h1 := hp.factorization_pos_of_dvd (w343682 cls a b f).ne' h
  rw [w817855] at h1 ⊢
  obtain ⟨_, hc⟩ := w538514 (Finsupp.mem_support_iff.mpr h1.ne')
  unfold w124946 at h1 ⊢
  rw [Finsupp.filter_apply, if_pos ⟨hp, hc⟩, Finsupp.tsub_apply] at h1 ⊢
  exact ⟨hc, by omega, rfl⟩

theorem spec (d : φ → ℤ) (hb : b ≠ 0) (ha : a f ≠ 0) (w641150 : d f ≠ 0)
    (hd : ∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) :
    0 < (v804236 cls a b f : ℤ) ∧
      w136368 cls a b f * v804236 cls a b f * b = v198511 cls a b f * a f ∧
      w435420 (v198511 cls a b f * d f) (v804236 cls a b f) * v198511 cls a b f * d f +
          w525668 (v198511 cls a b f * d f) (v804236 cls a b f) * v804236 cls a b f = 1 ∧
      v023688 (v804236 cls a b f) ≤ v023688 (a f) ∧ v023688 (w136368 cls a b f) ≤ v023688 (a f) ∧
      v023688 (v198511 cls a b f) ≤ v023688 b ∧
      v023688 (w435420 (v198511 cls a b f * d f) (v804236 cls a b f)) ≤ v023688 (a f) ∧
      v023688 (w525668 (v198511 cls a b f * d f) (v804236 cls a b f)) ≤ v023688 b + v023688 (d f) + 1 := by
  have hu := w343682 cls a b f
  have hu' : (0 : ℤ) < v804236 cls a b f := by exact_mod_cast hu
  have w747839 : (v804236 cls a b f : ℤ) ∣ a f := Int.ofNat_dvd_left.mpr (w722435 ha)
  have w473490 : w810337 cls a b f * v804236 cls a b f = a f := Int.ediv_mul_cancel w747839
  have hg : 0 < v927822 cls a b f := Int.gcd_pos_of_ne_zero_right _ hb
  have hg' : ((v927822 cls a b f : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hA : w136368 cls a b f * v927822 cls a b f = w810337 cls a b f :=
    Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have hB : v198511 cls a b f * v927822 cls a b f = b := Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)
  have w628386 : w810337 cls a b f ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at w473490
    exact ha w473490.symm
  have hB0 : v198511 cls a b f ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at hB
    exact hb hB.symm
  have heq : w136368 cls a b f * v804236 cls a b f * b = v198511 cls a b f * a f := by
    apply mul_right_cancel₀ hg'
    linear_combination ((v804236 cls a b f : ℤ) * b) * hA - a f * hB + b * w473490
  have hcop : IsCoprime (v198511 cls a b f * d f) (v804236 cls a b f : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
    refine Nat.Coprime.symm (Nat.coprime_of_dvd fun p hp hpu w527694 => ?_)
    obtain ⟨hc, hlt, w998640⟩ := w847517 hp hpu
    rw [Int.natAbs_mul] at w527694
    rcases (Nat.Prime.dvd_mul hp).mp w527694 with w386718 | hpd
    ·
      have e1 := congrArg (fun F => F p) (Nat.factorization_mul (Int.natAbs_ne_zero.mpr w628386)
        (w343682 cls a b f).ne')
      have e2 := congrArg (fun F => F p) (Nat.factorization_mul (Int.natAbs_ne_zero.mpr hB0)
        hg.ne')
      have w694113 := congrArg (fun F => F p) (Nat.factorization_gcd (Int.natAbs_ne_zero.mpr w628386)
        (Int.natAbs_ne_zero.mpr hb))
      have w750896 : (w810337 cls a b f).natAbs * v804236 cls a b f = (a f).natAbs := by
        rw [← w473490, Int.natAbs_mul, Int.natAbs_natCast]
      have w109975 : (v198511 cls a b f).natAbs * v927822 cls a b f = b.natAbs := by
        have h := congrArg Int.natAbs hB
        rwa [Int.natAbs_mul, Int.natAbs_natCast] at h
      have hgn : v927822 cls a b f = Nat.gcd (w810337 cls a b f).natAbs b.natAbs := rfl
      simp only [Finsupp.add_apply, Finsupp.inf_apply] at e1 e2 w694113
      rw [w750896] at e1
      rw [w109975] at e2
      rw [← hgn] at w694113
      have w033666 := hp.factorization_pos_of_dvd (Int.natAbs_ne_zero.mpr hB0) w386718
      have w574061 : min ((w810337 cls a b f).natAbs.factorization p) (b.natAbs.factorization p) =
          (v927822 cls a b f).factorization p := w694113.symm
      omega
    · exact hd ⟨p, hp⟩ (by rw [hc]; exact Int.ofNat_dvd_left.mpr hpd)
  obtain ⟨hbz, w308160, w239942, w952903⟩ := w698141 (mul_ne_zero hB0 w641150) hu hcop
  have hua : |(v804236 cls a b f : ℤ)| ≤ |a f| := w093458 w747839 ha
  rw [abs_of_pos hu'] at hua
  refine ⟨hu', heq, by linear_combination hbz, w089074 (by rw [abs_of_pos hu']; exact hua),
    w089074 (w093458 ⟨v927822 cls a b f * v804236 cls a b f, by linear_combination -w473490 - (v804236 cls a b f : ℤ) * hA⟩ ha),
    w089074 (w093458 ⟨v927822 cls a b f, hB.symm⟩ hb),
    w089074 (by rw [abs_of_nonneg w308160]; linarith), ?_⟩
  calc v023688 (w525668 (v198511 cls a b f * d f) (v804236 cls a b f))
      ≤ v023688 (v198511 cls a b f * d f) := w089074 w952903
    _ ≤ v023688 (v198511 cls a b f) + v023688 (d f) := w291279 _ _
    _ ≤ v023688 b + v023688 (d f) + 1 := by
        have := w089074 (w093458 ⟨v927822 cls a b f, hB.symm⟩ hb)
        linarith

theorem w510239 [Fintype φ] (hb : b ≠ 0) (ha : ∀ f, a f ≠ 0) (q : Nat.Primes) :
    (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
      ∑ f, ((v804236 cls a b f).factorization q : ℝ) * Real.log (q : ℕ) := by
  haveI := Fact.mk q.prop
  have w463900 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.prop.one_lt.le)
  have w573381 : padicValRat q ((a (cls q) : ℚ) / b) =
      ((a (cls q)).natAbs.factorization q : ℤ) - (b.natAbs.factorization q : ℤ) := by
    rw [padicValRat.div (Int.cast_ne_zero.mpr (ha _)) (Int.cast_ne_zero.mpr hb), padicValRat.of_int,
      padicValRat.of_int, Nat.factorization_def _ q.prop, Nat.factorization_def _ q.prop]
    rfl
  calc (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ)
      = (((a (cls q)).natAbs.factorization q : ℝ) - (b.natAbs.factorization q : ℝ)) *
          Real.log (q : ℕ) := by rw [w573381]; push_cast; ring
    _ ≤ ((v804236 cls a b (cls q)).factorization q : ℝ) * Real.log (q : ℕ) := by
        apply mul_le_mul_of_nonneg_right _ w463900
        rw [w817855, w431353]
        rcases le_total (b.natAbs.factorization q) ((a (cls q)).natAbs.factorization q) with h | h
        · rw [Nat.cast_sub h]
        · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, sub_nonpos]
          exact_mod_cast h
    _ ≤ ∑ f, ((v804236 cls a b f).factorization q : ℝ) * Real.log (q : ℕ) :=
        Finset.single_le_sum (f := fun f => ((v804236 cls a b f).factorization q : ℝ) * Real.log (q : ℕ))
          (fun f _ => mul_nonneg (Nat.cast_nonneg _) w463900) (Finset.mem_univ _)

theorem w267764 [Fintype φ] (hb : b ≠ 0) (ha : ∀ f, a f ≠ 0) :
    ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
      ∑ f, v023688 (v804236 cls a b f : ℤ) := by
  have hfin : ∀ f, (Function.support fun q : Nat.Primes =>
      ((v804236 cls a b f).factorization q : ℝ) * Real.log (q : ℕ)).Finite :=
    fun f => (w302645 (w343682 cls a b f).ne').1
  by_cases hT : (Function.support fun q : Nat.Primes =>
      (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ)).Finite
  · have hR : (Function.support fun q : Nat.Primes =>
        ∑ f, ((v804236 cls a b f).factorization q : ℝ) * Real.log (q : ℕ)).Finite := by
      refine (Set.finite_iUnion hfin).subset fun q hq => ?_
      by_contra h
      simp only [Set.mem_iUnion, Function.mem_support, not_exists, not_not] at h
      exact hq (Finset.sum_eq_zero fun f _ => h f)
    calc _ ≤ ∑ᶠ q : Nat.Primes, ∑ f, ((v804236 cls a b f).factorization q : ℝ) * Real.log (q : ℕ) :=
          finsum_le_finsum hT hR (w510239 hb ha)
      _ = ∑ f, ∑ᶠ q : Nat.Primes, ((v804236 cls a b f).factorization q : ℝ) * Real.log (q : ℕ) :=
          finsum_sum_comm _ _ fun f _ => hfin f
      _ = ∑ f, v023688 (v804236 cls a b f : ℤ) := Finset.sum_congr rfl fun f _ => by
          rw [(w302645 (w343682 cls a b f).ne').2, w154764 (w343682 cls a b f)]
  · rw [finsum_of_infinite_support hT]
    exact Finset.sum_nonneg fun f _ => w796135 _

theorem w382463 {f f' : φ} (h : f ≠ f') :
    IsCoprime (v804236 cls a b f : ℤ) (v804236 cls a b f' : ℤ) :=
  Nat.isCoprime_iff_coprime.mpr (Nat.coprime_of_dvd fun p hp h1 h2 =>
    h ((w847517 hp h1).1.symm.trans (w847517 hp h2).1))

end w439130.w966260.w249689.w817670

open w439130.w966260.w249689.w817670 in
theorem w439130.w966260.w249689.v975481 : w439130.w966260.w249689.w710782 := by
  intro φ _ cls a d b hb w437290 hd
  refine ⟨fun f => (v804236 cls a b f : ℤ), w136368 cls a b, v198511 cls a b,
    fun f => w435420 (v198511 cls a b f * d f) (v804236 cls a b f),
    fun f => w525668 (v198511 cls a b f * d f) (v804236 cls a b f),
    fun f => spec d hb (w437290 f).1 (w437290 f).2 hd, fun f f' h => w382463 h,
    w267764 hb fun f => (w437290 f).1⟩
