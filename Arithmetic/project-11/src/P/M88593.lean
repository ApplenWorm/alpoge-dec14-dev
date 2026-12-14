import P.M56484

namespace w403962

open w439130 (v023688)

private theorem w796135 (x : ℤ) : 0 ≤ v023688 x := Real.log_nonneg (le_max_left _ _)

private theorem w089074 {x y : ℤ} (h : |x| ≤ |y|) : v023688 x ≤ v023688 y := by
  unfold w439130.v023688
  exact Real.log_le_log (by positivity) (max_le_max le_rfl (by exact_mod_cast h))

private theorem w291279 (x y : ℤ) : v023688 (x * y) ≤ v023688 x + v023688 y := by
  unfold w439130.v023688
  rw [← Real.log_mul (by positivity) (by positivity)]
  gcongr
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity))

private theorem w154764 {n : ℕ} (hn : 1 ≤ n) : v023688 (n : ℤ) = Real.log n := by
  unfold w439130.v023688
  rw [Int.cast_natCast, abs_of_nonneg (by positivity), max_eq_right (by exact_mod_cast hn)]

private theorem w093458 {x y : ℤ} (h : x ∣ y) (hy : y ≠ 0) : |x| ≤ |y| :=
  Int.le_of_dvd (abs_pos.mpr hy) ((abs_dvd_abs _ _).mpr h)

private theorem w440002 {x y : ℤ} (h : x ∣ y) (hy : y ≠ 0) : v023688 x ≤ v023688 y :=
  w089074 (w093458 h hy)

private theorem w302645 (n : ℕ) :
    (Function.support fun q : Nat.Primes =>
        (n.factorization q : ℝ) * Real.log (q : ℕ)).Finite ∧
      ∑ᶠ q : Nat.Primes, (n.factorization q : ℝ) * Real.log (q : ℕ) = Real.log n := by
  have hs : (Function.support fun q : Nat.Primes => (n.factorization q : ℝ) * Real.log (q : ℕ))
      ⊆ ↑(n.primeFactors.preimage (fun q : Nat.Primes => (q : ℕ))
        Subtype.val_injective.injOn) := by
    intro q hq
    rw [Finset.mem_coe]
    refine Finset.mem_preimage.mpr ?_
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    intro h0
    exact hq (by simp [h0])
  refine ⟨(Finset.finite_toSet _).subset hs, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hs]
  refine (Finset.sum_preimage (fun q : Nat.Primes => (q : ℕ)) n.primeFactors _
    (fun p : ℕ => (n.factorization p : ℝ) * Real.log p)
    fun p hp hr => (hr ⟨⟨p, Nat.prime_of_mem_primeFactors hp⟩, rfl⟩).elim).trans ?_
  rw [Real.log_nat_eq_sum_factorization n, Finsupp.sum, Nat.support_factorization]

private def w435420 (m : ℤ) (n : ℕ) : ℤ := Int.gcdA m n % n

private def w525668 (m : ℤ) (n : ℕ) : ℤ := Int.gcdB m n + Int.gcdA m n / n * m

private theorem w698141 {m : ℤ} {n : ℕ} (hm : m ≠ 0) (hn : 0 < n) (h : IsCoprime m n) :
    w435420 m n * m + w525668 m n * n = 1 ∧ 0 ≤ w435420 m n ∧
      w435420 m n < n ∧ |w525668 m n| ≤ |m| := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have h1 : (1 : ℤ) = m * Int.gcdA m n + n * Int.gcdB m n := by
    rw [← Int.gcd_eq_gcd_ab, Int.isCoprime_iff_gcd_eq_one.mp h, Nat.cast_one]
  have h2 : Int.gcdA m n % n + n * (Int.gcdA m n / n) = Int.gcdA m n := by
    rw [Int.emod_def]
    ring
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
  · by_contra! hc
    have w182631 : 0 ≤ (-|m| - 1 - w525668 m n) * (n : ℤ) := mul_nonneg (by linarith) hn'.le
    nlinarith
  · by_contra! hc
    have w182631 : 0 ≤ (w525668 m n - |m| - 1) * (n : ℤ) := mul_nonneg (by linarith) hn'.le
    nlinarith

section w671167

variable {φ : Type} (cls : Nat.Primes → φ) (a : φ → ℤ) (b : ℤ) (f : φ)

open Classical in
private noncomputable def w877189 : ℕ →₀ ℕ :=
  ((a f).natAbs.factorization - b.natAbs.factorization).filter
    fun p => ∃ h : p.Prime, cls ⟨p, h⟩ = f

private noncomputable def w730290 : ℕ := (w877189 cls a b f).prod (· ^ ·)

private noncomputable def w609310 : ℤ := a f / (w730290 cls a b f : ℤ)

private noncomputable def w996821 : ℕ := Int.gcd (w609310 cls a b f) b

private noncomputable def w520306 : ℤ := w609310 cls a b f / (w996821 cls a b f : ℤ)

private noncomputable def w604137 : ℤ := b / (w996821 cls a b f : ℤ)

variable {cls a b f}

private theorem w538514 {p : ℕ} (hp : p ∈ (w877189 cls a b f).support) :
    ∃ h : p.Prime, cls ⟨p, h⟩ = f := by
  classical
  unfold w877189 at hp
  rw [Finsupp.support_filter, Finset.mem_filter] at hp
  exact hp.2

variable (cls a b f)

private theorem w146346 :
    (w730290 cls a b f).factorization = w877189 cls a b f :=
  Nat.prod_pow_factorization_eq_self fun _ hp => (w538514 hp).1

private theorem w357696 : 0 < w730290 cls a b f := by
  unfold w730290 Finsupp.prod
  exact Finset.prod_pos fun p hp => pow_pos (w538514 hp).1.pos _

private theorem w548123 (q : Nat.Primes) :
    w877189 cls a b (cls q) q =
      (a (cls q)).natAbs.factorization q - b.natAbs.factorization q := by
  classical
  unfold w877189
  rw [Finsupp.filter_apply_pos _ _ ⟨q.prop, rfl⟩, Finsupp.tsub_apply]

variable {cls a b f}

private theorem w818951 (ha : a f ≠ 0) : w730290 cls a b f ∣ (a f).natAbs := by
  refine (Nat.factorization_le_iff_dvd (w357696 cls a b f).ne'
    (Int.natAbs_ne_zero.mpr ha)).mp ?_
  rw [w146346, Finsupp.le_def]
  intro p
  unfold w877189
  rw [Finsupp.filter_apply]
  split_ifs
  · exact Nat.sub_le _ _
  · exact Nat.zero_le _

private theorem w795985 {p : ℕ} (hp : p.Prime) (h : p ∣ w730290 cls a b f) :
    cls ⟨p, hp⟩ = f ∧ b.natAbs.factorization p < (a f).natAbs.factorization p ∧
      (w730290 cls a b f).factorization p =
        (a f).natAbs.factorization p - b.natAbs.factorization p := by
  have h1 := hp.factorization_pos_of_dvd (w357696 cls a b f).ne' h
  rw [w146346] at h1 ⊢
  obtain ⟨_, hc⟩ := w538514 (Finsupp.mem_support_iff.mpr h1.ne')
  classical
  unfold w877189 at h1 ⊢
  rw [Finsupp.filter_apply_pos _ _ ⟨hp, hc⟩, Finsupp.tsub_apply] at h1 ⊢
  exact ⟨hc, by omega, rfl⟩

private theorem w224832 {f f' : φ} (h : f ≠ f') :
    IsCoprime (w730290 cls a b f : ℤ) (w730290 cls a b f' : ℤ) :=
  Nat.isCoprime_iff_coprime.mpr (Nat.coprime_of_dvd fun _ hp h1 h2 =>
    h ((w795985 hp h1).1.symm.trans (w795985 hp h2).1))

private theorem w244789 (d : φ → ℤ) (hb : b ≠ 0) (ha : a f ≠ 0) (w641150 : d f ≠ 0)
    (hd : ∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) :
    let u := w730290 cls a b f
    let B := w604137 cls a b f
    0 < (u : ℤ) ∧ w520306 cls a b f * u * b = B * a f ∧
      w435420 (B * d f) u * B * d f + w525668 (B * d f) u * u = 1 ∧
      v023688 u ≤ v023688 (a f) ∧ v023688 (w520306 cls a b f) ≤ v023688 (a f) ∧ v023688 B ≤ v023688 b ∧
      v023688 (w435420 (B * d f) u) ≤ v023688 (a f) ∧
      v023688 (w525668 (B * d f) u) ≤ v023688 b + v023688 (d f) + 1 := by
  intro u B
  have hu : 0 < u := w357696 cls a b f
  have hu' : (0 : ℤ) < u := by exact_mod_cast hu
  have hua : (u : ℤ) ∣ a f := Int.ofNat_dvd_left.mpr (w818951 ha)
  have w473490 : w609310 cls a b f * u = a f := Int.ediv_mul_cancel hua
  have hg : 0 < w996821 cls a b f := Int.gcd_pos_of_ne_zero_right _ hb
  have hA : w520306 cls a b f * w996821 cls a b f = w609310 cls a b f :=
    Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have hB : B * w996821 cls a b f = b := Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)
  have w628386 : w609310 cls a b f ≠ 0 := by
    rintro h0
    exact ha (by rw [← w473490, h0, zero_mul])
  have hB0 : B ≠ 0 := by
    rintro h0
    exact hb (by rw [← hB, h0, zero_mul])
  have w287275 : B ∣ b := ⟨_, hB.symm⟩
  have hcop : IsCoprime (B * d f) (u : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
    refine Nat.Coprime.symm (Nat.coprime_of_dvd fun p hp hpu w527694 => ?_)
    obtain ⟨hc, hlt, w998640⟩ := w795985 hp hpu
    change u.factorization p = _ at w998640
    rw [Int.natAbs_mul] at w527694
    rcases (Nat.Prime.dvd_mul hp).mp w527694 with w386718 | hpd
    · have e1 := congrArg (· p) (Nat.factorization_mul (Int.natAbs_ne_zero.mpr w628386) hu.ne')
      have e2 := congrArg (· p) (Nat.factorization_mul (Int.natAbs_ne_zero.mpr hB0) hg.ne')
      have w694113 := congrArg (· p) (Nat.factorization_gcd (Int.natAbs_ne_zero.mpr w628386)
        (Int.natAbs_ne_zero.mpr hb))
      have w750896 : (w609310 cls a b f).natAbs * u = (a f).natAbs := by
        rw [← w473490, Int.natAbs_mul, Int.natAbs_natCast]
      have w109975 : B.natAbs * w996821 cls a b f = b.natAbs := by
        simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hB
      simp only [Finsupp.add_apply, Finsupp.inf_apply] at e1 e2 w694113
      rw [w750896] at e1
      rw [w109975] at e2
      have w033666 := hp.factorization_pos_of_dvd (Int.natAbs_ne_zero.mpr hB0) w386718
      have w574061 : min ((w609310 cls a b f).natAbs.factorization p)
          (b.natAbs.factorization p) = (w996821 cls a b f).factorization p := w694113.symm
      omega
    · exact hd ⟨p, hp⟩ (by rw [hc]; exact Int.ofNat_dvd_left.mpr hpd)
  obtain ⟨hbz, w308160, w239942, w952903⟩ := w698141 (mul_ne_zero hB0 w641150) hu hcop
  have w110145 : (u : ℤ) ≤ |a f| := (abs_of_pos hu').symm ▸ w093458 hua ha
  refine ⟨hu', ?_, by linear_combination hbz, w440002 hua ha,
    w440002 ⟨w996821 cls a b f * u, by linear_combination -w473490 - (u : ℤ) * hA⟩ ha,
    w440002 w287275 hb, w089074 (by rw [abs_of_nonneg w308160]; linarith), ?_⟩
  · apply mul_right_cancel₀ (Int.natCast_ne_zero.mpr hg.ne')
    linear_combination ((u : ℤ) * b) * hA - a f * hB + b * w473490
  · calc v023688 (w525668 (B * d f) u) ≤ v023688 (B * d f) := w089074 w952903
      _ ≤ v023688 B + v023688 (d f) := w291279 _ _
      _ ≤ v023688 b + v023688 (d f) + 1 := by linarith [w440002 w287275 hb]

private theorem w958938 [Fintype φ] (hb : b ≠ 0) (ha : ∀ f, a f ≠ 0)
    (q : Nat.Primes) :
    (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
      ∑ f, ((w730290 cls a b f).factorization q : ℝ) * Real.log (q : ℕ) := by
  have := Fact.mk q.prop
  have w463900 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.prop.one_lt.le)
  have w573381 : padicValRat q ((a (cls q) : ℚ) / b) =
      ((a (cls q)).natAbs.factorization q : ℤ) - (b.natAbs.factorization q : ℤ) := by
    rw [padicValRat.div (Int.cast_ne_zero.mpr (ha _)) (Int.cast_ne_zero.mpr hb),
      padicValRat.of_int, padicValRat.of_int, Nat.factorization_def _ q.prop,
      Nat.factorization_def _ q.prop]
    rfl
  calc (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ)
      = (((a (cls q)).natAbs.factorization q : ℝ) - (b.natAbs.factorization q : ℝ)) *
          Real.log (q : ℕ) := by rw [w573381]; push_cast; ring
    _ ≤ ((w730290 cls a b (cls q)).factorization q : ℝ) * Real.log (q : ℕ) := by
        gcongr
        rw [w146346, w548123]
        rcases le_total (b.natAbs.factorization q) ((a (cls q)).natAbs.factorization q) with h | h
        · rw [Nat.cast_sub h]
        · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, sub_nonpos]
          exact_mod_cast h
    _ ≤ ∑ f, ((w730290 cls a b f).factorization q : ℝ) * Real.log (q : ℕ) :=
        Finset.single_le_sum (f := fun f => ((w730290 cls a b f).factorization q : ℝ) *
          Real.log (q : ℕ)) (fun f _ => mul_nonneg (Nat.cast_nonneg _) w463900) (Finset.mem_univ _)

private theorem w464414 [Fintype φ] (hb : b ≠ 0) (ha : ∀ f, a f ≠ 0) :
    ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
      ∑ f, v023688 (w730290 cls a b f : ℤ) := by
  have hfin f := (w302645 (w730290 cls a b f)).1
  by_cases hT : (Function.support fun q : Nat.Primes =>
      (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ)).Finite
  · have hR : (Function.support fun q : Nat.Primes =>
        ∑ f, ((w730290 cls a b f).factorization q : ℝ) * Real.log (q : ℕ)).Finite := by
      refine (Set.finite_iUnion hfin).subset fun q hq => ?_
      by_contra h
      simp only [Set.mem_iUnion, Function.mem_support, not_exists, not_not] at h
      exact hq (Finset.sum_eq_zero fun f _ => h f)
    calc _ ≤ ∑ᶠ q : Nat.Primes, ∑ f,
            ((w730290 cls a b f).factorization q : ℝ) * Real.log (q : ℕ) :=
          finsum_le_finsum hT hR (w958938 hb ha)
      _ = ∑ f, ∑ᶠ q : Nat.Primes,
            ((w730290 cls a b f).factorization q : ℝ) * Real.log (q : ℕ) :=
          finsum_sum_comm _ _ fun f _ => hfin f
      _ = ∑ f, v023688 (w730290 cls a b f : ℤ) := Finset.sum_congr rfl fun f _ => by
          rw [(w302645 _).2,
            w154764 (w357696 cls a b f)]
  · rw [finsum_of_infinite_support hT]
    exact Finset.sum_nonneg fun f _ => w796135 _

end w671167

theorem w334537 {φ : Type} [Fintype φ] (cls : Nat.Primes → φ) {a d : φ → ℤ} {b : ℤ}
    (hb : b ≠ 0) (w437290 : ∀ f, a f ≠ 0 ∧ d f ≠ 0)
    (hd : ∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) :
    ∃ u A B lam mu : φ → ℤ, (∀ f, 0 < u f ∧ A f * u f * b = B f * a f ∧
        lam f * B f * d f + mu f * u f = 1 ∧ v023688 (u f) ≤ v023688 (a f) ∧ v023688 (A f) ≤ v023688 (a f) ∧
        v023688 (B f) ≤ v023688 b ∧ v023688 (lam f) ≤ v023688 (a f) ∧ v023688 (mu f) ≤ v023688 b + v023688 (d f) + 1) ∧
      Pairwise (fun f f' => IsCoprime (u f) (u f')) ∧
      ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
        ∑ f, v023688 (u f) :=
  ⟨fun f => w730290 cls a b f, w520306 cls a b, w604137 cls a b,
    fun f => w435420 (w604137 cls a b f * d f) (w730290 cls a b f),
    fun f => w525668 (w604137 cls a b f * d f) (w730290 cls a b f),
    fun f => w244789 d hb (w437290 f).1 (w437290 f).2 hd, fun _ _ h => w224832 h,
    w464414 hb fun f => (w437290 f).1⟩

end w403962
