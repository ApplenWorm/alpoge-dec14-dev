import P.M32193

noncomputable section
namespace w403962
open w357961 w357961.w075803 w357961.w075803.w700974 w903466

def w195719 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) (m m' : ℝ)
  (q q' : Nat.Primes → Prop), S.w992336 m q → m ≤ m' → (∀ P ∈ S.w473136, q P → q' P) →
  S.w992336 m' q'

def w919123 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) (m m' : ℝ)
  (q q' : Nat.Primes → Prop), S.w992336 m q → S.w992336 m' q' →
  S.w992336 (m + m') fun P => q P ∧ q' P

def w783210 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n)
  {ι : Type} (s : Finset ι) (m : ℝ) (r : ι → Nat.Primes → Prop), (∀ i ∈ s, S.w992336 m (r i)) →
  S.w992336 (s.card * m) fun P => ∀ i ∈ s, r i P

def w682024 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) (m : ℝ)
  (q : Nat.Primes → Prop), S.w992336 m q → m < S.w473136.card → ∃ P ∈ S.w473136, q P

def w657392 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n)
  (q : Nat.Primes → Prop), (∀ P ∈ S.w473136, q P) → S.w992336 0 q

def w165608 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n)
  (f : Nat.Primes → ℝ) (T ε : ℝ), (∀ P, 0 ≤ f P) → 0 < ε →
  (∀ s : Finset Nat.Primes, ∑ P ∈ s, f P * Real.log (P : ℕ) ≤ T) →
  S.w992336 (2 * T / ε) fun P => f P ≤ ε

def w704377 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) (u : ℤ)
  (T : ℝ), u ≠ 0 → (|u| : ℝ) ≤ Real.exp T →
  S.w992336 (2 * T) fun P => ¬ ((P : ℕ) : ℤ) ∣ u ∧ IsUnit (u : ZMod ((P : ℕ) ^ n))

theorem w845546 : w195719 := by
  rintro A d n S m m' q q' ⟨B, hB, hq⟩ hm w985840
  exact ⟨B, hB.trans hm, fun P hP w982678 => w985840 P hP (hq P hP w982678)⟩

theorem w159718 : w919123 := by
  rintro A d n S m m' q q' ⟨B, hB, hq⟩ ⟨B', hB', hq'⟩
  refine ⟨B ∪ B', ?_, fun P hP w982678 => ?_⟩
  · have : ((B ∪ B').card : ℝ) ≤ B.card + B'.card := mod_cast Finset.card_union_le B B'
    linarith
  · rw [Finset.mem_union, not_or] at w982678
    exact ⟨hq P hP w982678.1, hq' P hP w982678.2⟩

theorem w028742 : w783210 := by
  intro A d n S ι s m r h
  choose! B hB hr using h
  refine ⟨s.biUnion B, ?_, fun P hP w982678 i hi =>
    hr i hi P hP fun hPi => w982678 (Finset.mem_biUnion.2 ⟨i, hi, hPi⟩)⟩
  calc ((s.biUnion B).card : ℝ) ≤ ∑ i ∈ s, ((B i).card : ℝ) := mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ s, m := Finset.sum_le_sum hB
    _ = s.card * m := by rw [Finset.sum_const, nsmul_eq_mul]

theorem w612237 : w682024 := by
  rintro A d n S m q ⟨B, hB, hq⟩ hm
  have hlt : B.card < S.w473136.card := mod_cast hB.trans_lt hm
  obtain ⟨P, hP, w982678⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨P, hP, hq P hP w982678⟩

theorem w068332 : w657392 :=
  fun _S _q h => ⟨∅, by simp, fun P hP _ => h P hP⟩

private theorem w658608 (s : Finset Nat.Primes) (f : Nat.Primes → ℝ)
    (hf : ∀ P, 0 ≤ f P) {T ε : ℝ} (hε : 0 < ε)
    (h : ∑ P ∈ s, f P * Real.log (P : ℕ) ≤ T) :
    ((s.filter fun P => ε < f P).card : ℝ) ≤ 2 * T / ε := by
  rw [le_div_iff₀ hε]
  have hsum : (s.filter fun P => ε < f P).card • (ε / 2) ≤
      ∑ P ∈ s.filter fun P => ε < f P, f P * Real.log (P : ℕ) :=
    Finset.card_nsmul_le_sum _ _ _ fun P hP => by
      have := w357961.w075803.w992336.w380607 P.2
      have hP := (Finset.mem_filter.1 hP).2
      nlinarith
  have hsub : ∑ P ∈ s.filter fun P => ε < f P, f P * Real.log (P : ℕ) ≤
      ∑ P ∈ s, f P * Real.log (P : ℕ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
      mul_nonneg (hf P) (Real.log_natCast_nonneg _)
  rw [nsmul_eq_mul] at hsum
  linarith

theorem w580846 : w165608 := by
  intro A d n S f T ε hf hε hT
  exact ⟨S.w473136.filter fun P => ε < f P,
    w658608 S.w473136 f hf hε (hT S.w473136),
    fun P hP w982678 => not_lt.1 fun h => w982678 (Finset.mem_filter.2 ⟨hP, h⟩)⟩

theorem w155634 : w704377 := by
  intro A d n S u T hu w070823
  refine ⟨S.w473136.filter fun P => ((P : ℕ) : ℤ) ∣ u, ?_, fun P hP w982678 => ?_⟩
  · have hc : (S.w473136.filter fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ u).card ≤
        u.natAbs.primeFactors.card := by
      refine Finset.card_le_card_of_injOn (fun P : Nat.Primes => (P : ℕ)) (fun P hP => ?_)
        fun _ _ _ _ h => Subtype.ext h
      exact Nat.mem_primeFactors.2 ⟨P.2, Int.natCast_dvd.1 (Finset.mem_filter.1 hP).2,
        Int.natAbs_ne_zero.2 hu⟩
    exact (Nat.cast_le.2 hc).trans (w357961.w075803.w992336.w267459 hu w070823)
  · have hnd : ¬ ((P : ℕ) : ℤ) ∣ u := fun h => w982678 (Finset.mem_filter.2 ⟨hP, h⟩)
    refine ⟨hnd, ?_⟩
    rw [ZMod.coe_int_isUnit_iff_isCoprime]
    push_cast
    exact ((Nat.prime_iff_prime_int.1 P.2).coprime_iff_not_dvd.2 hnd).pow_left

end w403962
