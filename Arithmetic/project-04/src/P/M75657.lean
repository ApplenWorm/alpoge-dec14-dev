module
public import P.M61744
public import P.M92290
public import P.M28787
public import P.M05293
public import P.M18232

@[expose] public section

open scoped NumberField IntermediateField

open Module NumberField

variable {K : Type*} [Field K] [NumberField K]

noncomputable def w243098 (d : ℕ) (S₀ B : ℝ) : ℕ := ⌈1000 * d * S₀ ^ 2 + 2 * B⌉₊

noncomputable def w021098 (d : ℕ) (S₀ B : ℝ) : ℕ := (3 * w243098 d S₀ B) ^ d

theorem w907633 (θ : 𝓞 K) {B : ℝ} (w822311 : house (θ : K) ≤ B)
    {S : Finset ℕ} (hS : ∀ l ∈ S, l.Prime)
    (w354342 : ∀ l, l.Prime → l ∣ RingOfIntegers.exponent θ → l ∈ S) {S₀ : ℝ} (w209012 : 1 ≤ S₀)
    (hsum : ∑ l ∈ S, Real.log l ≤ S₀) :
    ∃ l : ℕ, l.Prime ∧ l ∉ S ∧ l ≤ w021098 (finrank ℚ K) S₀ B ∧
      ∃ q : Ideal (𝓞 K), q.IsMaximal ∧ (l : 𝓞 K) ∈ q ∧ Ideal.absNorm q = l ∧
        ∃ n : ℤ, (n : 𝓞 K) - θ ∈ q := by
  classical
  set d := finrank ℚ K with hd
  set N := w243098 d S₀ B with w902749
  have hceil : 1000 * (d : ℝ) * S₀ ^ 2 + 2 * B ≤ N := Nat.le_ceil _
  have hB0 : 0 ≤ B := (house_nonneg _).trans w822311
  have w110546 : (1 : ℝ) ≤ d := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ K)
  have w317364 : (1 : ℝ) ≤ d * S₀ ^ 2 := by nlinarith
  have h1 : 2 * B ≤ (N : ℝ) := by nlinarith
  have h2 : 1000 * (d : ℝ) * S₀ ^ 2 ≤ N := by linarith
  have w595136 : (0 : ℝ) < N := by nlinarith
  obtain ⟨n, hn, l, hl, w604852, hdvd⟩ := w280128 θ w822311 hS w209012 hsum h1 h2
  have hb := w303061 θ w822311 h1 hn
  have habs : ((Algebra.norm ℤ ((n : 𝓞 K) - θ)).natAbs : ℝ) =
      |(Algebra.norm ℤ ((n : 𝓞 K) - θ) : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hpos : 0 < (Algebra.norm ℤ ((n : 𝓞 K) - θ)).natAbs := by
    have : (0 : ℝ) < ((Algebra.norm ℤ ((n : 𝓞 K) - θ)).natAbs : ℝ) := by
      rw [habs]
      exact lt_of_lt_of_le (by positivity) hb.1
    exact_mod_cast this
  have hle : (Algebra.norm ℤ ((n : 𝓞 K) - θ)).natAbs ≤ (3 * N) ^ d := by
    have : ((Algebra.norm ℤ ((n : 𝓞 K) - θ)).natAbs : ℝ) ≤ ((3 * N : ℕ) : ℝ) ^ d := by
      rw [habs]
      push_cast
      exact hb.2
    exact_mod_cast this
  obtain ⟨q, hq, hlq, hxq⟩ := w866740 hl hdvd
  have w100907 : ¬ l ∣ RingOfIntegers.exponent θ := fun h => w604852 (w354342 l hl h)
  exact ⟨l, hl, w604852, (Nat.le_of_dvd hpos hdvd).trans hle, q, hq, hlq,
    w462819 θ hl hlq w100907 hxq, n, hxq⟩

theorem w224275 (θ : 𝓞 K) (hθ : ℚ⟮(θ : K)⟯ = ⊤) {B : ℝ} (hB : 1 ≤ B)
    (w822311 : house (θ : K) ≤ B) {S : Finset ℕ} (hS : ∀ l ∈ S, l.Prime) {S₀ : ℝ} (w209012 : 1 ≤ S₀)
    (hsum : ∑ l ∈ S, Real.log l ≤ S₀) :
    ∃ l : ℕ, l.Prime ∧ l ∉ S ∧ ¬ l ∣ RingOfIntegers.exponent θ ∧
      l ≤ w021098 (finrank ℚ K) (S₀ + finrank ℚ K ^ 2 * Real.log (2 * B)) B ∧
      ∃ q : Ideal (𝓞 K), q.IsMaximal ∧ (l : 𝓞 K) ∈ q ∧ Ideal.absNorm q = l ∧
        ∃ n : ℤ, (n : 𝓞 K) - θ ∈ q := by
  classical
  set d := finrank ℚ K with hd
  set m := RingOfIntegers.exponent θ with hm
  obtain ⟨hm0, w418460⟩ := w402829 θ hθ hB w822311
  set S' := S ∪ m.primeFactors with w177208
  have hS' : ∀ l ∈ S', l.Prime := by
    intro l hl
    rcases Finset.mem_union.mp hl with h | h
    · exact hS l h
    · exact Nat.prime_of_mem_primeFactors h
  have w354342 : ∀ l, l.Prime → l ∣ m → l ∈ S' := fun l hl h =>
    Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hl, h, hm0.ne'⟩)
  have hfac : ∑ p ∈ m.primeFactors, Real.log p ≤ Real.log m := by
    have w728137 : ∑ p ∈ m.primeFactors, Real.log p =
        Real.log ((∏ p ∈ m.primeFactors, p : ℕ) : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod]
      intro p hp
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    rw [w728137]
    have hpp : 0 < ∏ p ∈ m.primeFactors, p :=
      Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    exact Real.log_le_log (by exact_mod_cast hpp)
      (by exact_mod_cast Nat.le_of_dvd hm0 (Nat.prod_primeFactors_dvd m))
  have hsum' : ∑ l ∈ S', Real.log l ≤ S₀ + d ^ 2 * Real.log (2 * B) := by
    have hui := Finset.sum_union_inter (s₁ := S) (s₂ := m.primeFactors)
      (f := fun l : ℕ => Real.log l)
    have w133056 : 0 ≤ ∑ l ∈ S ∩ m.primeFactors, Real.log (l : ℝ) :=
      Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg l
    linarith
  have w420280 : 1 ≤ S₀ + d ^ 2 * Real.log (2 * B) := by
    have : 0 ≤ Real.log (2 * B) := Real.log_nonneg (by linarith)
    have : (0 : ℝ) ≤ d ^ 2 * Real.log (2 * B) := by positivity
    linarith
  obtain ⟨l, hl, w032092, hlb, w220781⟩ :=
    w907633 θ w822311 hS' w354342 w420280 hsum'
  refine ⟨l, hl, fun h => w032092 (Finset.mem_union_left _ h), fun h => w032092 (w354342 l hl h), hlb, w220781⟩

theorem w399865 {S : Finset ℕ} (hS : ∀ l ∈ S, l.Prime) {S₀ : ℝ}
    (w209012 : 1 ≤ S₀) (hsum : ∑ l ∈ S, Real.log l ≤ S₀) :
    ∃ θ : 𝓞 K, ℚ⟮(θ : K)⟯ = ⊤ ∧ house (θ : K) ≤ w571712 (discr K).natAbs ∧
      ∃ l : ℕ, l.Prime ∧ l ∉ S ∧ ¬ l ∣ RingOfIntegers.exponent θ ∧
        l ≤ w021098 (finrank ℚ K)
          (S₀ + finrank ℚ K ^ 2 * Real.log (2 * w571712 (discr K).natAbs))
          (w571712 (discr K).natAbs) ∧
        ∃ q : Ideal (𝓞 K), q.IsMaximal ∧ (l : 𝓞 K) ∈ q ∧ Ideal.absNorm q = l ∧
          ∃ n : ℤ, (n : 𝓞 K) - θ ∈ q := by
  obtain ⟨θ, hθ, w822311⟩ := w335915 (K := K)
  have hB : 1 ≤ w571712 (discr K).natAbs := by
    rw [w571712, Real.one_le_sqrt]
    nlinarith [sq_nonneg (NumberField.hermiteTheorem.boundOfDiscBdd (discr K).natAbs : ℝ)]
  exact ⟨θ, hθ, w822311, w224275 θ hθ hB w822311 hS w209012 hsum⟩
