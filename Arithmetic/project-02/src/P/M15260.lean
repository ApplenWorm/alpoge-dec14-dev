module
public import P.M71087

@[expose] public section

namespace w387988

open NumberField IsDedekindDomain Module Polynomial w351061

def w009707 {R : Type} [CommRing R] (n : ℕ) (f : R[X]) (x z : R) : R :=
  ∑ i ∈ Finset.range (n + 1), f.coeff i * x ^ i * z ^ (n - i)

noncomputable def w081043 {R : Type} [CommRing R] (K : Type) [Field K] [Algebra R K]
    (n : ℕ) (f : R[X]) : ℕ :=
  (f.rootSet K).ncard + if f.natDegree < n then 1 else 0

def w446045 : Prop :=
  ∃ c : ℝ, ∀ A B x y : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + A * x + B →
    ∀ H : ℝ, |(A : ℝ)| ≤ H → |(B : ℝ)| ≤ H →
      Real.log (max |(x : ℝ)| 1) ≤ c * Real.log (max H 2)

def w794947 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ c : ℝ, ∀ f : ℤ[X], f.natDegree ≤ n → 3 ≤ w081043 ℂ n f →
    ∀ (H : ℝ) (m x y : ℤ), (∀ i, |(f.coeff i : ℝ)| ≤ H) → m ≠ 0 → w009707 n f x y = m →
      Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤ c * Real.log (max (max H |(m : ℝ)|) 2)

def w980824 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ c : ℝ, ∀ f : ℤ[X], f.natDegree ≤ n → 3 ≤ w081043 ℂ n f →
    ∀ (H : ℝ) (S : Finset ℕ), (∀ p ∈ S, p.Prime) → ∀ m u x y : ℤ, (∀ i, |(f.coeff i : ℝ)| ≤ H) →
      m ≠ 0 → u ≠ 0 → (∀ p ∈ u.natAbs.primeFactors, p ∈ S) → IsCoprime x y →
      w009707 n f x y = m * u →
      Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤
        c * (Real.log (max (max H |(m : ℝ)|) 2) + ∑ p ∈ S, Real.log p)

def w115607 : Prop :=
  ∀ f : ℤ[X], 2 ≤ (f.rootSet ℂ).ncard →
    ∃ c : ℕ, ∀ (x y : ℤ) (m : ℕ), 2 ≤ |y| → f.eval x = y ^ m → m ≤ c

def w969180 : Prop := v419420 → w446045

def w625066 : Prop := v419420 → w794947

def w907038 : Prop := v419420 → w980824

def w933436 : Prop := v419420 → w115607

section Field

variable {F : Type} [Field F] [NumberField F]

noncomputable def w698540 (S : Finset (HeightOneSpectrum (𝓞 F))) : ℝ :=
  (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F

def w894528 (S : Finset (HeightOneSpectrum (𝓞 F))) (x : F) : Prop :=
  ∀ v ∉ S, v.valuation F x ≤ 1

def w514986 (S : Finset (HeightOneSpectrum (𝓞 F))) (x : F) : Prop :=
  x ≠ 0 ∧ ∀ v ∉ S, v.valuation F x = 1

def w898727 (S : Finset (HeightOneSpectrum (𝓞 F))) (r : ℕ) (z : F) : Prop :=
  ∀ v ∉ S, ∃ w : F, w ≠ 0 ∧ v.valuation F (z / w ^ r) = 1

def w927329 (S : Finset (HeightOneSpectrum (𝓞 F))) (x y z : F) : Prop :=
  ∀ v ∉ S, v.valuation F x = 1 ∨ v.valuation F y = 1 ∨ v.valuation F z = 1

noncomputable def w155489 (f : F[X]) : ℝ :=
  ∑ i ∈ Finset.range (f.natDegree + 1), ht (f.coeff i)

end Field

def w874366 (d : ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (a b u v : F), a ≠ 0 → b ≠ 0 →
      w514986 S u → w514986 S v → a * u + b * v = 1 →
      ht u ≤ c * (1 + ht a + ht b + Real.log |(discr F : ℝ)| + w698540 S)

def w325096 : Prop := ∀ d, ∃ c, w874366 d c

def w666918 : Prop := w838212 1 → w325096

def w929200 (d k : ℕ) (M : Set ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : F[X], f.Monic → f.natDegree = k → Squarefree f → (∀ i, IsIntegral ℤ (f.coeff i)) →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (m : ℕ) (x y : F), m ∈ M →
      w894528 S x → w894528 S y → y ^ m = f.eval x →
      ht x ≤ c * (1 + w155489 f + Real.log |(discr F : ℝ)| + w698540 S)

def w443143 : Prop :=
  (∀ d k, 2 ≤ k → ∃ c, w929200 d k {m | 3 ≤ m} c) ∧
    (∀ d k, 3 ≤ k → ∃ c, w929200 d k {2} c)

def w333978 : Prop := v419420 → w443143

def w344541 (d n : ℕ) (ε c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : F[X], f.natDegree ≤ n → 3 ≤ w081043 (AlgebraicClosure F) n f →
      (∀ i, IsIntegral ℤ (f.coeff i)) →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (μ w x z : F), μ ≠ 0 → w514986 S w → z ≠ 0 →
      w894528 S x → w894528 S z → w009707 n f x z = μ * w →
      ht (x / z) ≤ (1 + ε) * (w698540 S + ht μ) +
        c * (1 + w155489 f + Real.log |(discr F : ℝ)|)

def w283977 : Prop := ∀ d n : ℕ, ∀ ε : ℝ, 3 ≤ n → 0 < ε → ∃ c, w344541 d n ε c

def w016303 : Prop := v419420 → w283977

def w215206 (d : ℕ) (K : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (a b c x y z : F) (p q r : ℕ),
      a ≠ 0 → b ≠ 0 → c ≠ 0 → x ≠ 0 → y ≠ 0 → z ≠ 0 → 0 < p → 0 < q → 0 < r →
      (1 : ℝ) / p + 1 / q + 1 / r < 1 →
      w894528 S x → w894528 S y → w894528 S z → w927329 S x y z →
      a * x ^ p + b * y ^ q = c * z ^ r →
      ht (a * x ^ p / (c * z ^ r)) ≤
        K * (1 + ht a + ht b + ht c + Real.log |(discr F : ℝ)| + w698540 S)

def w533851 : Prop := ∀ d, ∃ K, w215206 d K

def w846928 : Prop := w838212 (1 / 50) → w533851

def w900902 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (r : ℕ) (z : F),
    1 ≤ r → z ≠ 0 → w898727 S r z →
    ∃ k e : F, e ≠ 0 ∧ z = k * e ^ r ∧ IsIntegral ℤ k ∧
      ht k ≤ ((r : ℝ) - 1) * w698540 S + 2 * r * (1 + Real.log |(discr F : ℝ)|)

def w926456 : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (ρ : L),
    IntermediateField.adjoin F ({ρ} : Set L) = ⊤ →
    Real.log |(discr L : ℝ)| ≤ finrank F L * Real.log |(discr F : ℝ)| +
      2 * finrank ℚ F * (finrank F L : ℝ) ^ 2 * ((finrank ℚ F * finrank F L + 1) * ht ρ + 1)

def w021352 : Prop := ∀ (d : ℕ) (A : ℝ), w588642 d 1 A → w874366 d (|A| + 5)

def w383149 (d : ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (a e₁ e₂ e₃ x y : F), a ≠ 0 →
      IsIntegral ℤ e₁ → IsIntegral ℤ e₂ → IsIntegral ℤ e₃ → e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ →
      w894528 S x → w894528 S y → y ^ 2 = a * ((x - e₁) * (x - e₂) * (x - e₃)) →
      ht x ≤ c * (1 + ht a + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr F : ℝ)| + w698540 S)

def w368829 (d : ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (e₁ e₂ e₃ x α₁ α₂ α₃ : F),
      IsIntegral ℤ e₁ → IsIntegral ℤ e₂ → IsIntegral ℤ e₃ → e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ →
      w894528 S α₁ → w894528 S α₂ → w894528 S α₃ →
      α₁ ^ 2 = x - e₁ → α₂ ^ 2 = x - e₂ → α₃ ^ 2 = x - e₃ →
      ht x ≤ c * (1 + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr F : ℝ)| + w698540 S)

def w129468 : Prop := w325096 → ∀ d, ∃ c, w368829 d c

def w923109 : Prop :=
  w900902 → w926456 → (∀ d, ∃ c, w368829 d c) → ∀ d, ∃ c, w383149 d c

def w491287 : Prop :=
  w900902 → w926456 → (∀ d, ∃ c, w383149 d c) →
    ∀ d k, 3 ≤ k → ∃ c, w929200 d k {2} c

def w774831 (d : ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (m : ℕ) (e₁ e₂ x : F), 3 ≤ m →
      IsIntegral ℤ e₁ → IsIntegral ℤ e₂ → e₁ ≠ e₂ → w894528 S x → x ≠ e₁ → x ≠ e₂ →
      w898727 S m (x - e₁) → w898727 S m (x - e₂) →
      ht x ≤ c * (1 + ht e₁ + ht e₂ + Real.log |(discr F : ℝ)| + w698540 S)

def w649756 : Prop := ∀ (d : ℕ) (A : ℝ), w588642 d (1 / 4) A → w774831 d (20 * |A| + 100)

def w840098 : Prop :=
  w926456 → (∀ d, ∃ c, w774831 d c) →
    ∀ d k, 2 ≤ k → ∃ c, w929200 d k {m | 3 ≤ m} c

def w037108 : Prop := w926456 → w016303

def w939402 : Prop := ∀ (d : ℕ) (A : ℝ), w588642 d (1 / 50) A → w215206 d (1000 * |A| + 5000)

def w474480 : Prop := (∃ c, w929200 1 3 {2} c) → w446045

def w220943 : Prop := (∀ n : ℕ, 3 ≤ n → ∃ c, w344541 1 n 1 c) → w794947

def w348170 : Prop := (∀ n : ℕ, 3 ≤ n → ∃ c, w344541 1 n 1 c) → w980824

def w726891 : Prop := w926456 → (∀ d, ∃ c, w774831 d c) → w115607

theorem w607574 (h : w021352) : w666918 := fun hU d => by
  obtain ⟨A, hA⟩ := hU d
  exact ⟨_, h d A hA⟩

theorem w746656 (h1 : w900902) (h2 : w926456) (h3 : w021352)
    (h3a : w129468) (h4 : w923109) (h5 : w491287)
    (w911673 : w649756) (h7 : w840098) : w333978 := fun hU =>
  ⟨h7 h2 (fun d => by
      obtain ⟨A, hA⟩ := hU (1 / 4) (by norm_num) d
      exact ⟨_, w911673 d A hA⟩),
    h5 h1 h2 (h4 h1 h2 (h3a (w607574 h3 (hU 1 one_pos))))⟩

theorem w474598 (h1 : w900902) (h2 : w926456) (h3 : w021352)
    (h3a : w129468) (h4 : w923109) (h5 : w491287)
    (w911673 : w649756) (h7 : w840098) (w376869 : w474480) :
    w969180 := fun hU =>
  w376869 ((w746656 h1 h2 h3 h3a h4 h5 w911673 h7 hU).2 1 3 le_rfl)

theorem w325620 (h2 : w926456) (h : w037108) :
    w016303 := h h2

theorem w128512 (h2 : w926456) (h : w037108) (hd : w220943) :
    w625066 := fun hU => hd (fun n hn => h h2 hU 1 n 1 hn one_pos)

theorem w198127 (h2 : w926456) (h : w037108)
    (hd : w348170) : w907038 := fun hU => hd (fun n hn => h h2 hU 1 n 1 hn one_pos)

theorem w629684 (h2 : w926456) (w911673 : w649756)
    (hd : w726891) : w933436 := fun hU => hd h2 (fun d => by
  obtain ⟨A, hA⟩ := hU (1 / 4) (by norm_num) d
  exact ⟨_, w911673 d A hA⟩)

theorem w677137 (h : w939402) : w846928 := fun hU d => by
  obtain ⟨A, hA⟩ := hU d
  exact ⟨_, h d A hA⟩

end w387988
