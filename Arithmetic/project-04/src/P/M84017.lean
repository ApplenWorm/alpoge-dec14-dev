module
public import P.M83298
public import P.M73884
public import P.M41776

@[expose] public section

noncomputable section
namespace w439130.V.w564828.v879065
open NumberField Module w351061 Filter Matrix Height

def w753320 : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)] (d : ℕ) (w160621 : w946322 U J fun _ => ℚ) (𝔸 : w946322 U J F), Tendsto J U atTop →
    (∀ i, finrank ℚ (F i) = d) → ∃ j : w160621.L →+* 𝔸.L, (∀ y, ∀ᶠ i in U, 𝔸.val i (j y) = (w160621.val i y : ℚ)) ∧
      ∀ x : 𝔸.L, ∃ g : Polynomial w160621.L, g.Monic ∧ g.eval₂ j x = 0

structure w175220 (P : Pair) (𝒰 : v665907.v249888 P) (d : ℕ) (ε : ℝ) : Type 1 where
  U : Ultrafilter ℕ
  J : ℕ → ℝ
  tendsto : Tendsto J U atTop
  F : ℕ → Type
  [field : ∀ i, Field (F i)]
  [numberField : ∀ i, NumberField (F i)]
  degree : ∀ i, finrank ℚ (F i) = d
  𝔸 : w946322 U J F
  ι : P.K →+* 𝔸.L
  w865349 : ∀ᶠ i in U, ∃ a b, ε * J i + Real.log |(discr (F i) : ℝ)| <
    w449595 (fun β => 𝔸.val i (ι (P.w965591 (𝒰.u β)))) (fun β k => 𝔸.val i (ι (𝒰.u β k))) a b

attribute [instance] w175220.field w175220.numberField

def w084805 : Prop := ∀ (P : Pair) (𝒰 : v665907.v249888 P) (d : ℕ), ∀ ε > (0 : ℝ), IsEmpty (w175220 P 𝒰 d ε)

structure v298554 (K K₁ : Type) [Field K] [CharZero K] [Field K₁] [CharZero K₁] [Algebra K K₁] (s : ℕ) where
  κ : IntermediateField ℚ K
  T : Fin s → K
  basis : IsTranscendenceBasis κ T
  w363672 : Algebra.IsAlgebraic K K₁
  D : Fin s → Derivation ℚ K₁ K₁
  vertical : ∀ a, ∀ x ∈ κ, D a (algebraMap K K₁ x) = 0
  dual : ∀ a b, D a (algebraMap K K₁ (T b)) = if a = b then 1 else 0

def w937825 {F Φ τ : Type} [Field F] [Fintype Φ] (ℓ : τ → F) (m : Φ → τ → F) (Q : Φ → F → Prop) : Prop :=
  ∃ γ : Φ → F, (∀ a, ℓ a = ∑ φ, γ φ * m φ a) ∧ ∀ φ, Q φ (γ φ)

def w011663 {F Φ τ : Type} [Field F] [NumberField F] [Fintype Φ] (N : ℕ) (x : F) (ℓ : τ → F) (f : Φ → F)
    (m : Φ → τ → F) : Prop :=
  (∀ v : InfinitePlace F, w937825 ℓ m fun _ γ => v γ ≤ N) ∧ ∀ w : FinitePlace F,
    w937825 ℓ m fun φ γ => w (N * γ) ≤ 1 ∧ (w (N : F) = 1 → w x = 1 → w (f φ) = 1 ∨ w γ < 1)

def w068209 : Prop := ∀ (K K₁ : Type) [Field K] [CharZero K] [Field K₁] [CharZero K₁] [Algebra K K₁] (s : ℕ)
  (𝒯 : v298554 K K₁ s) (u : Finset K₁), ∃ (Φ : Finset K) (G : Finset K₁) (N : ℕ), 0 < N ∧ (∀ f ∈ Φ, f ≠ 0) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : v294081 K₁ F), (∀ g ∈ G, g ∈ z.A) → ∀ x ∈ u,
      w011663 N (z.val x) (fun a => z.val (𝒯.D a x / x)) (fun f : Φ => z.val (algebraMap K K₁ f))
        fun (f : Φ) a => z.val (𝒯.D a (algebraMap K K₁ f) / algebraMap K K₁ f)

def w194035 : Prop := ∀ (P : Pair) (𝒰 : v665907.v249888 P) (K K₁ : Type) [Field K] [CharZero K] [Field K₁]
  [CharZero K₁] [Algebra K K₁] (s : ℕ) (𝒯 : v298554 K K₁ s) (ι : P.K →+* K₁),
    ∃ (n : ℕ) (B : Type) (_ : Fintype B) (t : Fin n → K₁) (u : B → Fin n → K₁) (A : B → Matrix (Fin n) (Fin n) K₁)
      (S : Finset K) (G : Finset K₁) (N : ℕ), LinearIndependent K₁ (fun k a => 𝒯.D a (t k)) ∧
      (∀ β, (A β).det ≠ 0 ∧ ∀ k, u β k ≠ 0 ∧ ∀ a, 𝒯.D a (u β k) / u β k = ∑ l, 𝒯.D a (t l) * A β l k) ∧
      (∀ c ∈ S, c ∈ 𝒯.κ) ∧ ∀ (F : Type) [Field F] [NumberField F] (z : v294081 K₁ F), (∀ g ∈ G, g ∈ z.A) → ∀ a b,
        ∃ a' b', w449595 (fun β => z.val (ι (P.w965591 (𝒰.u β)))) (fun β k => z.val (ι (𝒰.u β k))) a b ≤
          w449595 (fun β => z.val (A β).det) (fun β k => z.val (u β k)) a' b' +
            finrank ℚ F * (N + ∑ c ∈ S, ht (z.val (algebraMap K K₁ c)))

def w545283 {Φ τ : Type} (E : Finset Nat.Primes) (Λ : ℝ) (f : Φ → ℚ) (m : Φ → τ → ℚ) : Prop :=
  (∀ φ a, |(m φ a : ℝ)| ≤ Real.exp Λ) ∧ ∀ q : Nat.Primes, ∃ ρ : τ → ℚ, (q ∈ E → ρ = 0) ∧
    (∀ a, padicNorm q (ρ a) ≤ (q : ℕ)) ∧ ∀ φ a, padicNorm q (m φ a - padicValRat q (f φ) * ρ a) ≤ 1

def w830295 : Prop := ∀ (𝒮 : w192698) (X : w156643 𝒮) (Φ : Finset X.K) (E : ℕ → Finset Nat.Primes) (η : ℝ),
  (∀ f ∈ Φ, f ≠ 0) → 0 < η → (∀ᶠ i in 𝒮.U, ∑ q ∈ E i, Real.log (q : ℕ) ≤ η * 𝒮.J i) →
    ∃ e : Matrix (Fin X.s) (Fin X.s) 𝒮.𝔸.L, e.det ≠ 0 ∧ ∀ᶠ i in 𝒮.U, w545283 (E i) (2 * η * 𝒮.J i)
      (fun f : Φ => 𝒮.𝔸.val i (X.ι f)) fun (f : Φ) a => 𝒮.𝔸.val i ((e *ᵥ X.w628129 X.D f) a)

def w735649 : Prop := ∀ (F : Type) [Field F] [NumberField F],
  ∃ (q : FinitePlace F → Nat.Primes) (n : FinitePlace F → ℕ),
    (∀ w, 0 < n w ∧ (∀ x : ℚ, w (x : F) = ((padicNorm (q w) x : ℚ) : ℝ) ^ n w) ∧
      Ideal.absNorm w.maximalIdeal.asIdeal ≤ (q w : ℕ) ^ n w ∧
      ∀ x : F, w x < 1 → w x ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ∧
    ∀ S : Finset (FinitePlace F), ∑ w ∈ S, (n w * Real.log (q w : ℕ) -
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤ Real.log |(discr F : ℝ)|

def w623690 : Prop := ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (n : ℕ) (A : Matrix (Fin n) (Fin n) F)
  (ρ g : Fin n → F) (R : ℝ), IsNonarchimedean w → 1 ≤ R → (∀ a k, w (A a k) ≤ 1) → (∀ a k, w (ρ a * g k) ≤ R) →
    w (A + vecMulVec ρ g).det ≤ R

def w474340 : Prop := ∀ n N M : ℕ, 0 < N → ∃ C : ℝ, ∀ (F B Φ : Type) [Field F] [NumberField F] [Fintype B] [Fintype Φ]
  (j : B → F) (u : B → Fin n → F) (ℓ : B → Matrix (Fin n) (Fin n) F) (c : F) (f : Φ → ℚ) (m : Φ → Fin n → ℚ)
  (E : Finset Nat.Primes) (Λ : ℝ), Fintype.card Φ ≤ M → c ≠ 0 →
    (∀ β, j β ≠ 0 ∧ (∀ k, u β k ≠ 0) ∧ c * j β = (ℓ β).det) → (∀ φ, f φ ≠ 0) →
    (∀ q : Nat.Primes, (q : ℕ) ∣ N → q ∈ E) → w545283 E Λ f m →
    (∀ β k, w011663 N (u β k) (fun a => ℓ β a k) (fun φ => (f φ : F)) fun φ a => (m φ a : F)) →
    ∀ a b, w449595 j u a b ≤ Real.log |(discr F : ℝ)| + finrank ℚ F * (n * Λ + C)

def w828372 : Prop := ∀ (𝒮 : w192698) (L : Type) [Field L] [CharZero L] (j : 𝒮.𝔸.L →+* L) (K₀ : Type) [Field K₀]
  [CharZero K₀] (ι : K₀ →+* L), (⊤ : IntermediateField ℚ K₀).FG →
    (∀ x : L, ∃ g : Polynomial 𝒮.𝔸.L, g.Monic ∧ g.eval₂ j x = 0) →
    ∃ (X : w156643 𝒮) (K₁ : Type) (_ : Field K₁) (_ : CharZero K₁) (_ : Algebra X.K K₁) (𝒯 : v298554 X.K K₁ X.s)
      (ι₀ : K₀ →+* K₁) (ι₁ : K₁ →+* L), 𝒯.κ = X.κ ∧ ι₁.comp ι₀ = ι ∧ ι₁.comp (algebraMap X.K K₁) = j.comp X.ι ∧
      ∀ a f, 𝒯.D a (algebraMap X.K K₁ f) = algebraMap X.K K₁ (X.D a f)

def w639927 : Prop := v786994.w339979 → v786994.w189488 → w753320
def w901774 : Prop := v651840.w353913 → w068209
def w446897 : Prop := w866641 → w850248.w469660 → v786994.w197327 → v910554 →
  v665907.w639977 → w194035
def w648150 : Prop :=
  v786994.w189488 → w850248.w469660 → v131027.v258121 → w139311 → w830295
def w452515 : Prop := w735649 → w623690 → w474340
def w115899 : Prop := w866641 → w850248.w469660 → w605869 → w828372
def w829855 : Prop := w188345 → v786994.w189488 → v786994.w577268 → w753320 → w828372 →
  w194035 → w068209 → w830295 → w474340 → w084805
def w295280 : Prop := w188345 → v786994.w189488 → v665907.w260402 → v665907.w402889 →
  v665907.w472291 → w084805 → ∀ d, w389554 {d} fun C L => L + C

theorem w712305 (dual : w866641) (ext : w850248.w469660) (contraction : v910554)
    (w961102 : w764226) (w210473 : w188345) (w793227 : w605869) (free : w139311)
    (w580392 : v786994.w339979) (values : v786994.w189488) (points : v786994.w577268)
    (constants : v786994.w197327) (adjoin : v131027.v258121) (bound : v651840.w353913)
    (compare : v665907.w639977) (w129731 : v665907.w260402) (coordinate : v665907.w402889)
    (le : v665907.w472291) (w683356 : w735649) (rankOne : w623690) (w363672 : w639927)
    (expansion : w901774) (w211600 : w446897) (pole : w648150) (sum : w452515)
    (w719260 : w115899) (contradiction : w829855) (frames : w295280) : w818979 :=
  w961102 (frames w210473 values w129731 coordinate le
    (contradiction w210473 values points (w363672 w580392 values) (w719260 dual ext w793227)
      (w211600 dual ext constants contraction compare) (expansion bound) (pole values ext adjoin free)
      (sum w683356 rankOne)))

end w439130.V.w564828.v879065
