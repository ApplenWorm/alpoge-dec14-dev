import P.M44174
import P.M49831
import P.M77135
import P.M41776
import P.M60333
import P.M88203
import P.M92321

noncomputable section
namespace w439130.w906888.w487073
open MvPolynomial NumberField Module Height w439130.V v896959
open w351061 (ht)
open w439130.w966260.Core (v827334)
open w439130.V.v756704 (v943885 w787351)
open w439130.V.v665907 (v249888 v563462 w793808 w387040 w685947)

def w067547 (B : ℕ) (F : Type) [Field F] [NumberField F] : ℝ := (1 + Real.log (finrank ℚ F)) ^ B + w836812 F

def w150162 {γ σ ν ζ φ : Type} (𝒜 : v748001 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (e : ℕ) (δ C : ℝ) : Prop :=
  ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F]
    (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
    w067547 B F ≤ ρ * J → w094771 I c → (∀ g, ht (c g) ≤ ρ * J) → (∀ l, ht (t l) ≤ C * J) →
    ht ϑ ≤ C * J → w021680 c t 𝒜.D ≠ 0 → w930919 c t ϑ 𝒜.W = 0 → (∀ f, w930919 c t ϑ (𝒜.β f) ≠ 0) →
    (∀ (w : FinitePlace F) i, w (w930919 c t ϑ (𝒜.z (b w) i) / w021680 c t 𝒜.D) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (w930919 c t ϑ (𝒜.z (a v) i) / w021680 c t 𝒜.D) ≤ 1) →
    δ * finrank ℚ F * J ≤ w136331 (fun f => w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D) a b →
    w739731 e (r * J) fun l => t (.inl l)

def v861628 (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : v748001 γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e : ℕ), q 𝒜.W.natDegree → 0 < n → 𝒜.v961944 I → 𝒜.w026080 I n k e →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, w150162 𝒜 I e δ C

def w970938 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ) (A : ℕ), 0 < A →
  (Function.support n).Finite → (∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : 𝓞 F) (S : Finset (FinitePlace F)), u ≠ 0 ∧ w168457 u ≤ 3 * (∑ᶠ w, n w) / finrank ℚ F + 2 * w697787 F ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ 2 * (∑ᶠ w, n w) / A

def w287398 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : InfinitePlace F → ℝ), (∀ w, 0 ≤ n w) →
  ∃ u : F, ht u ≤ (∑ w : InfinitePlace F, w.mult * n w) / finrank ℚ F + 4 * w697787 F ∧
    ∀ w : InfinitePlace F, n w + 1 ≤ -Real.log (w u) ∧ -Real.log (w u) ≤ n w + 3

def w915604 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : v827334 γ s Φ B) (l D c W A : ℕ), 0 < A →
  ∀ (F : Type) [Field F] [NumberField F] (v : Φ → F) (a : InfinitePlace F → B) (b : FinitePlace F → B),
    (∀ g, v g * v (𝓜.inv g) = 1) →
    ∃ (u : Bool → Fˣ) (a' : InfinitePlace F → v943885 Φ B s) (b' : FinitePlace F → v943885 Φ B s),
      (∀ j, ht (u j : F) ≤ 3 * ∑ f, ht (v f) + 4 * w697787 F) ∧
      (∀ w, (a' w).v732368 l c W A ∧ ∀ i, w ((a' w).w719260 𝓜 v u i) ≤ 1) ∧
      (∀ w, (b' w).v732368 l c W A ∧ ∀ i, w ((b' w).w719260 𝓜 v u i) ≤ 1) ∧
      l * w449595 (fun β => (v (𝓜.w353116 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b - (D + c + s) * ∑ f, logHeight₁ (v f) -
        W * (3 * (∑ f, logHeight₁ (v f)) / A + 3 * finrank ℚ F) ≤
        w136331 (fun κ : v943885 Φ B s => κ.w464261 𝓜 l D v u) a' b'

def w116489 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : v827334 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    w072041 𝓜 I → w233324 𝓜 I → ∀ n k : ℕ, 0 < n → ∀ C : ℝ, ∃ e : ℕ,
    ∀ (𝒞 : Set (v943885 Φ B s)) (l D p₀ : ℕ) (C' : ℝ), 𝒞.Finite → w787351 𝓜 I 𝒞 l D n k p₀ →
    ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B' : ℕ, ∀ (F : Type) [Field F] [NumberField F]
      (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
      (a : InfinitePlace F → v943885 Φ B s) (b : FinitePlace F → v943885 Φ B s),
      w067547 B' F ≤ ρ * J → w094771 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
      (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) → w021680 c t 𝓜.dl ≠ 0 → w930919 c t ϑ 𝓜.W = 0 →
      (∀ f, w021680 c t 𝓜.dl * v f = w930919 c t ϑ (𝓜.el f)) →
      (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).w719260 𝓜 v u i) ≤ 1) → (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).w719260 𝓜 v u i) ≤ 1) →
      finrank ℚ F * J ≤ w136331 (fun κ : v943885 Φ B s => κ.w464261 𝓜 l D v u) a b → w739731 e (r * J) t

def w429776 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : v827334 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    0 < s → w072041 𝓜 I → w233324 𝓜 I →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ, ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B' : ℕ, ∀ (F : Type) [Field F] [NumberField F]
      (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F), w067547 B' F ≤ ρ * J →
      w094771 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) →
      w021680 c t 𝓜.dl ≠ 0 → w930919 c t ϑ 𝓜.W = 0 → (∀ f, w021680 c t 𝓜.dl * v f = w930919 c t ϑ (𝓜.el f)) →
      ∀ a b, δ * finrank ℚ F * J ≤ w449595 (fun β => (v (𝓜.w353116 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b →
        w739731 e (r * J) t

def v477383 : Prop := ∀ (X : v386368), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β i, ξ β i ≠ 0) → (∀ β, w693344 X.D (ξ β) ≠ 0) →
    ∃ S G : Finset X.K, (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ (∀ i, X.T i ∈ G) ∧ ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ,
      ∀ c > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B' : ℕ, ∀ (F : Type) [Field F] [NumberField F] (z : v294081 X.K F) (J : ℝ),
        (∀ g ∈ G, g ∈ z.A) → w067547 B' F ≤ ρ * J → (∀ y ∈ S, ht (z.val y) ≤ ρ * J) →
        (∀ g ∈ G, ht (z.val g) ≤ C * J) → ∀ a b,
        δ * finrank ℚ F * J ≤ w449595 (fun β => z.val (w693344 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
        w739731 e (c * J) fun i => z.val (X.T i)

section Descent
variable {P : w351061.Pair} (𝒰 : v249888 P)
def w899219 (ε ρ : ℝ) (B : ℕ) {F : Type} [Field F] [NumberField F] (z : v294081 P.K F) : Prop :=
  w067547 B F ≤ ρ * v563462 P z ∧ ∃ a b, ε * logHeight (fun i => z.val (P.x i)) <
    w449595 (fun β => z.val (P.w965591 (𝒰.u β))) (fun β i => z.val (𝒰.u β i)) a b
def w637907 (ε : ℝ) {γ : Type} (I : Ideal (MvPolynomial (γ ⊕ 𝒰.v185394) ℤ)) (h : MvPolynomial (γ ⊕ 𝒰.v185394) ℤ) : Prop :=
  ∃ G : Finset P.K, ∃ ρ > (0 : ℝ), ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F] (z : v294081 P.K F) (c : γ → F),
    (∀ g ∈ G, g ∈ z.A) → (∀ j, ht (c j) ≤ ρ * v563462 P z) → w793808 I h c (fun i => z.val (𝒰.gen i)) →
    ¬ w899219 𝒰 ε ρ B z
def w456945 (ε : ℝ) (s : ℕ) : Prop :=
  ∀ (γ : Type) [Fintype γ] (I : Ideal (MvPolynomial (γ ⊕ 𝒰.v185394) ℤ)) (h : MvPolynomial (γ ⊕ 𝒰.v185394) ℤ),
    w387040 I h s → w637907 𝒰 ε I h
end Descent

def w228603 : Prop := ∀ (P : w351061.Pair) (𝒰 : v249888 P), ∀ ε > (0 : ℝ), ∀ (γ : Type) [Fintype γ]
  (X : v386368) (c : γ → X.K) (ι : P.K →+* X.K) (T₀ : Fin X.s → P.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) → X.T = ι ∘ T₀ →
  IntermediateField.adjoin ℚ (Set.range (Sum.elim c (ι ∘ 𝒰.gen))) = ⊤ →
    ∃ (G₀ : Finset P.K) (G : Finset X.K) (e : ℕ), ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B : ℕ,
      ∀ (F : Type) [Field F] [NumberField F] (z₀ : v294081 P.K F) (z : v294081 X.K F),
        (∀ g ∈ G₀, g ∈ z₀.A) → (∀ g ∈ G, g ∈ z.A) → (∀ i, z.val (ι (𝒰.gen i)) = z₀.val (𝒰.gen i)) →
        (∀ j, ht (z.val (c j)) ≤ ρ * v563462 P z₀) → w899219 𝒰 ε ρ B z₀ →
          w739731 e (η * v563462 P z₀) fun i => z.val (X.T i)
def w329123 : Prop := ∀ (P : w351061.Pair) (𝒰 : v249888 P), ∀ ε > (0 : ℝ), ∀ s : ℕ,
  w456945 𝒰 ε s → ∀ (γ : Type) [Fintype γ] (I : Ideal (MvPolynomial (γ ⊕ 𝒰.v185394) ℤ))
    (h : MvPolynomial (γ ⊕ 𝒰.v185394) ℤ), I.IsPrime → w685947 I 𝒰.gen → h ∉ I → w387040 I h (s + 1) →
      ∃ h' ∉ I, w637907 𝒰 ε I h'
def w521228 : Prop := ∀ (P : w351061.Pair) (𝒰 : v249888 P), ∀ ε > (0 : ℝ), ∀ s : ℕ, w456945 𝒰 ε s
def w389554 : Prop := ∀ (P : w351061.Pair) (B : Type) [Fintype B] (u : B → Fin P.n → P.K),
  (∀ β i, u β i ≠ 0) → (∀ β, P.w965591 (u β) ≠ 0) → ∀ ε > (0 : ℝ),
    ∃ (G : Finset P.K) (B' : ℕ), ∀ (F : Type) [Field F] [NumberField F] (z : v294081 P.K F), (∀ g ∈ G, g ∈ z.A) →
      (∀ q : ℚ, (q : P.K) ∈ z.A) → ∀ a b,
        w449595 (fun β => z.val (P.w965591 (u β))) (fun β i => z.val (u β i)) a b ≤
          ε * logHeight (fun i => z.val (P.x i)) + finrank ℚ F * v088870 B' F

def w155274 : Prop := ∀ (F : Type) [Field F] [NumberField F], w067547 1 F = w697787 F ∧
  ∀ B : ℕ, 1 ≤ w067547 B F ∧ v088870 B F = B * w067547 B F ∧ ∀ B', B ≤ B' → w067547 B F ≤ w067547 B' F
def w727392 : Prop := v748001.w121183 → v748001.v304901 → v748001.w161598 → v861628 (· = 1) →
  v861628 fun _ => True
def w391917 : Prop := w362283 → w970938
def w272750 : Prop := w890842 → w287398
def w458346 : Prop := v756704.w124178 → v756704.w839990 → v756704.w486023 → w970938 → w287398 →
  w915604
def w394318 : Prop := w155274 → v621234.w456965 → v756704.w641554 → v756704.w124178 →
  (v861628 fun _ => True) → w116489
def w266647 : Prop := w155274 → v756704.w679521 → w116489 → v756704.w711889 → w915604 → w429776
def w144575 : Prop := w155274 → w972680.w016441 → w429776 → v477383
def w598364 : Prop := w155274 → v665907.w260402 → v665907.w402889 → v665907.w639977 →
  v910554 → v477383 → w228603
def w338617 : Prop := w155274 → v665907.w543407 → v665907.w164730 →
  v665907.w276880 → v665907.w700617 → w228603 → w329123
def w204316 : Prop := w155274 → w329123 → w521228
def w452511 : Prop := w155274 → v665907.w260402 → v665907.w402889 → v665907.w472291 → w521228 →
  w389554
def w266858 : Prop := w249830 → w874488.w203079 → w874488.w311242 → w874488.w739761 →
  w874488.w919304 → w389554 → w984376
def w029703 : Prop := w593466 → w984376 → w989021

end w439130.w906888.w487073
