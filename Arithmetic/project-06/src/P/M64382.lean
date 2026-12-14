import P.M07110
import P.M26219
import P.M63776

noncomputable section
namespace w439130.v810589.v534810
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Height Module w351061 V V.v756704 V.w618655 V.w618655.Field V.w618655.v477383
open w357961.w080701 (w702044)
open w439130.w966260.Core (v827334)
open Fintype (card)
variable (G : ℕ → ℕ)

def w423512 (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : v748001 γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e d g : ℕ) (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n → 𝒜.v961944 I →
    w666229 𝒜 I n k e → n + k + e + d + card γ + card σ + card ν + card ζ + card φ ≤ g → w420545 g 𝒜 →
    1 ≤ g * δ → C ≤ g → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ w649349 𝒜 I d e δ C r ρ

def w364346 : Prop := ∀ (γ Φ B ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype B] [Fintype ψ] [Nonempty ψ] [Fintype ζ] (s : ℕ)
  (𝓜 : v827334 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)) (β : ψ → Φ) (z : ψ → ζ → Option Φ) (n g : ℕ),
  w072041 𝓜 I → w233324 𝓜 I → w674945 g 𝓜 → 0 < n →
  ∃ D' ≤ G (g + n), ∀ k a : ℕ, ∃ e ≤ G (g + n + k + a), ∀ (p : ℕ) [Fact p.Prime], e < p →
    ∀ c : γ → WittVector p (w702044 p), w094771 I c → w521572 𝓜 β z p n k c →
      ∃ (m : ℕ) (A : Fin m → v129527 (w702044 p) fun _ : Fin s => n) (R : Fin m → ψ × Φ → v129527 (w702044 p) fun _ : ζ ⊕ Option Φ => n)
        (h : MvPolynomial (Fin s) (w702044 p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧
        (∀ i, A i ∈ w271546 p _ _ 1 e ∧ ∀ f, R i f ∈ w271546 p _ _ 1 e) ∧
        ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (w702044 p) S] T Θ (v : w300491 p Φ S),
          v621234.w884527 𝓜 (fun g => WittVector.map (algebraMap (w702044 p) S) (c g)) T Θ v →
          ∃ q : Fin m → S, (∀ i f, q i = w011551 (v (β f.1) ^ a * v f.2 ^ D') (R i f)
              (Sum.elim (fun j => (z f.1 j).elim 0 v) fun o => o.elim 1 v * v (𝓜.inv f.2))) ∧
            ev (w702044 p) _ T (w199037 p (fun _ : Fin s => n) _ h) = ∑ i, ev (w702044 p) _ T (A i) * q i

def w492253 : Prop := ∀ (g : ℕ) (X : v386368) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) (𝒢 : Finset X.K), v686540 g X y c w → w133511 g y 𝒢 → 0 < X.s →
    ∃ (Φ : Type) (_ : Fintype Φ) (𝓜 : v827334 γ X.s Φ Unit) (ϑ : X.K) (v : Φ → X.K) (A : Subring X.K) (hc : ∀ j, c j ∈ A)
      (w573381 : ∀ f, v f ∈ A), w674945 (G g) 𝓜 ∧ w854558 (G g) y ϑ ∧ (∀ f, w854558 (G g) y (v f)) ∧
      w072041 𝓜 (w972680.v064536 c) ∧ w233324 𝓜 (w972680.v064536 c) ∧ v621234.w884527 𝓜 c X.T ϑ v ∧
      (∀ x ∈ 𝒢, x = 0 ∨ ∃ f, v f = x) ∧
      ∀ (S : Type) [CommRing S] (c' : γ → S) T Θ (v' : Φ → S), w094771 (w972680.v064536 c) c' →
        v621234.w884527 𝓜 c' T Θ v' → ∃ χ : A →+* S, (∀ j, χ ⟨c j, hc j⟩ = c' j) ∧ ∀ f, χ ⟨v f, w573381 f⟩ = v' f

def w469054 (X : v386368) (S 𝒢 : Finset X.K) {ψ ζ : Type} (β : ψ → X.K) (z : ψ → ζ → X.K) (n k : ℕ) : Prop :=
  (∀ y ∈ S, y ∈ X.κ) ∧ ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : X.K → WittVector p (w702044 p),
    ∃ (m : ℕ) (R : Fin m → ψ → v129527 (w702044 p) fun _ : ζ => n), (∀ i f, R i f ∈ w271546 p _ _ 1 k) ∧
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (w702044 p) Ω] (A : Subring X.K) (χ : A →+* WittVector p Ω)
        (hβ : ∀ f, β f ∈ A) (hz : ∀ f j, z f j ∈ A) (hT : ∀ i, X.T i ∈ A), (∀ y ∈ 𝒢, y ∈ A) →
        (∀ y ∈ S, ∃ hy : y ∈ A, χ ⟨y, hy⟩ = WittVector.map (algebraMap (w702044 p) Ω) (c y)) →
        ∃ q : Fin m → Ω, (∀ i f, q i = w011551 (χ ⟨β f, hβ f⟩) (R i f) fun j => χ ⟨z f j, hz f j⟩) ∧
          (Function.Injective (ev (w702044 p) (fun _ : Fin X.s => n) fun i => χ ⟨X.T i, hT i⟩) → q ≠ 0)

def w005814 : Prop := ∀ (g : ℕ) (X : v386368) (τ γ ι ψ ζ : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  [Fintype ψ] [Fintype ζ] (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) (β : ψ → X.K) (z : ψ → ζ → X.K) (n k : ℕ)
  (S 𝒢 : Finset X.K), v686540 g X y c w → n + k + card ψ + card ζ ≤ g → w133511 g y S → w133511 g y 𝒢 →
    (∀ f, β f ≠ 0 ∧ w854558 g y (β f) ∧ ∀ j, w854558 g y (z f j)) → 0 < n → w469054 X S 𝒢 β z n k →
    ∃ 𝒢' : Finset X.K, w133511 (G g) y 𝒢' ∧ ∀ (E : Type) [Field E] [NumberField E] (g₁ g₂ : ℕ) (δ C r : ℝ),
      g + finrank ℚ E ≤ g₁ → 1 ≤ g₁ * δ → C ≤ g₁ → g₁ ≤ g₂ → 1 ≤ g₂ * r → ∀ (x : v294081 X.K E) (J : ℝ)
        (a : InfinitePlace E → ψ) (b : FinitePlace E → ψ), (∀ f ∈ 𝒢', f ∈ x.A) →
        G g₂ * (1 + Real.log |(discr E : ℝ)|) ≤ J → (∀ j, G g₂ * ht (x.val (c j)) ≤ J) → (∀ l, ht (x.val (w l)) ≤ C * J) →
        (∀ (v : FinitePlace E) j, v (x.val (z (b v) j)) ≤ 1) → (∀ (v : InfinitePlace E) j, v (x.val (z (a v) j)) ≤ 1) →
        δ * J ≤ w136331 (fun f => x.val (β f)) a b → w739731 (G g₁) (r * J) fun i => x.val (X.T i)

def w521223 : Prop := ∀ n d : ℕ, ∃ c ≤ G (n + d), ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type)
  [CommRing S] [Algebra K S] (x : η → WittVector p S) (g a : Fin d → η) (θ : WittVector p S),
    θ ^ d + ∑ j, x (g j) * θ ^ (j : ℕ) = 0 →
    let u := ((d : WittVector p S) * θ ^ (d - 1) + ∑ j, x (g j) * ((j : ℕ) * θ ^ ((j : ℕ) - 1))).coeff 0
    IsUnit u → ∀ j < n, u ^ (n * j * p ^ j) * (∑ i, x (a i) * θ ^ (i : ℕ)).coeff j ∈
      v748001.w714333 p K n (fun o : Option η => o.elim (WittVector.teichmuller p (θ.coeff 0)) x) (c * (p : ℝ) ^ (j + 1) / p ^ n)

def w142096 : Prop := ∀ n d k : ℕ, 0 < n → ∃ k' ≤ G (n + d + k), ∀ (p : ℕ) [Fact p.Prime], d < p → ∀ (η : Type) [Fintype η]
  (R : v129527 (w702044 p) fun _ : η => n), R ∈ w271546 p _ _ 1 k → ∃ R' : v129527 (w702044 p) fun _ : Fin d ⊕ η × Fin d => n,
    R' ∈ w271546 p _ _ 1 k' ∧ ∀ (Ω : Type) [Field Ω] [Algebra (w702044 p) Ω] (θ : Fin d → WittVector p Ω)
      (a : η × Fin d → WittVector p Ω),
      let g := ∏ s, (Polynomial.X - Polynomial.C (θ s))
      ∏ s, w011551 ((Polynomial.derivative g).eval (θ s) ^ (n ^ 2 * k)) R (fun l => ∑ j, a (l, j) * θ s ^ (j : ℕ)) =
        ev (w702044 p) _ (Sum.elim (fun j : Fin d => g.coeff j) a) R'

def w545832 : Prop := ∀ (g : ℕ) (X : v386368) (τ γ ι L : Type) [Fintype τ] [Fintype γ] [Fintype ι] [Field L]
  [Algebra X.K L] [FiniteDimensional X.K L] (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) (θ : L), v686540 g X y c w →
    finrank X.K L ≤ g → IntermediateField.adjoin X.K {θ} = ⊤ → w854558 g (algebraMap X.K L ∘ y) θ →
    ∀ a : Fin (finrank X.K L) → X.K, w854558 g (algebraMap X.K L ∘ y) (∑ j, a j • θ ^ (j : ℕ)) →
      ∀ j, w854558 (G g) y (a j)

def w417265 : Prop := ∀ (g : ℕ) (X : v386368) (τ γ ι L μ : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  [Field L] [Algebra X.K L] [FiniteDimensional X.K L] [Fintype μ] (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) (x : μ → L),
  v686540 g X y c w → card μ ≤ g → (∀ i, w854558 g (algebraMap X.K L ∘ y) (x i)) →
    (∃ (h : μ → L) (i₀ : μ), h i₀ = 1 ∧ ∑ i, h i * x i = 0 ∧ ∀ i, w854558 (G g) (algebraMap X.K L ∘ y) (h i) ∧
      ∃ q : Polynomial X.κ, q.Monic ∧ q.natDegree ≤ G g ∧ (∀ j, w854558 (G g) y (q.coeff j : X.K)) ∧
        (q.map X.κ.subtype).aeval (h i) = 0) ∨
    (∀ h : μ → L, (∀ i, ∃ q : Polynomial X.κ, q ≠ 0 ∧ (q.map X.κ.subtype).aeval (h i) = 0) → ∑ i, h i * x i = 0 → h = 0) ∧
    ∃ H : Finset L, w133511 (G g) (algebraMap X.K L ∘ y) H ∧ ∀ (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω]
      (z : v294081 L Ω), (∀ f ∈ H, f ∈ z.A) → (∀ j, z.val (algebraMap _ L (c j)) ∈ Set.range (algebraMap k Ω)) →
      AlgebraicIndependent k (fun i => z.val (algebraMap _ L (X.T i))) → LinearIndependent k fun i => z.val (x i)

def w814392 : Prop := ∀ (γ σ ν ζ φ ψ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
  [Fintype ψ] (𝒜 : v748001 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e p₀ d g : ℕ) (X : v386368) (L : Type)
  [Field L] [Algebra X.K L] (c : γ → X.K) (t : σ ⊕ ν → L) (ϑ : L)
  (τ γ' ι : Type) [Fintype τ] [Fintype γ'] [Fintype ι] (y : τ → X.K) (c₀ : γ' → X.K) (w : ι → X.K), v686540 g X y c₀ w →
    n + k + e + p₀ + d + card γ + card σ + card ν + card ζ + card φ + card ψ ≤ g → w420545 g 𝒜 →
    (∀ j, w854558 g y (c j)) → (∀ l, w854558 g (algebraMap X.K L ∘ y) (t l)) → w854558 g (algebraMap X.K L ∘ y) ϑ →
    0 < n → 0 < d → 𝒜.v961944 I → w103433 𝒜 I n k e p₀ →
    finrank X.K L = d → (∀ g, c g ∈ X.κ) → w094771 I c →
    let c' := fun g => algebraMap X.K L (c g)
    let β := fun f => w930919 c' t ϑ (𝒜.β f) / w021680 c' t 𝒜.D
    w930919 c' t ϑ 𝒜.W = 0 → w021680 c' t 𝒜.D ≠ 0 → (∀ f, β f ≠ 0) →
    (∀ H : MvPolynomial σ L, H.totalDegree ≤ e →
      (∀ α, ∃ q : Polynomial X.κ, q ≠ 0 ∧ (q.map X.κ.subtype).aeval (H.coeff α) = 0) →
      eval (fun l => t (.inl l)) H = 0 → H = 0) →
    ∀ κ : ψ → w289150 X.K L d fun f i => w930919 c' t ϑ (𝒜.z f i) / w021680 c' t 𝒜.D, (∀ j, (κ j).v668546 β (n * k) ≠ 0) →
      (∀ j i, w854558 g y ((κ j).w719260 i)) → ∃ k' ≤ G g, ∃ S 𝒢, w133511 (G g) y S ∧ w133511 (G g) y 𝒢 ∧
        w469054 X S 𝒢 (fun j => (κ j).w464261 β (n * k) (n ^ 3 * k)) (fun j => (κ j).w719260) n k'

def w687624 : Prop := ∀ d : ℕ, ∃ C ≤ (G d : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  (∀ (x : 𝓞 F) (m : ℕ), m ≠ 0 → ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
    ht (y : F) ≤ Real.log m + C * (1 + Real.log |(discr F : ℝ)|)) ∧
  ∀ (x : (F →+* ℂ) → ℂ) (L : ℝ), 0 ≤ L → (∀ τ, x (ComplexEmbedding.conjugate τ) = star (x τ) ∧ ‖x τ‖ ≤ 1) →
    ∃ y : F, (∀ τ : F →+* ℂ, ‖τ y - x τ‖ ≤ Real.exp (-L)) ∧ ht y ≤ L + C * (1 + Real.log |(discr F : ℝ)|)

def w195466 : Prop := ∀ (φ ζ : Type) [Fintype φ] [Fintype ζ] (d₀ N M g : ℕ) (C : ℝ), 0 < N →
  card φ + card ζ + d₀ + N + M ≤ g → C ≤ g → ∃ C' ≤ (G g : ℝ),
  ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), finrank ℚ F = d₀ →
    (∀ 𝔭 : Ideal (𝓞 E), 𝔭.IsMaximal → finrank E F ^ 2 < Ideal.absNorm 𝔭) → 1 ≤ J → Real.log |(discr F : ℝ)| ≤ C * J →
    (∀ f i, ht (z f i) ≤ C * J) → (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (w : InfinitePlace F) i, w (z (a w) i) ≤ 1) →
    ∃ (κ : Fin 3 → w289150 E F (finrank E F) z) (b' : FinitePlace E → Fin 3),
      (∀ j, (κ j).v668546 β N ≠ 0 ∧ ht (κ j).θ ≤ C' * J ∧ ∀ f, ht ((κ j).ε f) ≤ C' * J) ∧
      (∀ (v : FinitePlace E) i, v ((κ (b' v)).w719260 i) ≤ 1) ∧ (∀ (v : InfinitePlace E) i, v ((κ 0).w719260 i) ≤ 1) ∧
      w136331 β a b - M * Real.log |(discr F : ℝ)| - C' ≤ w136331 (fun j => (κ j).w464261 β N M) (fun _ => 0) b'

def w709635 : Prop := ∀ d₀ : ℕ, ∃ C ≤ (G d₀ : ℝ), ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra E F], finrank ℚ F = d₀ →
    (∀ (θ : F) (a : Fin (finrank E F) → E), IntermediateField.adjoin E {θ} = ⊤ →
      ∀ j, ht (a j) ≤ C * (1 + ht θ + ht (∑ i, a i • θ ^ (i : ℕ)))) ∧
    ∀ (s : Set E) (L : ℝ), 0 ≤ L → IntermediateField.adjoin ℚ s = ⊤ → (∀ y ∈ s, ht y ≤ L) →
      Real.log |(discr E : ℝ)| ≤ C * (1 + L)

def w221897 : Prop := ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : v750023 σ)
  (c : S.γ → F) (t : σ → F), card σ ≤ g → S.v074912 g → S.w588642 c t →
  (w536890 g (S.v456095 c t) → ∃ (S' : v750023 σ) (c' : S'.γ → F), S'.v074912 (G g) ∧ S'.w588642 c' t ∧
    Set.range c' = Set.range c ∧ (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card)) ∧
  ∀ r : ℝ, (w739731 g r fun i : S.T => t i) → ∃ (S' : v750023 σ) (c' : S'.γ → F), S'.v074912 (G g) ∧ S'.w588642 c' t ∧
    (∀ j, ∃ j', c' j' = c j) ∧ (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧ S'.T.card < S.T.card

def w393822 : Prop := ∀ G G', v383889 2 G G' → w221897 G → ∀ (g₀ : ℕ) (γ τ E : Type) [Fintype γ] [Fintype τ]
  [Field E] [NumberField E] (J : ℝ) (c : γ → E) (y : τ → E), card γ + card τ ≤ g₀ → (∀ j, G' g₀ * ht (c j) ≤ J) → 0 ≤ J →
    ¬ ∀ (g g' : ℕ) (r : ℝ) (S : v750023 τ) (c' : S.γ → E), g₀ ≤ g → g ≤ g' → G g' ≤ G' g₀ → 1 ≤ g' * r → S.v074912 g →
      S.w588642 c' y → (∀ j, ∃ j', c' j' = c j) → (∀ j', G g' * ht (c' j') ≤ J) →
      w536890 (G g) (S.v456095 c' y) ∨ w739731 (G g) (r * J) fun i : S.T => y i

def w078908 {γ σ ν ζ φ : Type} (𝒜 : v748001 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (d e B : ℕ) (δ C r ρ : ℝ)
    (good : ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → good F →
    ∀ (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
      1 ≤ ρ * J → Real.log |(discr F : ℝ)| ≤ C * J → w094771 I c → (∀ g, ht (c g) ≤ ρ * J) → (∀ l, ht (t l) ≤ C * J) →
      ht ϑ ≤ C * J → w021680 c t 𝒜.D ≠ 0 → w930919 c t ϑ 𝒜.W = 0 → (∀ f, w930919 c t ϑ (𝒜.β f) ≠ 0) →
      (∀ (w : FinitePlace F) i, w (w930919 c t ϑ (𝒜.z (b w) i) / w021680 c t 𝒜.D) ≤ 1) →
      (∀ (v : InfinitePlace F) i, v (w930919 c t ϑ (𝒜.z (a v) i) / w021680 c t 𝒜.D) ≤ 1) →
      δ * J + B * Real.log |(discr F : ℝ)| ≤ w136331 (fun f => w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D) a b →
      w739731 e (r * J) fun l => t (.inl l)

def w927900 (g : ℕ) {γ : Type} (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∃ s : Set (MvPolynomial γ ℤ), (∀ f ∈ s, v992012 g f) ∧ I = Ideal.span s

def w371252 (good : ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : v748001 γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e p₀ d g : ℕ) (δ C r : ℝ), 0 < n → 0 < k → 𝒜.v961944 I →
    w103433 𝒜 I n k e p₀ → n + k + e + p₀ + d + card γ + card σ + card ν + card ζ + card φ ≤ g → w420545 g 𝒜 → w927900 g I →
    1 ≤ g * δ → C ≤ g → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ w078908 𝒜 I d e (n ^ 3 * k) δ C r ρ good

def w690355 : Prop := ∀ G G', Lift G G' → w134138 G → w583528 G → w341158 G →
  w709533 G → w332159 G → w423512 G' (· = 1)
def w033768 : Prop := ∀ G G', Lift G G' → w308684 G → w029875 G → w923546 G →
  w423512 G (· = 1) → w423512 G' fun _ => True
def w187893 : Prop := ∀ G G', Lift G G' → w308684 G → w221508 G → w527589 G →
  w364346 G'
def w132936 : Prop := ∀ G G', Lift G G' → v074912.v602443 G → w352047 G → w492253 G'
def w605696 : Prop := ∀ G G', Lift G G' → v074912.v602443 G → w632519 G → w492253 G →
  w364346 G → (w423512 G fun _ => True) → w005814 G'
def w895491 : Prop := ∀ G G', v383889 1 G G' → w973198 G → v074912.v602443 G → w617428 G →
  w521223 G' ∧ w142096 G' ∧ w545832 G' ∧ w417265 G' ∧ w687624 G' ∧ w195466 G' ∧
    w709635 G' ∧ w221897 G'
def w996695 : Prop := ∀ G G', Lift G G' → v074912.v602443 G → w142096 G → w545832 G →
  w417265 G → w814392 G'
def w678041 : Prop := w393822 → ∀ G G', v383889 3 G G' → v074912.v602443 G →
  V.w214750.v518328.w810085 G → w115746 G → w659887 G →
  w632519 G → w332159 G → w005814 G → w814392 G → w545832 G →
  w417265 G → w195466 G → w709635 G → w855058 G w221897 → w371252 G' w280684
def w679567 : Prop := ∀ G G', Lift G G' → w371252 G w280684 → w371252 G' fun _ _ _ => True

end w439130.v810589.v534810
