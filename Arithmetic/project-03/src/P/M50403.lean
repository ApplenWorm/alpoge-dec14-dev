import P.M49831
import P.M77135

noncomputable section
namespace w439130.v810589
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w351061 V
open w357961.w080701 (w702044)
open w439130.w966260.Core (v827334)

def w011551 {p : ℕ} [Fact p.Prime] {n : ℕ} {ζ S : Type} [CommRing S] [Algebra (w702044 p) S] (β : WittVector p S)
    (R : v129527 (w702044 p) fun _ : ζ => n) (z : w300491 p ζ S) : S := β.coeff 0 ^ p ^ (n - 1) * ev (w702044 p) _ z R

def w666229 {γ σ ν ζ φ : Type} (𝒜 : v748001 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : γ → WittVector p (w702044 p), w094771 I c →
    ∃ (m : ℕ) (A : Fin m → v129527 (w702044 p) fun _ : σ => n) (R : Fin m → φ → v129527 (w702044 p) fun _ : ζ => n)
      (h : MvPolynomial σ (w702044 p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ (∀ i, A i ∈ w271546 p _ _ 1 k ∧ ∀ f, R i f ∈ w271546 p _ _ 1 k) ∧
      ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (w702044 p) S] (x : w300491 p (σ ⊕ ν) S) (Θ : WittVector p S)
        (β : φ → WittVector p S) (Z : φ → w300491 p ζ S), let c' := fun g => WittVector.map (algebraMap (w702044 p) S) (c g)
        (w021680 c' x 𝒜.D).coeff 0 ≠ 0 → w930919 c' x Θ 𝒜.W = 0 →
        (∀ f i, w021680 c' x 𝒜.D * Z f i = w930919 c' x Θ (𝒜.z f i)) →
        (∀ f, w021680 c' x 𝒜.D * β f = w930919 c' x Θ (𝒜.β f)) →
        ∃ q : Fin m → S, (∀ i f, q i = w011551 (β f) (R i f) (Z f)) ∧
          ev (w702044 p) _ (fun l => x (.inl l)) (w199037 p (fun _ : σ => n) _ h) =
            ∑ i, ev (w702044 p) _ (fun l => x (.inl l)) (A i) * q i

def w600482 (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : v748001 γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e d : ℕ), q 𝒜.W.natDegree → 0 < n → 𝒜.v961944 I → w666229 𝒜 I n k e →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, 𝒜.w150162 I d e δ C
def w415767 : Prop := w922935 → w600482 (· = 1)
def w650421 : Prop := w600482 (· = 1) → w600482 fun _ => True

def w623879 : Prop := ∀ (γ Φ B : Type) (s : ℕ) (𝓜 : v827334 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)), w072041 𝓜 I →
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (w702044 p)) (Q : v129527 (w702044 p) fun _ : Φ => n), w094771 I c →
    (∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (w702044 p) S] T Θ (v : w300491 p Φ S),
      v621234.w884527 𝓜 (fun g => WittVector.map (algebraMap (w702044 p) S) (c g)) T Θ v → ev (w702044 p) _ v Q = 0) →
    ∀ (S : Type) [CommRing S] [Algebra (w702044 p) S] T Θ (v : w300491 p Φ S),
      v621234.w884527 𝓜 (fun g => WittVector.map (algebraMap (w702044 p) S) (c g)) T Θ v → ev (w702044 p) _ v Q = 0

def w521572 {γ Φ B ψ ζ : Type} {s : ℕ} (𝓜 : v827334 γ s Φ B) (β : ψ → Φ) (z : ψ → ζ → Option Φ)
    (p : ℕ) [Fact p.Prime] (n k : ℕ) (c : γ → WittVector p (w702044 p)) : Prop :=
  ∃ (m : ℕ) (R : Fin m → ψ → v129527 (w702044 p) fun _ : ζ => n), (∀ i f, R i f ∈ w271546 p _ _ 1 k) ∧
    ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (w702044 p) S] T Θ (v : w300491 p Φ S),
      v621234.w884527 𝓜 (fun g => WittVector.map (algebraMap (w702044 p) S) (c g)) T Θ v →
      ∃ q : Fin m → S, (∀ i f, q i = w011551 (v (β f)) (R i f) fun j => (z f j).elim 0 v) ∧
        (Function.Injective (ev (w702044 p) (fun _ : Fin s => n) T) → q ≠ 0)

def w554664 : Prop := ∀ (γ Φ B ψ ζ : Type) [Fintype Φ] [Fintype ψ] [Nonempty ψ] [Fintype ζ] (s : ℕ)
  (𝓜 : v827334 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)) (β : ψ → Φ) (z : ψ → ζ → Option Φ) (n : ℕ),
  w072041 𝓜 I → w233324 𝓜 I → 0 < n → ∃ D' : ℕ, ∀ k a : ℕ, ∃ e : ℕ, ∀ (p : ℕ) [Fact p.Prime], e < p →
    ∀ c : γ → WittVector p (w702044 p), w094771 I c → w521572 𝓜 β z p n k c →
      ∃ (m : ℕ) (A : Fin m → v129527 (w702044 p) fun _ : Fin s => n) (R : Fin m → ψ × Φ → v129527 (w702044 p) fun _ : ζ ⊕ Option Φ => n)
        (h : MvPolynomial (Fin s) (w702044 p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧
        (∀ i, A i ∈ w271546 p _ _ 1 e ∧ ∀ f, R i f ∈ w271546 p _ _ 1 e) ∧
        ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (w702044 p) S] T Θ (v : w300491 p Φ S),
          v621234.w884527 𝓜 (fun g => WittVector.map (algebraMap (w702044 p) S) (c g)) T Θ v →
          ∃ q : Fin m → S, (∀ i f, q i = w011551 (v (β f.1) ^ a * v f.2 ^ D') (R i f)
              (Sum.elim (fun j => (z f.1 j).elim 0 v) fun o => o.elim 1 v * v (𝓜.inv f.2))) ∧
            ev (w702044 p) _ T (w199037 p (fun _ : Fin s => n) _ h) = ∑ i, ev (w702044 p) _ T (A i) * q i
def w273823 : Prop :=
  w623879 → v621234.w678160 → v621234.w309416 → v621234.w552280 → w554664

def w275534 (X : v386368) {ψ ζ : Type} (β : ψ → X.K) (z : ψ → ζ → X.K) (n k : ℕ) : Prop :=
  ∃ (S G : Finset X.K), (∀ y ∈ S, y ∈ X.κ) ∧ ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : X.K → WittVector p (w702044 p),
    ∃ (m : ℕ) (R : Fin m → ψ → v129527 (w702044 p) fun _ : ζ => n), (∀ i f, R i f ∈ w271546 p _ _ 1 k) ∧
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (w702044 p) Ω] (A : Subring X.K) (χ : A →+* WittVector p Ω)
        (hβ : ∀ f, β f ∈ A) (hz : ∀ f j, z f j ∈ A) (hT : ∀ i, X.T i ∈ A), (∀ y ∈ G, y ∈ A) →
        (∀ y ∈ S, ∃ hy : y ∈ A, χ ⟨y, hy⟩ = WittVector.map (algebraMap (w702044 p) Ω) (c y)) →
        ∃ q : Fin m → Ω, (∀ i f, q i = w011551 (χ ⟨β f, hβ f⟩) (R i f) fun j => χ ⟨z f j, hz f j⟩) ∧
          (Function.Injective (ev (w702044 p) (fun _ : Fin X.s => n) fun i => χ ⟨X.T i, hT i⟩) → q ≠ 0)

def w308432 : Prop := ∀ (X : v386368) (ψ ζ : Type) [Fintype ψ] [Fintype ζ] (β : ψ → X.K) (z : ψ → ζ → X.K)
  (n k : ℕ), 0 < n → (∀ f, β f ≠ 0) → w275534 X β z n k →
    ∃ S G : Finset X.K, (∀ y ∈ S, y ∈ X.κ) ∧ ∀ δ > (0 : ℝ), ∀ (C : ℝ) (d : ℕ), ∃ e : ℕ, ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (E : Type) [Field E] [NumberField E], finrank ℚ E = d → ∀ (y : v294081 X.K E) (J : ℝ) (a : InfinitePlace E → ψ)
        (b : FinitePlace E → ψ), (∀ g ∈ G, g ∈ y.A) → 1 + Real.log |(discr E : ℝ)| ≤ ρ * J →
        (∀ g ∈ S, ht (y.val g) ≤ ρ * J) → (∀ g ∈ G, ht (y.val g) ≤ C * J) →
        (∀ (w : FinitePlace E) j, w (y.val (z (b w) j)) ≤ 1) → (∀ (w : InfinitePlace E) j, w (y.val (z (a w) j)) ≤ 1) →
        δ * J ≤ w136331 (fun f => y.val (β f)) a b → w739731 e (r * J) fun i => y.val (X.T i)
def w985278 : Prop := ∀ (X : v386368) (γ : Type) (c : γ → X.K) (G : Finset X.K), 0 < X.s →
  X.κ = IntermediateField.adjoin ℚ (Set.range c) → ∃ (Φ : Type) (_ : Fintype Φ) (𝓜 : v827334 γ X.s Φ Unit) (ϑ : X.K)
    (v : Φ → X.K) (A : Subring X.K) (hc : ∀ j, c j ∈ A) (w573381 : ∀ f, v f ∈ A),
    w072041 𝓜 (w972680.v064536 c) ∧ w233324 𝓜 (w972680.v064536 c) ∧ v621234.w884527 𝓜 c X.T ϑ v ∧
    (∀ g ∈ G, g = 0 ∨ ∃ f, v f = g) ∧
    ∀ (S : Type) [CommRing S] (c' : γ → S) T Θ (v' : Φ → S), w094771 (w972680.v064536 c) c' →
      v621234.w884527 𝓜 c' T Θ v' → ∃ χ : A →+* S, (∀ j, χ ⟨c j, hc j⟩ = c' j) ∧ ∀ f, χ ⟨v f, w573381 f⟩ = v' f
def w818224 : Prop :=
  w985278 → w554664 → v756704.w124178 → (w600482 fun _ => True) → w308432

end w439130.v810589
