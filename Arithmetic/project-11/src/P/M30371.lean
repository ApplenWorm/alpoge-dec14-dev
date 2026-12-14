import P.M24945
import P.M93817

noncomputable section

namespace w403962

open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w759676
open _root_.w351061 (ht)

def w002467 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) :
    MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim c x)

def w678977 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S :=
  a.eval₂ (w002467 c x) Θ

def w215010 {γ S : Type} [CommRing S] (I : Ideal (MvPolynomial γ ℤ)) (c : γ → S) :
    Prop :=
  ∀ g ∈ I, aeval c g = 0

def w764877 {σ F : Type} [Field F] [NumberField F] (e : ℕ) (r : ℝ) (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ r) ∧
    eval t H = 0

def w136331 {F φ : Type} [Field F] [NumberField F] (β : φ → F) (a : InfinitePlace F → φ)
    (b : FinitePlace F → φ) : ℝ :=
  -(∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) +
    ∑ᶠ w : FinitePlace F, Real.log (w (β (b w))))

structure w413887 (γ ι ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  z : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  β : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  monic : W.Monic

namespace w413887

variable {γ σ ν ζ φ : Type} (𝒜 : w413887 γ (σ ⊕ ν) ζ φ)

def w940079 (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∀ (S : Type) [Field S] (c : γ → S) (x : σ ⊕ ν → S) (Θ : S), w215010 I c →
    w002467 c x 𝒜.D ≠ 0 → w678977 c x Θ 𝒜.W = 0 →
    w678977 c x Θ (Polynomial.derivative 𝒜.W) ≠ 0

def w215566 (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (w080701.w702044 p)) (f : φ)
    (Q₀ : v129527 (w080701.w702044 p) fun _ : σ => n) (R : v129527 (w080701.w702044 p) fun _ : ζ => n) : Prop :=
  ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (w080701.w702044 p) S] (x : w300491 p (σ ⊕ ν) S)
    (Θ β : WittVector p S) (Z : w300491 p ζ S),
    let c' := fun g => WittVector.map (algebraMap (w080701.w702044 p) S) (c g)
    (w002467 c' x 𝒜.D).coeff 0 ≠ 0 → w678977 c' x Θ 𝒜.W = 0 →
    (∀ i, w002467 c' x 𝒜.D * Z i = w678977 c' x Θ (𝒜.z f i)) →
    w002467 c' x 𝒜.D * β = w678977 c' x Θ (𝒜.β f) →
    ev (w080701.w702044 p) _ (fun l => x (.inl l)) Q₀ =
      β.coeff 0 ^ p ^ (n - 1) * ev (w080701.w702044 p) _ Z R

def w026080 (I : Ideal (MvPolynomial γ ℤ)) (n k e : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : γ → WittVector p (w080701.w702044 p),
    w215010 I c →
    ∃ (m : ℕ) (Q A : Fin m → v129527 (w080701.w702044 p) fun _ : σ => n)
      (R : Fin m → φ → v129527 (w080701.w702044 p) fun _ : ζ => n) (h : MvPolynomial σ (w080701.w702044 p)),
      h ≠ 0 ∧ h.totalDegree ≤ e ∧ w199037 p _ _ h = ∑ i, A i * Q i ∧
      ∀ i, A i ∈ w271546 p _ _ 1 k ∧ ∀ f, R i f ∈ w271546 p _ _ 1 k ∧ 𝒜.w215566 p n c f (Q i) (R i f)

def w807987 (I : Ideal (MvPolynomial γ ℤ)) (d e : ℕ) (δ C : ℝ) : Prop :=
  ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
      1 + Real.log |(discr F : ℝ)| ≤ ρ * J → w215010 I c →
      (∀ g, ht (c g) ≤ ρ * J) →
      (∀ l, ht (t l) ≤ C * J) → ht ϑ ≤ C * J → w002467 c t 𝒜.D ≠ 0 →
      w678977 c t ϑ 𝒜.W = 0 → (∀ f, w678977 c t ϑ (𝒜.β f) ≠ 0) →
      (∀ (w : FinitePlace F) i,
        w (w678977 c t ϑ (𝒜.z (b w) i) / w002467 c t 𝒜.D) ≤ 1) →
      (∀ (v : InfinitePlace F) i,
        v (w678977 c t ϑ (𝒜.z (a v) i) / w002467 c t 𝒜.D) ≤ 1) →
      δ * J ≤ w136331 (fun f => w678977 c t ϑ (𝒜.β f) / w002467 c t 𝒜.D) a b →
      w764877 e (r * J) fun l => t (.inl l)

end w413887

def w247065 (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
    (𝒜 : w413887 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e d : ℕ),
    q 𝒜.W.natDegree → 0 < n → 𝒜.w940079 I → 𝒜.w026080 I n k e →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, 𝒜.w807987 I d e δ C

def w472808 {γ Φ B : Type} {s : ℕ} (𝓜 : w972680 γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S),
    w215010 I c →
    IsUnit (w002467 c T 𝓜.dl) → w678977 c T Θ 𝓜.W = 0 →
    (∀ f, w002467 c T 𝓜.dl * v f = w678977 c T Θ (𝓜.el f)) →
    IsUnit (w678977 c T Θ (Polynomial.derivative 𝓜.W)) ∧ (∀ f, v f * v (𝓜.inv f) = 1) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.w353116 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, w002467 c (𝓜.w053453 v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * w002467 c (𝓜.w053453 v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) *
          w002467 c (𝓜.w053453 v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      v (𝓜.w353116 β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.w353116 (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))

def w402444 {γ Φ B : Type} {s : ℕ} (𝓜 : w972680 γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∃ a a' b e : Φ, ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S),
    w215010 I c → IsUnit (w002467 c T 𝓜.dl) → w678977 c T Θ 𝓜.W = 0 →
    (∀ f, w002467 c T 𝓜.dl * v f = w678977 c T Θ (𝓜.el f)) →
    v a - v a' = Θ ∧ v b * w002467 c T 𝓜.dl = 1 ∧
      v e * w678977 c T Θ (Polynomial.derivative 𝓜.W) = 1

def w429776 (𝒟 : Set ℕ) : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : w972680 γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)), 0 < s → w472808 𝓜 I → w402444 𝓜 I →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ, ∀ d ∈ 𝒟, ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F),
          1 + Real.log |(discr F : ℝ)| ≤ ρ * J → w215010 I c →
          (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
          (∀ f, ht (v f) ≤ C * J) →
          w002467 c t 𝓜.dl ≠ 0 → w678977 c t ϑ 𝓜.W = 0 →
          (∀ f, w002467 c t 𝓜.dl * v f = w678977 c t ϑ (𝓜.el f)) →
          ∀ a b, δ * d * J ≤
              w439130.V.w449595 (fun β => (v (𝓜.w353116 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b →
            w764877 e (r * J) t

def w384458 : Prop := ∀ 𝒟, w429776 𝒟 → w236032 𝒟

end w403962
