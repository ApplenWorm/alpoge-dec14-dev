import P.M74411
import P.M23488

section

noncomputable section
namespace w439130.V
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w351061
open w439130.w966260.Core (v827334)

def w021680 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) : MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim c x)

def w930919 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S := a.eval₂ (w021680 c x) Θ

def w094771 {γ S : Type} [CommRing S] (I : Ideal (MvPolynomial γ ℤ)) (c : γ → S) : Prop :=
  ∀ g ∈ I, aeval c g = 0

def w739731 {σ F : Type} [Field F] [NumberField F] (e : ℕ) (r : ℝ) (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ r) ∧ eval t H = 0

def w136331 {F φ : Type} [Field F] [NumberField F] (β : φ → F) (a : InfinitePlace F → φ)
    (b : FinitePlace F → φ) :
    ℝ := -(∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) + ∑ᶠ w : FinitePlace F,
        Real.log (w (β (b w))))

structure v748001 (γ ι ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  z : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  β : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  monic : W.Monic

namespace v748001
variable {γ σ ν ζ φ : Type} (𝒜 : v748001 γ (σ ⊕ ν) ζ φ)

def v961944 (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∀ (S : Type) [Field S] (c : γ → S) (x : σ ⊕ ν → S) (Θ : S),
  w094771 I c → w021680 c x 𝒜.D ≠ 0 → w930919 c x Θ 𝒜.W = 0 →
      w930919 c x Θ (Polynomial.derivative 𝒜.W) ≠ 0

def w042895 (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (w080701.w702044 p)) (f : φ)
    (Q₀ : v129527 (w080701.w702044 p) fun _ : σ => n) (R : v129527 (w080701.w702044 p) fun _ : ζ => n) : Prop :=
  ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (w080701.w702044 p) S] (x : w300491 p (σ ⊕ ν) S)
      (Θ β : WittVector p S)
    (Z : w300491 p ζ S), let c' := fun g => WittVector.map (algebraMap (w080701.w702044 p) S) (c g)
    (w021680 c' x 𝒜.D).coeff 0 ≠ 0 → w930919 c' x Θ 𝒜.W = 0 →
    (∀ i, w021680 c' x 𝒜.D * Z i = w930919 c' x Θ (𝒜.z f i)) → w021680 c' x 𝒜.D * β =
        w930919 c' x Θ (𝒜.β f) →
    ev (w080701.w702044 p) _ (fun l => x (.inl l)) Q₀ =
        β.coeff 0 ^ p ^ (n - 1) * ev (w080701.w702044 p) _ Z R

def w026080 (I : Ideal (MvPolynomial γ ℤ)) (n k e : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : γ → WittVector p (w080701.w702044 p), w094771 I c →
    ∃ (m : ℕ) (Q A : Fin m → v129527 (w080701.w702044 p) fun _ : σ => n)
        (R : Fin m → φ → v129527 (w080701.w702044 p) fun _ : ζ => n)
      (h : MvPolynomial σ (w080701.w702044 p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ w199037 p _ _ h = ∑ i,
          A i * Q i ∧
      ∀ i, A i ∈ w271546 p _ _ 1 k ∧ ∀ f, R i f ∈ w271546 p _ _ 1 k ∧ 𝒜.w042895 p n c f (Q i) (R i f)

end v748001

def w072041 {γ Φ B : Type} {s : ℕ} (𝓜 : v827334 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S), w094771 I c →
    IsUnit (w021680 c T 𝓜.dl) → w930919 c T Θ 𝓜.W = 0 →
        (∀ f, w021680 c T 𝓜.dl * v f = w930919 c T Θ (𝓜.el f)) →
    IsUnit (w930919 c T Θ (Polynomial.derivative 𝓜.W)) ∧ (∀ f, v f * v (𝓜.inv f) = 1) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.w353116 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, w021680 c (𝓜.arg v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * w021680 c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) * w021680 c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      v (𝓜.w353116 β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.w353116 (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))

def w233324 {γ Φ B : Type} {s : ℕ} (𝓜 : v827334 γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∃ a a' b e : Φ, ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S),
      w094771 I c →
    IsUnit (w021680 c T 𝓜.dl) → w930919 c T Θ 𝓜.W = 0 →
        (∀ f, w021680 c T 𝓜.dl * v f = w930919 c T Θ (𝓜.el f)) →
    v a - v a' = Θ ∧ v b * w021680 c T 𝓜.dl = 1 ∧
        v e * w930919 c T Θ (Polynomial.derivative 𝓜.W) = 1

end w439130.V
