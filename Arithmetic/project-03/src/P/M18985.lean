module
public import P.M67441
public import P.M41403

@[expose] public section

noncomputable section
namespace w439130.V.v756704
open w357961 w357961.w560388.w846893 NumberField Module w351061 Height
open w439130.w966260.Core (v827334)
open w439130.w966260.w738162 (w875186)

structure v943885 (Φ B : Type) (s : ℕ) where
  frame : B
  top : Φ
  side : Bool
  e : Fin s → ℤ
  ε : ℕ
  N : ℕ

abbrev v298554 (Φ : Type) (s : ℕ) : Type := Option Φ ⊕ Option (Fin s) ⊕ Fin s

namespace v943885
variable {γ Φ B : Type} {s : ℕ} (𝓜 : v827334 γ s Φ B) (κ : v943885 Φ B s)

def w719260 {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : v298554 Φ s → S :=
  Sum.elim (fun o => o.elim 1 v * v (𝓜.inv κ.top))
    (Sum.elim (fun o => o.elim (u κ.side : S) fun i => v (𝓜.fr κ.frame i) * (u κ.side ^ (-κ.e i) : Sˣ))
      fun i => v (𝓜.inv (𝓜.fr κ.frame i)) * (u κ.side ^ (κ.e i + κ.ε) : Sˣ))

def w464261 (l D : ℕ) {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : S :=
  v (𝓜.w353116 κ.frame) ^ l * v κ.top ^ D * ((u κ.side)⁻¹ ^ κ.N : Sˣ)

def v732368 (l c W A : ℕ) : Prop := (∀ i, (κ.e i).natAbs ≤ A) ∧
  ((κ.e = 0 ∧ κ.ε = 0 ∧ κ.N = 0) ∨ (κ.e ≠ 0 ∧ κ.ε = 0 ∧ κ.N = min (l + c + ∑ i, (κ.e i).natAbs) W) ∨
    (κ.ε = 1 ∧ κ.N = W))

def w042895 (l D : ℕ) (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (w080701.w702044 p))
    (Q : v129527 (w080701.w702044 p) fun _ : Fin s => n) (R : v129527 (w080701.w702044 p) fun _ : v298554 Φ s => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (w080701.w702044 p) S] (T : w300491 p (Fin s) S) (Θ : WittVector p S) (v : w300491 p Φ S)
    (u : Bool → (WittVector p S)ˣ), let c' := fun g => WittVector.map (algebraMap (w080701.w702044 p) S) (c g)
    IsUnit (w021680 c' T 𝓜.dl) → w930919 c' T Θ 𝓜.W = 0 →
    (∀ f, w021680 c' T 𝓜.dl * v f = w930919 c' T Θ (𝓜.el f)) →
    ev (w080701.w702044 p) _ T Q =
      (κ.w464261 𝓜 l D v u).coeff 0 ^ p ^ (n - 1) * ev (w080701.w702044 p) _ (κ.w719260 𝓜 v u) R
end v943885

def w517946 {γ Φ B Λ 𝒜 : Type} {s g ρ : ℕ} [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] (𝓜 : v827334 γ s Φ B) (c : γ → Λ)
    (M : w875186 Λ 𝒜 s g ρ Φ B) : Prop :=
  M.fr = 𝓜.fr ∧ M.root = 𝓜.root ∧ (∀ β, M.v054334 β = M.gen (𝓜.w353116 β)) ∧
    ∀ (S : Type) [CommRing S] (τ : Λ →+* S) (T : Fin s → S) (Θ : S) (v : Φ → S),
      IsUnit (w021680 (τ ∘ c) T 𝓜.dl) → w930919 (τ ∘ c) T Θ 𝓜.W = 0 →
      (∀ f, w021680 (τ ∘ c) T 𝓜.dl * v f = w930919 (τ ∘ c) T Θ (𝓜.el f)) →
      ∃ χ : 𝒜 →+* S, (∀ a, χ (algebraMap Λ 𝒜 a) = τ a) ∧ ∀ f, χ (M.gen f) = v f

def w138618 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : v827334 γ s Φ B),
  ∃ g ρ : ℕ, ∀ I : Ideal (MvPolynomial γ ℤ), w072041 𝓜 I → ∀ (Λ : Type) [CommRing Λ] (c : γ → Λ), w094771 I c →
    ∃ (𝒜 : Type) (_ : CommRing 𝒜) (_ : Algebra Λ 𝒜) (M : w875186 Λ 𝒜 s g ρ Φ B), w517946 𝓜 c M

def w664717 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : v827334 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
  w072041 𝓜 I → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (w080701.w702044 p)), w094771 I c →
  ∀ (𝒜 : Type) [CommRing 𝒜] [Algebra (WittVector p (w080701.w702044 p)) 𝒜] (g ρ : ℕ)
    (M : w875186 (WittVector p (w080701.w702044 p)) 𝒜 s g ρ Φ B), w517946 𝓜 c M →
  ∀ (l m D k : ℕ) (Q : v129527 (w080701.w702044 p) fun _ : Fin s => m + 1) (κ : v943885 Φ B s),
    M.w615009 p (w080701.w702044 p) (RingHom.id _) l m (D * p ^ m) (k * p ^ m) Q κ.frame κ.e κ.ε (κ.N * p ^ m) →
    ∃ R, R ∈ w271546 p _ _ 1 (D + k : ℕ) ∧ κ.w042895 𝓜 l D p (m + 1) c Q R

def w641554 : Prop := ∀ (γ Φ B : Type) (s : ℕ) (𝓜 : v827334 γ s Φ B) (φ : Type) [Fintype φ] (κ : φ → v943885 Φ B s)
  (l D : ℕ), ∃ 𝒜 : v748001 γ (Fin s ⊕ Bool) (v298554 Φ s) φ,
    (∀ I, w072041 𝓜 I → 𝒜.v961944 I) ∧
    (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (w080701.w702044 p)) (f : φ) Q R,
      (κ f).w042895 𝓜 l D p n c Q R → 𝒜.w042895 p n c f Q R) ∧
    ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ),
      w021680 c t 𝓜.dl ≠ 0 → w930919 c t ϑ 𝓜.W = 0 → (∀ f, w021680 c t 𝓜.dl * v f = w930919 c t ϑ (𝓜.el f)) →
      let x : Fin s ⊕ Bool → F := Sum.elim t fun j => u j
      w021680 c x 𝒜.D ≠ 0 ∧ w930919 c x ϑ 𝒜.W = 0 ∧
        (∀ f i, w930919 c x ϑ (𝒜.z f i) / w021680 c x 𝒜.D = (κ f).w719260 𝓜 v u i) ∧
        ∀ f, w930919 c x ϑ (𝒜.β f) / w021680 c x 𝒜.D = (κ f).w464261 𝓜 l D v u

def w711889 : Prop := ∀ (Φ B : Type) [Fintype Φ] [Fintype B] (s l c W A : ℕ),
  {κ : v943885 Φ B s | κ.v732368 l c W A}.Finite

def w124178 : Prop := ∀ (F : Type) [Field F] [NumberField F] (Φ : Type) [Fintype Φ] (v : Φ → F)
  (a : InfinitePlace F → Φ) (b : FinitePlace F → Φ),
  (Function.support fun w : FinitePlace F => Real.posLog (w (v (b w)))).Finite ∧
    ∑ w : InfinitePlace F, w.mult * Real.posLog (w (v (a w))) + ∑ᶠ w : FinitePlace F, Real.posLog (w (v (b w))) ≤
      ∑ f, logHeight₁ (v f)

def w839990 : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : FinitePlace F),
  2 ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧
    ∀ x : F, x ≠ 0 → ∃ e : ℤ, w x = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ (-e)

def w182898 : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ q : FinitePlace F → ℕ,
  (∀ w, (q w).Prime ∧ q w ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧ w (q w : F) ≤ (q w : ℝ)⁻¹ ∧
    (∀ q' : ℕ, q'.Prime → q' ≠ q w → w (q' : F) = 1) ∧
    (¬ (q w : ℤ) ∣ discr F → w (q w : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹)) ∧
  ∀ (m : ℕ) (S : Finset (FinitePlace F)), m ≠ 0 → ∑ w ∈ S, -Real.log (w (m : F)) ≤ finrank ℚ F * Real.log m

def w970938 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ) (A : ℕ), 0 < A →
  (Function.support n).Finite → (∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : ℕ) (S : Finset (FinitePlace F)), u ≠ 0 ∧ Real.log u ≤ 2 * ∑ᶠ w, n w ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ finrank ℚ F * (2 * (∑ᶠ w, n w) / A + Real.log |(discr F : ℝ)|)

def w486023 : Prop := ∀ (γ Φ B : Type) (s : ℕ) (𝓜 : v827334 γ s Φ B) (l D c W A : ℕ) (F : Type) [Field F]
  (w : AbsoluteValue F ℝ) (v : Φ → F) (u : Bool → Fˣ) (β : B) (f : Φ) (j : Bool), (∀ g, v g * v (𝓜.inv g) = 1) →
  (∀ g, w (v g) ≤ w (v f)) → w (u j : F) ≤ 1 →
  (w (u j : F) < 1 → Real.log (w (v f)) ≤ A * -Real.log (w (u j : F)) → ∃ κ : v943885 Φ B s, κ.v732368 l c W A ∧
    (∀ i, w (κ.w719260 𝓜 v u i) ≤ 1) ∧ Real.log (w (κ.w464261 𝓜 l D v u)) ≤
      l * Real.log (w (v (𝓜.w353116 β))) + D * Real.log (w (v f)) + W * -Real.log (w (u j : F))) ∧
  ((∀ i, w (v (𝓜.fr β i)) = 1) → ∃ κ : v943885 Φ B s, κ.v732368 l c W A ∧ (∀ i, w (κ.w719260 𝓜 v u i) ≤ 1) ∧
    Real.log (w (κ.w464261 𝓜 l D v u)) = l * Real.log (w (v (𝓜.w353116 β))) + D * Real.log (w (v f))) ∧
  (w (u j : F) < 1 → Real.log (w (v f)) ≤ A * -Real.log (w (u j : F)) →
    (∀ i, ∃ e : ℤ, w (v (𝓜.fr β i)) = w (u j : F) ^ e) → ∃ κ : v943885 Φ B s, κ.v732368 l c W A ∧
    (∀ i, w (κ.w719260 𝓜 v u i) ≤ 1) ∧ Real.log (w (κ.w464261 𝓜 l D v u)) ≤
      l * (Real.log (w (v (𝓜.w353116 β))) + -Real.log (w (u j : F))) + (D + c + s) * Real.log (w (v f)))

def w037438 : Prop := ∀ (F : Type) [Field F] [NumberField F] (m : ℕ), m ≠ 0 →
  ht (m : F) ≤ Real.log m ∧ ht (m : F)⁻¹ ≤ Real.log m

def w915604 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : v827334 γ s Φ B) (l D c W A : ℕ), 0 < A →
  ∀ (F : Type) [Field F] [NumberField F] (v : Φ → F) (a : InfinitePlace F → B) (b : FinitePlace F → B),
    (∀ g, v g * v (𝓜.inv g) = 1) →
    ∃ (u : Bool → Fˣ) (a' : InfinitePlace F → v943885 Φ B s) (b' : FinitePlace F → v943885 Φ B s),
      (∀ j, ht (u j : F) ≤ 2 * ∑ f, logHeight₁ (v f) + 1) ∧
      (∀ w, (a' w).v732368 l c W A ∧ ∀ i, w ((a' w).w719260 𝓜 v u i) ≤ 1) ∧
      (∀ w, (b' w).v732368 l c W A ∧ ∀ i, w ((b' w).w719260 𝓜 v u i) ≤ 1) ∧
      l * w449595 (fun β => (v (𝓜.w353116 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b - (D + c + s) * ∑ f, logHeight₁ (v f) -
        W * finrank ℚ F * (3 * (∑ f, logHeight₁ (v f)) / A + (1 + Real.log |(discr F : ℝ)|)) ≤
        w136331 (fun κ : v943885 Φ B s => κ.w464261 𝓜 l D v u) a' b'

def w391917 : Prop := w182898 → w970938

def w458346 : Prop :=
  w124178 → w839990 → w970938 → w486023 → w037438 → w915604

end w439130.V.v756704
