module
public import P.M67441

@[expose] public section

noncomputable section
namespace w439130.V.w972680
open MvPolynomial
open w439130.w966260.Core (v827334)

def v064536 {γ K : Type} [CommRing K] (c : γ → K) : Ideal (MvPolynomial γ ℤ) :=
  RingHom.ker (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] K)

def w159130 {γ ι Φ S : Type} (c : γ → S) (x : ι → S) (Θ : S) (v : Φ → S) : (γ ⊕ ι) ⊕ Option Φ → S :=
  Sum.elim (Sum.elim c x) fun o => o.elim Θ v

def v896987 {γ ι K : Type} [CommRing K] (c : γ → K) (x : ι → K) (ϑ : K)
    (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : Prop :=
  ∀ a, a.degree < W.degree → w930919 c x ϑ a = 0 → ∀ k, w021680 c x (a.coeff k) = 0

def v359278 {γ Φ B S : Type} [CommRing S] {s : ℕ} (𝓜 : v827334 γ s Φ B) (e : Φ) (c : γ → S) (T : Fin s → S) (Θ : S)
    (v : Φ → S) : Prop :=
  v e * w930919 c T Θ (Polynomial.derivative 𝓜.W) = 1 ∧ (∀ f, v f * v (𝓜.inv f) = 1) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.w353116 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, w021680 c (𝓜.arg v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * w021680 c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) * w021680 c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      v (𝓜.w353116 β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.w353116 (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))

def w374794 : Prop := ∀ (X : v386368) (γ : Type) (c : γ → X.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) →
    FiniteDimensional (IntermediateField.adjoin ℚ (Set.range (Sum.elim c X.T))) X.K

def w652816 : Prop := ∀ (K : Type) [Field K] [CharZero K] (γ ι : Type) (c : γ → K) (x : ι → K),
  FiniteDimensional (IntermediateField.adjoin ℚ (Set.range (Sum.elim c x))) K →
    ∃ (ϑ : K) (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), W.Monic ∧ w930919 c x ϑ W = 0 ∧
      w930919 c x ϑ (Polynomial.derivative W) ≠ 0 ∧ v896987 c x ϑ W ∧
      ∀ y : K, ∃ q a, w021680 c x q ≠ 0 ∧ w021680 c x q * y = w930919 c x ϑ a

def w556898 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (γ ι : Type) (c : γ → K)
  (x : ι → K), (∀ g, c g ∈ κ) → AlgebraicIndependent κ x → ∀ (S : Type) [CommRing S] (c' : γ → S) (x' : ι → S),
    w094771 (v064536 c) c' → ∀ f, w021680 c x f = 0 → w021680 c' x' f = 0

def w123252 : Prop := ∀ (K S γ ι Φ : Type) [CommRing K] [CommRing S] (dl : MvPolynomial (γ ⊕ ι) ℤ)
  (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (c : γ → K) (x : ι → K)
  (ϑ : K) (v : Φ → K) (c' : γ → S) (x' : ι → S) (Θ : S) (v' : Φ → S), W.Monic → v896987 c x ϑ W →
  w930919 c x ϑ W = 0 → (∀ f, w021680 c x dl * v f = w930919 c x ϑ (el f)) →
  (∀ f, w021680 c x f = 0 → w021680 c' x' f = 0) → IsUnit (w021680 c' x' dl) → w930919 c' x' Θ W = 0 →
  (∀ f, w021680 c' x' dl * v' f = w930919 c' x' Θ (el f)) →
    w094771 (v064536 (w159130 c x ϑ v)) (w159130 c' x' Θ v')

def w427214 : Prop := ∀ (K S γ Φ B : Type) [CommRing K] [CommRing S] (s : ℕ) (𝓜 : v827334 γ s Φ B) (e : Φ)
  (c : γ → K) (T : Fin s → K) (ϑ : K) (v : Φ → K) (c' : γ → S) (T' : Fin s → S) (Θ : S) (v' : Φ → S),
  w094771 (v064536 (w159130 c T ϑ v)) (w159130 c' T' Θ v') → v359278 𝓜 e c T ϑ v →
    v359278 𝓜 e c' T' Θ v'

def w178122 : Prop := ∀ (κ K τ : Type) [Field κ] [CharZero κ] [Field K] [Algebra κ K] (x : τ → K),
  ¬ AlgebraicIndependent κ x → ∃ P : MvPolynomial τ κ, aeval x P = 0 ∧ ∃ i, aeval x (pderiv i P) ≠ 0

def w132100 : Prop := ∀ (K : Type) [Field K] [CharZero K] (γ τ : Type) (c : γ → K)
  (P : MvPolynomial τ (IntermediateField.adjoin ℚ (Set.range c))), ∃ (q : K) (P' : MvPolynomial (γ ⊕ τ) ℤ), q ≠ 0 ∧
    ∀ x : τ → K, w021680 c x P' = q * aeval x P ∧ ∀ i, w021680 c x (pderiv (.inr i) P') = q * aeval x (pderiv i P)

def w742051 : Prop := ∀ (X : v386368) (γ : Type) (c : γ → X.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) → ∀ (η η' : Fin X.s → X.K) (i₀ : Fin X.s),
    w693344 X.D η ≠ 0 → w693344 X.D η' ≠ 0 → (∀ i ≠ i₀, η' i = η i) → ∃ P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ,
      w021680 c (fun o => o.elim (η' i₀) η) P = 0 ∧
      w021680 c (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) ≠ 0 ∧
      w021680 c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P) ≠ 0 ∧
      w693344 X.D η' * η' i₀ * w021680 c (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) =
        -(w693344 X.D η * η i₀ * w021680 c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P))

def w573061 : Prop := ∀ (K : Type) [Field K] (s : ℕ) (M N : Matrix (Fin s) (Fin s) K), M.det ≠ 0 → N.det ≠ 0 →
  ∃ π : Equiv.Perm (Fin s), ∀ k : ℕ, (Matrix.of fun a i : Fin s => if (i : ℕ) < k then M a (π i) else N a i).det ≠ 0

def w591980 : Prop := ∀ (X : v386368), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β, w693344 X.D (ξ β) ≠ 0) → ∃ (B' : Type) (_ : Fintype B') (η : B' → Fin X.s → X.K) (root : B') (par : B' → B')
    (rk : B' → ℕ) (pos : B' → Fin X.s), η root = X.T ∧ w693344 X.D X.T * ∏ i, X.T i = 1 ∧
      (∀ β, w693344 X.D (η β) ≠ 0 ∧ (∀ i, η β i ≠ 0) ∧ rk β ≤ X.s) ∧ rk root = 0 ∧
      (∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, η (par β) i = η β i) ∧
      ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), η β' = ξ β ∘ π

def w016441 : Prop := ∀ (X : v386368), 0 < X.s → ∀ (γ : Type) (c : γ → X.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
    (∀ β, w693344 X.D (ξ β) ≠ 0) → ∃ (Φ B' : Type) (_ : Fintype Φ) (_ : Fintype B') (𝓜 : v827334 γ X.s Φ B') (ϑ : X.K)
      (v : Φ → X.K), w072041 𝓜 (v064536 c) ∧ w233324 𝓜 (v064536 c) ∧
        w021680 c X.T 𝓜.dl ≠ 0 ∧ w930919 c X.T ϑ 𝓜.W = 0 ∧
        (∀ f, w021680 c X.T 𝓜.dl * v f = w930919 c X.T ϑ (𝓜.el f)) ∧
        (∀ β', v (𝓜.w353116 β') * w693344 X.D (v ∘ 𝓜.fr β') = 1) ∧
        ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), v ∘ 𝓜.fr β' = ξ β ∘ π

def w660794 : Prop := w178122 → w132100 → w742051

def w027675 : Prop := w573061 → w591980

def w029952 : Prop := w374794 → w652816 → w556898 → w123252 →
  w427214 → w742051 → w591980 → w016441

def w008195 : Prop := w016441 → w282951

theorem w099840 (finite : w374794) (generator : w652816) (free : w556898)
    (cover : w123252) (identities : w427214) (separable : w178122)
    (integral : w132100) (w046266 : w573061) (exchange : w660794) (tree : w027675)
    (model : w029952) (gate : w008195) : w282951 :=
  gate (model finite generator free cover identities (exchange separable integral) (tree w046266))

end w439130.V.w972680
