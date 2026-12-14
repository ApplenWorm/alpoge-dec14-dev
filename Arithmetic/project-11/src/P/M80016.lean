import P.M46826
import P.M30371


section

noncomputable section

namespace w403962.w972680

open MvPolynomial

def v064536 {γ K : Type} [CommRing K] (c : γ → K) : Ideal (MvPolynomial γ ℤ) :=
  RingHom.ker (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] K)

def w159130 {γ ι Φ S : Type} (c : γ → S) (x : ι → S) (Θ : S) (v : Φ → S) :
    (γ ⊕ ι) ⊕ Option Φ → S :=
  Sum.elim (Sum.elim c x) fun o => o.elim Θ v

def v896987 {γ ι K : Type} [CommRing K] (c : γ → K) (x : ι → K) (ϑ : K)
    (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : Prop :=
  ∀ a, a.degree < W.degree → w678977 c x ϑ a = 0 → ∀ k, w002467 c x (a.coeff k) =
      0

def v359278 {γ Φ B S : Type} [CommRing S] {s : ℕ} (𝓜 : w759676.w972680 γ s Φ B) (e : Φ) (c :
    γ → S)
    (T : Fin s → S) (Θ : S) (v : Φ → S) : Prop :=
  v e * w678977 c T Θ (Polynomial.derivative 𝓜.W) = 1 ∧ (∀ f, v f * v (𝓜.inv f) = 1) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.w353116 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, w002467 c (𝓜.w053453 v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * w002467 c (𝓜.w053453 v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) * w002467 c (𝓜.w053453 v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) =
          1 ∧
      v (𝓜.w353116 β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.w353116 (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))

def w556898 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (γ ι : Type) (c : γ → K)
    (x : ι → K), (∀ g, c g ∈ κ) → AlgebraicIndependent κ x →
    ∀ (S : Type) [CommRing S] (c' : γ → S) (x' : ι → S), w215010 (v064536 c) c' →
      ∀ f, w002467 c x f = 0 → w002467 c' x' f = 0

def w123252 : Prop :=
  ∀ (K S γ ι Φ : Type) [CommRing K] [CommRing S] (dl : MvPolynomial (γ ⊕ ι) ℤ)
    (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ))
    (c : γ → K) (x : ι → K) (ϑ : K) (v : Φ → K) (c' : γ → S) (x' : ι → S) (Θ : S) (v' : Φ → S),
    W.Monic → v896987 c x ϑ W → w678977 c x ϑ W = 0 →
    (∀ f, w002467 c x dl * v f = w678977 c x ϑ (el f)) →
    (∀ f, w002467 c x f = 0 → w002467 c' x' f = 0) → IsUnit (w002467 c' x' dl)
        →
    w678977 c' x' Θ W = 0 → (∀ f, w002467 c' x' dl * v' f = w678977 c'
        x' Θ (el f)) →
    w215010 (v064536 (w159130 c x ϑ v)) (w159130 c' x' Θ v')

def w427214 : Prop :=
  ∀ (K S γ Φ B : Type) [CommRing K] [CommRing S] (s : ℕ) (𝓜 : w759676.w972680 γ s Φ B) (e : Φ)
    (c : γ → K) (T : Fin s → K) (ϑ : K) (v : Φ → K) (c' : γ → S) (T' : Fin s → S) (Θ : S)
    (v' : Φ → S),
    w215010 (v064536 (w159130 c T ϑ v)) (w159130 c' T' Θ v') →
    v359278 𝓜 e c T ϑ v → v359278 𝓜 e c' T' Θ v'

def w573061 : Prop :=
  ∀ (K : Type) [Field K] (s : ℕ) (M N : Matrix (Fin s) (Fin s) K), M.det ≠ 0 → N.det ≠ 0 →
    ∃ π : Equiv.Perm (Fin s),
      ∀ k : ℕ, (Matrix.of fun a i : Fin s => if (i : ℕ) < k then M a (π i) else N a i).det ≠ 0

theorem w383526 : w573061 := fun _ _ _ M N hM hN =>
  w403962.w636955.w430523 M N hM hN

end w403962.w972680
