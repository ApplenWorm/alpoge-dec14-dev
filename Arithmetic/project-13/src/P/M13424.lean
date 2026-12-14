import P.M87570
import P.M94870
import P.M07615

section

noncomputable section
namespace w439130.V.v817492
open MvPolynomial NumberField w351061 w439130.V.w618655 w439130.V.v621234 w439130.V.w972680
open w439130.V.w214750.v126221 (subst w030355)
open w439130.w966260.Core (v827334)
open Fintype (card)
variable (a : ℕ) (G : ℕ → ℕ)

def w606052 : Prop := ∀ (g : ℕ) (κ π μ ι : Type) [Field κ] [Fintype ι] (p : π → κ)
    (A : μ → ι → MvPolynomial π ℤ),
  card ι ≤ g → (∀ m l, v992012 g (A m l)) →
      (∃ y : ι → κ, y ≠ 0 ∧ ∀ m, ∑ l, aeval p (A m l) * y l = 0) →
    ∃ y : ι → MvPolynomial π ℤ, (∀ l, v992012 (G g) (y l)) ∧ (∃ l, aeval p (y l) ≠ 0) ∧
      ∀ m, ∑ l, aeval p (A m l) * aeval p (y l) = 0

def w737740 : Prop := ∀ (g : ℕ) (κ K π ι : Type) [Field κ] [Field K] [CharZero K]
    [Algebra κ K] [Fintype ι]
  (p : π → κ) (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (h : MvPolynomial (π ⊕ ι) ℤ)
  (x : ι → K),
  card ι ≤ 2 * a → (∀ i, v992012 g (ρ i)) → v992012 g h → w991101 T (fun i => subst p (ρ i)) x →
    ∃ P : MvPolynomial (π ⊕ Option T) ℤ, v992012 (G g) P ∧ subst p P ≠ 0 ∧
      aeval (fun o : Option T => o.elim (aeval x (subst p h)) fun t => x t) (subst p P) = 0

def w925430 : Prop := ∀ (g : ℕ) (F ι : Type) [Field F] [NumberField F] [Fintype ι]
    (P W : MvPolynomial ι F) (h : ℝ),
  card ι ≤ 2 * a + 1 → P ≠ 0 → P.totalDegree ≤ g → (∀ α, ht (P.coeff α) ≤ h) → W ∣ P →
      (∃ α, W.coeff α = 1) →
    ∀ α, ht (W.coeff α) ≤ G g * (1 + h)

def w025184 {γ γ' F : Type} [Fintype γ'] [Field F] [NumberField F] (c : γ → F) (c' : γ' → F)
    (j : γ → γ') (e : ℕ)
    (h : ℝ) : Prop := c' ∘ j = c ∧ card γ' ≤ e ∧ ∀ k, ht (c' k) ≤ h

def v717933 : Prop := ∀ (g s : ℕ) (F K γ ι : Type) [Field F] [NumberField F] [Field K]
    [Algebra F K] [Fintype γ]
  [Fintype ι] (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K), card ι ≤ a →
      card γ ≤ g →
  (∀ i, v992012 g (ρ i)) → w991101 (Finset.univ.map e) (fun i => subst c (ρ i)) x →
      AlgebraicIndependent F (x ∘ e) →
    ∃ (γ' : Type) (_ : Fintype γ') (c' : γ' → F) (j : γ → γ') (θ : MvPolynomial (γ' ⊕ ι) ℤ)
      (W B : Polynomial (MvPolynomial (γ' ⊕ Fin s) ℤ))
      (A : ι → Polynomial (MvPolynomial (γ' ⊕ Fin s) ℤ)),
      w025184 c c' j (G g) (G g * (1 + ∑ k, ht (c k))) ∧ v992012 (G g) θ ∧ w596923 (G g) W ∧
          w596923 (G g) B ∧
      (∀ l, w596923 (G g) (A l)) ∧ W.Monic ∧
      let c'' := algebraMap F K ∘ c'
      let ϑ := w021680 c'' x θ
      w930919 c'' (x ∘ e) ϑ W = 0 ∧ v896987 c'' (x ∘ e) ϑ W ∧ w930919 c'' (x ∘ e) ϑ B ≠ 0 ∧
        ∀ l, w930919 c'' (x ∘ e) ϑ B * x l = w930919 c'' (x ∘ e) ϑ (A l)

def w481856 : Prop := ∀ (g : ℕ) (K γ ι : Type) [Field K] (c : γ → K) (t : ι → K) (ϑ : K)
  (W b : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), W.Monic → w596923 g W → w596923 g b →
      w930919 c t ϑ W = 0 →
  v896987 c t ϑ W → w930919 c t ϑ b ≠ 0 →
      ∃ (q : MvPolynomial (γ ⊕ ι) ℤ) (b' : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)),
    v992012 (G g) q ∧ w596923 (G g) b' ∧ w021680 c t q ≠ 0 ∧ w021680 c t q =
        w930919 c t ϑ b' * w930919 c t ϑ b

def w878190 : Prop := ∀ (g s : ℕ) (F γ ι Ψ : Type) [Field F] [NumberField F] [Fintype γ]
    [Fintype ι] [Fintype Ψ]
  (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ)
  (num den : Ψ → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F),
  0 < s → card ι ≤ a → card γ + card Ψ ≤ g → (∀ i, v992012 g (ρ i)) →
  w991101 (Finset.univ.map e) (fun i => subst c (ρ i)) x → (∀ l, x l ≠ 0) →
  (∀ f, v992012 g (num f) ∧ v992012 g (den f) ∧ w021680 c x (num f) ≠ 0 ∧ w021680 c x (den f) ≠ 0) →
    w739731 (G g) (G g * (1 + ∑ k, ht (c k))) (x ∘ e) ∨
    ∃ (γ' Φ : Type) (_ : Fintype γ') (_ : Fintype Φ) (𝓜 : v827334 γ' s Φ Unit) (c' : γ' → F)
        (j : γ → γ') (ϑ : F)
      (v : Φ → F) (co : ι → Φ) (sym : Ψ → Φ), w025184 c c' j (G g) (G g * (1 + ∑ k, ht (c k))) ∧
      v225906 (G g) 𝓜 (v064536 c') ∧ w884527 𝓜 c' (x ∘ e) ϑ v ∧ v ∘ co = x ∧
      (∀ f, ht (v f) ≤ G g * (1 + ∑ k, ht (c k) + ∑ l, ht (x l))) ∧
      ∀ (S : Type) [CommRing S] (c'' : γ' → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
          w094771 (v064536 c') c'' →
        w884527 𝓜 c'' T Θ v' → v' ∘ co ∘ e = T ∧
          (∀ f, IsUnit (w021680 (c'' ∘ j) (v' ∘ co) (den f)) ∧
            v' (sym f) * w021680 (c'' ∘ j) (v' ∘ co) (den f) = w021680 (c'' ∘ j) (v' ∘ co) (num f)) ∧
          ∀ h, v992012 g h → w021680 c x h = 0 → w021680 (c'' ∘ j) (v' ∘ co) h = 0

def w422351 : Prop := ∀ a G G', v155653 a G G' → w606052 G → w737740 a G'
def w770590 : Prop := ∀ a G G', v155653 a G G' → w805659.w210951 G → w332159 G →
    w925430 a G'
def w221525 : Prop := ∀ a G G', v155653 a G G' → w332159 G → w737740 a G →
    w925430 a G → v717933 a G'
def w454173 : Prop := w030355 → w556898 → w123252 → ∀ a G G',
    v155653 a G G' → w332159 G →
  w737740 a G → v717933 a G → w481856 G → w878190 a G'

end w439130.V.v817492
