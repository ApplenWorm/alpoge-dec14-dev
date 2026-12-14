import P.M22050
import P.M27007
import P.M98243

section

noncomputable section
namespace w403962.w820376.w057328
open w439130 w439130.V MvPolynomial NumberField _root_.w351061 w439130.V.w618655
open Fintype (card)
variable (a : ℕ) (G : ℕ → ℕ)

def w606052 : Prop := ∀ (g : ℕ) (κ π μ ι : Type) [Field κ] [Fintype ι] (p : π → κ)
  (A : μ → ι → MvPolynomial π ℤ), card ι ≤ g → (∀ m l, v992012 g (A m l)) →
    (∃ y : ι → κ, y ≠ 0 ∧ ∀ m, ∑ l, aeval p (A m l) * y l = 0) → ∃ y : ι → MvPolynomial π ℤ,
      (∀ l, v992012 (G g) (y l)) ∧ (∃ l, aeval p (y l) ≠ 0) ∧ ∀ m, ∑ l,
          aeval p (A m l) * aeval p (y l) = 0

def w737740 : Prop := ∀ (g : ℕ) (κ K π ι : Type) [Field κ] [Field K] [CharZero K]
    [Algebra κ K] [Fintype ι]
  (p : π → κ) (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (h : MvPolynomial (π ⊕ ι) ℤ)
  (x : ι → K),
  card ι ≤ 2 * a → (∀ i, v992012 g (ρ i)) → v992012 g h → w991101 T
      (fun i => w408800.v126221.subst p (ρ i)) x →
    ∃ P : MvPolynomial (π ⊕ Option T) ℤ, v992012 (G g) P ∧ w408800.v126221.subst p P ≠ 0 ∧
      aeval (fun o : Option T => o.elim (aeval x (w408800.v126221.subst p h)) fun t => x t)
          (w408800.v126221.subst p P) = 0

def w925430 : Prop := ∀ (g : ℕ) (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  (P W : MvPolynomial ι F) (h : ℝ), card ι ≤ 2 * a + 1 → P ≠ 0 → P.totalDegree ≤ g →
    (∀ α, ht (P.coeff α) ≤ h) → W ∣ P → (∃ α, W.coeff α = 1) → ∀ α, ht (W.coeff α) ≤ G g * (1 + h)

def w025184 {γ γ' F : Type} [Fintype γ'] [Field F] [NumberField F] (c : γ → F) (c' : γ' → F)
    (j : γ → γ') (e : ℕ)
    (h : ℝ) : Prop := c' ∘ j = c ∧ card γ' ≤ e ∧ ∀ k, ht (c' k) ≤ h

def v717933 : Prop := ∀ (g s : ℕ) (F K γ ι : Type) [Field F] [NumberField F] [Field K]
    [Algebra F K] [Fintype γ]
  [Fintype ι] (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K), card ι ≤ a →
      card γ ≤ g →
  (∀ i, v992012 g (ρ i)) → w991101 (Finset.univ.map e)
      (fun i => w408800.v126221.subst c (ρ i)) x →
    AlgebraicIndependent F (x ∘ e) → ∃ (γ' : Type) (_ : Fintype γ') (c' : γ' → F) (j : γ → γ')
        (θ : MvPolynomial (γ' ⊕ ι) ℤ)
      (W B : Polynomial (MvPolynomial (γ' ⊕ Fin s) ℤ))
      (A : ι → Polynomial (MvPolynomial (γ' ⊕ Fin s) ℤ)),
      w025184 c c' j (G g) (G g * (1 + ∑ k, ht (c k))) ∧ v992012 (G g) θ ∧ w596923 (G g) W ∧
          w596923 (G g) B ∧
      (∀ l, w596923 (G g) (A l)) ∧ W.Monic ∧
      let c'' := algebraMap F K ∘ c'
      let ϑ := w002467 c'' x θ
      w678977 c'' (x ∘ e) ϑ W = 0 ∧ w403962.w972680.v896987 c'' (x ∘ e) ϑ W ∧
          w678977 c'' (x ∘ e) ϑ B ≠ 0 ∧
        ∀ l, w678977 c'' (x ∘ e) ϑ B * x l = w678977 c'' (x ∘ e) ϑ (A l)

def w481856 : Prop := ∀ (g : ℕ) (K γ ι : Type) [Field K] (c : γ → K) (t : ι → K) (ϑ : K)
  (W b : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), W.Monic → w596923 g W → w596923 g b →
      w678977 c t ϑ W = 0 →
  w403962.w972680.v896987 c t ϑ W → w678977 c t ϑ b ≠ 0 →
    ∃ (q : MvPolynomial (γ ⊕ ι) ℤ) (b' : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), v992012 (G g) q ∧
        w596923 (G g) b' ∧ w002467 c t q ≠ 0 ∧ w002467 c t q =
            w678977 c t ϑ b' * w678977 c t ϑ b

def w878190 : Prop := ∀ (g s : ℕ) (F γ ι Ψ : Type) [Field F] [NumberField F] [Fintype γ]
    [Fintype ι] [Fintype Ψ]
  (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ)
  (num den : Ψ → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F),
  0 < s → card ι ≤ a → card γ + card Ψ ≤ g → (∀ i, v992012 g (ρ i)) →
  w991101 (Finset.univ.map e) (fun i => w408800.v126221.subst c (ρ i)) x → (∀ l, x l ≠ 0) →
  (∀ f, v992012 g (num f) ∧ v992012 g (den f) ∧ w002467 c x (num f) ≠ 0 ∧ w002467 c x
      (den f) ≠ 0) →
    w764877 (G g) (G g * (1 + ∑ k, ht (c k))) (x ∘ e) ∨
    ∃ (γ' Φ : Type) (_ : Fintype γ') (_ : Fintype Φ) (𝓜 : w759676.w972680 γ' s Φ Unit) (c' : γ'
        → F)
        (j : γ → γ') (ϑ : F)
      (v : Φ → F) (co : ι → Φ) (sym : Ψ → Φ), w025184 c c' j (G g) (G g * (1 + ∑ k, ht (c k))) ∧
      v225906 (G g) 𝓜 (w403962.w972680.v064536 c') ∧ w957938.w320435 𝓜 c' (x ∘ e) ϑ v
          ∧ v ∘ co = x ∧
      (∀ f, ht (v f) ≤ G g * (1 + ∑ k, ht (c k) + ∑ l, ht (x l))) ∧
      ∀ (S : Type) [CommRing S] (c'' : γ' → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
        w215010 (w403962.w972680.v064536 c') c'' → w957938.w320435 𝓜 c''
            T Θ v' → v' ∘ co ∘ e = T ∧
          (∀ f, IsUnit (w002467 (c'' ∘ j) (v' ∘ co) (den f)) ∧
            v' (sym f) * w002467 (c'' ∘ j) (v' ∘ co) (den f) = w002467 (c'' ∘ j) (v' ∘
                co) (num f)) ∧
          ∀ h, v992012 g h → w002467 c x h = 0 → w002467 (c'' ∘ j) (v' ∘ co) h = 0

def w422351 : Prop := ∀ a G G', v155653 a G G' → w606052 G → w737740 a G'
def w770590 : Prop := ∀ a G G', v155653 a G G' → w439130.V.w618655.w805659.w210951 G →
    w439130.V.w618655.w332159 G →
    w925430 a G'
def w221525 : Prop := ∀ a G G', v155653 a G G' → w439130.V.w618655.w332159 G →
    w737740 a G →
    w925430 a G → v717933 a G'
def w454173 : Prop := w408800.v126221.w030355 → w403962.w972680.w556898 →
    w403962.w972680.w123252 → ∀ a G G',
  v155653 a G G' → w439130.V.w618655.w332159 G → w737740 a G → v717933 a G →
      w481856 G →
      w878190 a G'

end w403962.w820376.w057328
