import P.M73091

section

noncomputable section
namespace w403962.w820376.w233111
open w439130 MvPolynomial NumberField _root_.w351061 w439130.V w439130.V.w618655 w820376.w057328
  w403962.w972680
open Fintype (card)

def w732440 : Prop := w408800.v126221.w030355 →
    ∀ (F γ ι : Type) (s : ℕ) [Field F] [NumberField F] [Fintype ι]
  (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F),
  w991101 (Finset.univ.map e) (fun i => w408800.v126221.subst c (ρ i)) x →
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (x' : ι → K) (z : w439130.V.v294081 K F),
        w408800.v547350 z ∧
      (∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f) ∧
          (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) ∧
      w991101 (Finset.univ.map e)
          (fun i => w408800.v126221.subst (algebraMap F K ∘ c) (ρ i)) x' ∧
          AlgebraicIndependent F (x' ∘ e)

def w424204 : Prop := ∀ (g s : ℕ) (F γ : Type) [Field F] [NumberField F] [Fintype γ]
    (c : γ → F)
  (q : MvPolynomial (γ ⊕ Fin s) ℤ) (t : Fin s → F), v992012 g q → w408800.v126221.subst c q ≠
      0 →
    aeval t (w408800.v126221.subst c q) = 0 → w764877 g ((g + 1) * (1 + ∑ k, ht (c
        k))) t

def w642445 (G : ℕ → ℕ) : Prop := ∀ (g s : ℕ) (F K γ ι Ψ : Type) [Field F] [CharZero F]
    [Field K] [Algebra F K]
  [Fintype γ] [Fintype ι] [Fintype Ψ] (c : γ → F) (e : Fin s ↪ ι) (x : ι → K)
      (θ : MvPolynomial (γ ⊕ ι) ℤ)
  (W B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
  (num den : Ψ → MvPolynomial (γ ⊕ ι) ℤ), 0 < s → card γ + card ι + card Ψ ≤ g → v992012 g θ →
      w596923 g W →
  w596923 g B → (∀ l, w596923 g (A l)) → W.Monic → AlgebraicIndependent F (x ∘ e) →
      (∀ l, x l ≠ 0) →
  (∀ f, v992012 g (num f) ∧ v992012 g (den f) ∧ w002467 (algebraMap F K ∘ c) x (num f) ≠ 0 ∧
    w002467 (algebraMap F K ∘ c) x (den f) ≠ 0) →
  w678977 (algebraMap F K ∘ c) (x ∘ e) (w002467 (algebraMap F K ∘ c) x θ) W = 0 →
  w403962.w972680.v896987 (algebraMap F K ∘ c) (x ∘ e) (w002467 (algebraMap F K ∘ c) x θ) W
      →
  w678977 (algebraMap F K ∘ c) (x ∘ e) (w002467 (algebraMap F K ∘ c) x θ) B ≠ 0 →
  (∀ l, w678977 (algebraMap F K ∘ c) (x ∘ e) (w002467 (algebraMap F K ∘ c) x θ) B
      * x l =
    w678977 (algebraMap F K ∘ c) (x ∘ e) (w002467 (algebraMap F K ∘ c) x θ) (A l))
        →
    ∃ (Φ : Type) (_ : Fintype Φ) (𝓜 : w759676.w972680 γ s Φ Unit) (v : Φ → K) (co : ι → Φ) (sym
        : Ψ → Φ),
      v225906 (G^[4] g) 𝓜 (w403962.w972680.v064536 c) ∧ 𝓜.W = W ∧
      w957938.w320435 𝓜 (algebraMap F K ∘ c) (x ∘ e) (w002467 (algebraMap F K
          ∘ c) x θ) v ∧ v ∘ co = x ∧
      ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
        w215010 (w403962.w972680.v064536 c) c'' → w957938.w320435 𝓜 c''
            T Θ v' → v' ∘ co ∘ e = T ∧
          (∀ f, IsUnit (w002467 c'' (v' ∘ co) (den f)) ∧
            v' (sym f) * w002467 c'' (v' ∘ co) (den f) = w002467 c'' (v' ∘ co) (num
                f)) ∧
          ∀ h, w002467 (algebraMap F K ∘ c) x h = 0 → w002467 c'' (v' ∘ co) h = 0

def w238437 : Prop := w403962.w972680.w556898 → w403962.w972680.w123252 → ∀ a
    G, w976274 a G →
    w481856 G → w642445 G

end w403962.w820376.w233111
