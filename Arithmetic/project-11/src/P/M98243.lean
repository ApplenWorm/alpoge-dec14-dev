import P.M38324

section

noncomputable section
namespace w403962.w408800.v126221
open w439130 w439130.V _root_.w351061 NumberField MvPolynomial w439130.V.w618655
open Fintype (card)
variable (G G' : ℕ → ℕ)

def subst {π ι F : Type} [CommRing F] (p : π → F) (f : MvPolynomial (π ⊕ ι) ℤ) : MvPolynomial ι F :=
  aeval (Sum.elim (fun k => C (p k)) X) f

def w030355 : Prop := ∀ (K F π ι : Type) [Field K] [CharZero K] [Field F] [CharZero F]
    [Fintype ι] (z : w439130.V.v294081 K F)
  (p : π → K) (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (x : ι → F), (∀ k, p k ∈ z.A) →
  Subfield.closure (z.A : Set K) = ⊤ → w991101 T (fun i => subst (z.val ∘ p) (ρ i)) x →
    ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (x' : ι → K') (z' : w439130.V.v294081 K' F),
      v547350 z' ∧
      (∀ f ∈ z.A, algebraMap K K' f ∈ z'.A ∧ z'.val (algebraMap K K' f) = z.val f) ∧
      (∀ i, x' i ∈ z'.A ∧ z'.val (x' i) = x i) ∧
      (∀ i ∉ T, aeval (Sum.elim (algebraMap K K' ∘ p) x') (ρ i) = 0) ∧
      (AlgebraicIndependent K fun t : T => x' t) ∧ IntermediateField.adjoin K (Set.range x') = ⊤

def w738751 : Prop := ∀ (ι R F : Type) [Fintype ι] [DecidableEq ι] [CommRing R] [Field F]
    [CharZero F] [Algebra R F]
  (T T₀ : Finset ι) (ρ : ι → MvPolynomial ι R) (x : ι → F) (μ : MvPolynomial T R), w991101 T ρ x →
  (∃ x' : T → F, (∀ t : T, (t : ι) ∈ T₀ → x' t = x t) ∧ aeval x' μ ≠ 0) →
    aeval (fun t : T => x t) μ = 0 → ∃ (ℓ : List T) (j : T), (j : ι) ∉ T₀ ∧ ℓ.length ≤
      μ.totalDegree ∧ w991101 (T.erase j)
          (Function.update ρ j (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) μ))) x

def w652623 (X : w289150) {τ : Type} [Fintype τ] (ω : τ → ℚ) (S : w003258.w879035 (Fin X.s ⊕
    τ))
    (c : S.γ → ℚ) : Prop :=
  S.v145079 c (Sum.elim (X.z.val ∘ X.T) ω) ∧ (∀ i, .inl i ∈ S.T) ∧
    ∃ a : Fin X.m ↪ S.γ, ∀ k, a k ∈ S.U ∧ c (a k) = X.z.val (X.c (X.j k))

def w964797 : Prop := ∀ (X : w289150) (g : ℕ) (τ : Type) [Fintype τ] (ω : τ → ℚ)
    (S : w003258.w879035 (Fin X.s ⊕ τ))
  (c : S.γ → ℚ), X.v074912 g → card τ ≤ g → S.w016848 g → w652623 X ω S c →
    ∃ (X' : w289150) (ε : w289150.v938478 X X'), ε.w127107 ω ∧ X'.v074912 (G g) ∧
      (∀ k', (∃ k, X'.z.val (X'.c k') = X.z.val (X.c k)) ∨ ∃ k, X'.z.val (X'.c k') = c k) ∧
      (∀ (h : ℕ) (J : ℝ), X.w639170 h J → (∀ t, ht (ω t) ≤ h * J) → X'.w639170 h J) ∧
      ∀ e r, X'.w069332 e r → w536890 e (S.w467620 c (Sum.elim (X.z.val ∘ X.T) ω)) ∨
        w764877 e r fun i : S.T => Sum.elim (X.z.val ∘ X.T) ω i

def w995808 : Prop := ∀ (X : w289150) (g : ℕ) (τ : Type) [Fintype τ] (ω : τ → ℚ)
    (S : w003258.w879035 (Fin X.s ⊕ τ))
  (c : S.γ → ℚ), X.s + card τ ≤ g → S.w016848 g → w652623 X ω S c →
    (w536890 g (S.w467620 c (Sum.elim (X.z.val ∘ X.T) ω)) → X.w069332 g (G g * (1 + ∑ k, ht (c
        k))) ∨
      ∃ (S' : w003258.w879035 (Fin X.s ⊕ τ)) (c' : S'.γ → ℚ), S'.w016848 (G g) ∧
          w652623 X ω S' c' ∧
        (∀ k', ∃ k, c' k' = c k) ∧ (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card)) ∧
    ∀ r : ℝ, (w764877 g r fun i : S.T => Sum.elim (X.z.val ∘ X.T) ω i) → X.w069332 g r ∨
      ∃ (S' : w003258.w879035 (Fin X.s ⊕ τ)) (c' : S'.γ → ℚ), S'.w016848 (G g) ∧
          w652623 X ω S' c' ∧
        (∀ k', (∃ k, c' k' = c k) ∨ ht (c' k') ≤ r) ∧ S'.T.card < S.T.card

def w066597 : Prop := ∀ (X : w289150) (g g' : ℕ) (J : ℝ) (τ : Type) [Fintype τ] (ω : τ → ℚ)
  (S : w003258.w879035 (Fin X.s ⊕ τ)) (c : S.γ → ℚ), X.v074912 g → X.w639170 g J → card τ ≤ g
      →
      (∀ t, ht (ω t) ≤ g * J) → S.w016848 g →
  w652623 X ω S c → g ≤ g' → X.v665907 (G' g') J → (∀ k, G' g' * ht (c k) ≤ J) →
    X.w069332 (G' g) (J / (g' + 1)) ∨ X.w631321 G ω g (G' g) J ∨
      ∃ (S' : w003258.w879035 (Fin X.s ⊕ τ)) (c' : S'.γ → ℚ), S'.w016848 (G' g) ∧
          w652623 X ω S' c' ∧
        (∀ k, (g' + 1) * ht (c' k) ≤ J) ∧ S'.T.card < S.T.card

def _root_.w439130.V.w214750.v126221.w325181 : Prop :=
  ∀ (g : ℕ) (F π μ ι : Type) [Field F] [NumberField F] [Fintype π] [Fintype ι] (p : π → F)
    (A : μ → ι → MvPolynomial π ℤ), card ι ≤ g → (∀ m l, v992012 g (A m l)) →
    (∃ a : ι → F, a ≠ 0 ∧ ∀ m, ∑ l, aeval p (A m l) * a l = 0) →
    ∃ a : ι → F, a ≠ 0 ∧ (∀ l, ht (a l) ≤ G g * (1 + ∑ k, ht (p k))) ∧
      ∀ m, ∑ l, aeval p (A m l) * a l = 0

def _root_.w439130.V.w214750.v126221.w447898 : Prop :=
  ∀ (g : ℕ) (F π ι : Type) [Field F] [NumberField F] [Fintype π] [Fintype ι] (p : π → F)
    (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (x : ι → F),
    card ι ≤ g → (∀ i, v992012 g (ρ i)) → w991101 T (fun i => subst p (ρ i)) x →
    ∀ l, w764877 (G g) (G g * (1 + ∑ k, ht (p k)))
      fun o : Option T => o.elim (x l) fun t => x t

def _root_.w439130.V.w214750.v126221.w230557 : Prop :=
  ∀ (X : w289150) (g b : ℕ) (t : Fin b → X.K) (r J : ℝ), X.w131981 g (G g) J →
    AlgebraicIndependent X.κ t → (∀ k, w854558 g X.y (t k)) →
    w764877 g r (X.z.val ∘ t) →
    w764877 (G g) (G g * (1 + r + ∑ k, ht (X.z.val (X.c k)))) (X.z.val ∘ X.T)

def w120421 : Prop := ∃ X : w289150, ∀ (G : ℕ → ℕ) (g : ℕ) (J : ℝ), G g ≤ J → X.w262278 G g J

def w236859 : Prop := w335956 → w030355 → w003258.Field.w955944
    → ∀ G G', Lift G G' →
  v074912.v602443 G → w964797 G'
def w472981 : Prop := w738751 → ∀ G G', Lift G G' → w439130.V.w618655.w332159 G →
    w995808 G'
def w041461 : Prop := ∀ G G', v383889 1 G G' → w964797 G → w995808 G → w066597 G G'
def w157621 : Prop := ∀ G H G', v383889 1 H G' → w066597 G H → w439130.V.w214750.v258121 G G'
def w024726 : Prop := ∀ G G', Lift G G' → w439130.V.w618655.w332159 G →
  w439130.V.w214750.v126221.w325181 G'
def w163626 : Prop := ∀ G G', Lift G G' → w439130.V.w214750.v126221.w325181 G →
  w439130.V.w214750.v126221.w447898 G'
def w195886 : Prop := w439130.V.w850248.w248227 → w322274.v786994.w306177 →
  ∀ G G', Lift G G' → v074912.v602443 G → w189488 G → w439130.V.w214750.v126221.w447898 G →
    w439130.V.w214750.v126221.w230557 G'

end w403962.w408800.v126221
