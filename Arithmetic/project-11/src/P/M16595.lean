import P.M40541
import P.M45421
import P.M80016
import P.M82343

noncomputable section

namespace w403962.w003258.Field

open _root_.w351061 NumberField Height MvPolynomial Module
open Fintype (card)
open w403962.w972680 (v896987 v064536)

structure w459884 (g : ℕ) (X : w198709) {τ γ ι : Type} [Fintype τ]
    [Fintype γ] [Fintype ι] (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) : Prop where
  indep : AlgebraicIndependent ℚ y
  base : X.κ = w439130.V.w618655.gen c
  top : w439130.V.w618655.gen (Sum.elim c w) = ⊤
  card_le : card τ + card γ + card ι + X.s ≤ g
  size : (∀ j, w439130.V.w618655.w854558 g y (c j)) ∧ (∀ l, w439130.V.w618655.w854558 g y (w l)) ∧
    ∀ i, w439130.V.w618655.w854558 g y (X.T i)

def _root_.w439130.V.w618655.Field.w133511 (g : ℕ) {τ K : Type} [Field K] (y : τ → K) (S : Finset K) : Prop :=
  S.card ≤ g ∧ ∀ x ∈ S, w439130.V.w618655.w854558 g y x

variable (G : ℕ → ℕ)

def w728494 : Prop :=
  ∀ (ι F : Type) [Fintype ι] [Field F] [CharZero F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
    (x : ι → F), w439130.V.w618655.w991101 T ρ x → ∃ (K : Type) (_ : Field K) (_ : CharZero K) (w : ι → K),
      w439130.V.w618655.gen w = ⊤ ∧ w439130.V.w618655.w440010 w x ∧ (∀ i ∉ T, aeval w (ρ i) = 0) ∧
        AlgebraicIndependent ℚ fun t : T => w t

def w955944 : Prop :=
  ∀ (ι K F : Type) [Fintype ι] [Field K] [Field F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
    (w : ι → K) (x : ι → F), w439130.V.w618655.w440010 w x → (∀ i ∉ T, aeval w (ρ i) = 0) →
      w439130.V.w618655.w991101 T ρ x → w439130.V.w618655.w991101 T ρ w

def _root_.w439130.V.w618655.Field.w115746 : Prop :=
  ∀ (g : ℕ) (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    [CharZero F] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : w879035 σ) (x : σ ⊕ ν → F)
    (v : σ → σ ⊕ ν → F) (c : S.γ → F),
    card (σ ⊕ ν) ≤ g → (∀ i, w439130.V.w618655.v992012 g (ρ i)) → S.w016848 g →
        w439130.V.w618655.v732650 ρ x v →
        S.v145079 c (x ∘ .inl) →
      ∃ (X : w198709) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K) (T : Fin X.s ≃ S.T),
        (∀ i, X.T i = x' (.inl (T i))) ∧
          w459884 (G g) X (S.w467620 c' (x' ∘ .inl)) c' x' ∧
          w439130.V.w618655.w440010 (Sum.elim c' x') (Sum.elim c x) ∧ ∀ i, aeval x' (ρ i) = 0

def w116457 : Prop :=
  ∀ (σ ν K : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K] [CharZero K]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → K), w439130.V.w618655.gen x = ⊤ →
      (∀ i, aeval x (ρ i) = 0) →
      (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 →
        AlgebraicIndependent ℚ (x ∘ .inl) →
          ∃ w107538 : Basis σ K (Derivation ℚ K K), w439130.V.w618655.v732650 ρ x fun s l => w107538 s (x l)

def _root_.w439130.V.w618655.Field.w659887 : Prop :=
  ∀ (E : w439130.V.w618655.w198150) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (𝒢 : Finset E.K),
    E.w889322 g w → w439130.V.w618655.gen w = ⊤ → w439130.V.w618655.Field.w133511 g E.y 𝒢 →
      ∃ h : MvPolynomial ι ℤ, w439130.V.w618655.v992012 (G g) h ∧ aeval w h ≠ 0 ∧
      ∀ (F : Type) [Field F] (w' : ι → F), w439130.V.w618655.w440010 w w' → aeval w' h ≠ 0 →
        ∃ z : w439130.V.v294081 E.K F, (∀ f ∈ 𝒢, f ∈ z.A) ∧ ∀ l, w l ∈ z.A ∧ z.val (w l) = w' l

def w632519 : Prop :=
  ∀ (E : w439130.V.w618655.w198150) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (S : Finset E.K),
    E.w889322 g w → w439130.V.w618655.Field.w133511 g E.y S → (∀ f ∈ S, f ∈ w439130.V.w618655.gen w) → ∃ 𝒢 : Finset E.K,
        w439130.V.w618655.Field.w133511 (G g) E.y 𝒢 ∧
      ∀ (F : Type) [Field F] [NumberField F] (z : w439130.V.v294081 E.K F), (∀ f ∈ 𝒢, f ∈ z.A) →
        ∀ f ∈ S, ht (z.val f) ≤ G g * (1 + ∑ l, ht (z.val (w l)))

def w617428 : Prop :=
  ∀ (g : ℕ) (X : w198709) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
    (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) (D : Derivation ℚ X.K X.K),
      w459884 g X y c w →
      (∀ j, w439130.V.w618655.w854558 g y (D (c j))) → (∀ i, w439130.V.w618655.w854558 g y (D (X.T i))) →
        ∀ x, w439130.V.w618655.w854558 g y x → w439130.V.w618655.w854558 (G g) y (D x)

def w352047 : Prop :=
  ∀ (g : ℕ) (X : w198709) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
    (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), w459884 g X y c w →
      ∃ (ϑ : X.K) (W : Polynomial (MvPolynomial (γ ⊕ Fin X.s) ℤ)), w439130.V.w618655.w854558 (G g) y ϑ ∧
        w439130.V.w618655.w596923 (G g) W ∧ W.Monic ∧ w678977 c X.T ϑ W = 0 ∧
        w678977 c X.T ϑ (Polynomial.derivative W) ≠ 0 ∧
        v896987 c X.T ϑ W ∧
        ∀ g' ≥ g, ∀ x : X.K, w439130.V.w618655.w854558 g' y x → ∃ q a,
          w439130.V.w618655.v992012 (G g') q ∧ w439130.V.w618655.w596923 (G g') a ∧
          w002467 c X.T q ≠ 0 ∧ w002467 c X.T q * x = w678977 c X.T ϑ a

def w640298 : Prop :=
  ∀ (g : ℕ) (X : w198709) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
    (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), w459884 g X y c w →
      ∀ (η η' : Fin X.s → X.K) (i₀ : Fin X.s),
        (∀ i, w439130.V.w618655.w854558 g y (η i) ∧ w439130.V.w618655.w854558 g y (η' i)) →
        w965591 X.D η ≠ 0 → w965591 X.D η' ≠ 0 → (∀ i ≠ i₀, η' i = η i) →
          ∃ P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ, w439130.V.w618655.v992012 (G g) P ∧
            w002467 c (fun o => o.elim (η' i₀) η) P = 0 ∧
            w002467 c (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) ≠ 0 ∧
            w002467 c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P) ≠ 0 ∧
            w965591 X.D η' * η' i₀ * w002467 c
                (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) =
              -(w965591 X.D η * η i₀ *
                w002467 c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P))

def w414302 : Prop :=
  ∀ (X : w198709), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
    (∀ β, w965591 X.D (ξ β) ≠ 0) → ∃ (B' : Type) (_ : Fintype B') (η : B' → Fin X.s → X.K)
      (root : B') (par : B' → B') (rk : B' → ℕ) (pos : B' → Fin X.s),
      card B' ≤ 1 + (X.s + 1) * card B ∧ (∀ β i, η β i = X.T i ∨ ∃ β' i', η β i = ξ β' i') ∧
        η root = X.T ∧ w965591 X.D X.T * ∏ i, X.T i = 1 ∧
        (∀ β, w965591 X.D (η β) ≠ 0 ∧ (∀ i, η β i ≠ 0) ∧ rk β ≤ X.s) ∧ rk root = 0 ∧
        (∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, η (par β) i = η β i) ∧
        ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), η β' = ξ β ∘ π

def w065671 : Prop :=
  ∀ (g : ℕ) (X : w198709) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
    (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), w459884 g X y c w → 0 < X.s →
    ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K), card B ≤ g →
      (∀ β i, w439130.V.w618655.w854558 g y (ξ β i)) → (∀ β, w965591 X.D (ξ β) ≠ 0) →
        ∃ (Φ B' : Type) (_ : Fintype Φ) (_ : Fintype B') (𝓜 : w759676.w972680 γ X.s Φ B')
          (ϑ : X.K) (v : Φ → X.K), w069064 (G g) 𝓜 ∧ w439130.V.w618655.w854558 (G g) y ϑ ∧
          (∀ f, w439130.V.w618655.w854558 (G g) y (v f)) ∧ w472808 𝓜 (v064536 c) ∧
          w402444 𝓜 (v064536 c) ∧ w002467 c X.T 𝓜.dl ≠ 0 ∧
          w678977 c X.T ϑ 𝓜.W = 0 ∧
          (∀ f, w002467 c X.T 𝓜.dl * v f = w678977 c X.T ϑ (𝓜.el f)) ∧
          (∀ β', v (𝓜.w353116 β') * w965591 X.D (v ∘ 𝓜.fr β') = 1) ∧
          ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), v ∘ 𝓜.fr β' = ξ β ∘ π

def w284779 : Prop :=
  ∀ (g : ℕ) (X : w198709) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
    (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), w459884 g X y c w → 0 < X.s →
    ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K), card B ≤ g →
      (∀ β i, w439130.V.w618655.w854558 g y (ξ β i)) → (∀ β, w965591 X.D (ξ β) ≠ 0) →
        ∃ 𝒢 : Finset X.K, w439130.V.w618655.Field.w133511 (G g) y 𝒢 ∧
          ∀ (g₁ : ℕ) (δ C : ℝ), g ≤ g₁ → 1 ≤ g₁ * δ →
          C ≤ g₁ → ∀ (F : Type) [Field F] [NumberField F] (g₂ : ℕ) (r : ℝ),
            g₁ + finrank ℚ F ≤ g₂ → 1 ≤ g₂ * r → ∀ (z : w439130.V.v294081 X.K F) (J : ℝ),
              (∀ f ∈ 𝒢, f ∈ z.A) →
              G g₂ * (1 + Real.log |(discr F : ℝ)|) ≤ J → (∀ j, G g₂ * ht (z.val (c j)) ≤ J) →
              (∀ f ∈ 𝒢, ht (z.val f) ≤ C * J) → ∀ a b,
                δ * finrank ℚ F * J ≤
                  w439130.V.w449595
                      (fun β => z.val (w965591 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
                  w403962.w764877 (G g₁) (r * J) fun i => z.val (X.T i)

def w271638 : Prop :=
  ∀ (X : w198709) (γ : Type) [Fintype γ] (c : γ → X.K), X.κ = w439130.V.w618655.gen c →
    ∀ (K₀ : Type) [Field K₀] [CharZero K₀], (⊤ : IntermediateField ℚ K₀).FG →
    ∀ (ι : K₀ →+* X.K) (n : ℕ) (w107538 : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (T₀ : Fin X.s → K₀),
      X.T = ι ∘ T₀ → ∃ (k m : ℕ) (e : Fin k ⊕ Fin X.s ≃ Fin n)
        (δ : Fin k → Derivation ℚ X.K X.K) (ψ : X.K) (j : Fin m → γ), ψ ≠ 0 ∧
        IsTranscendenceBasis ℚ (Sum.elim (c ∘ j) X.T) ∧
        (∀ a, w850248.v901424 X.κ (δ a) ∧ (∀ i, δ a (X.T i) = 0) ∧
          ∀ b, δ a (c (j b)) = 0 ∨ δ a (c (j b)) = 1) ∧
        ∀ u : Fin n → K₀,
          w850248.w965591 (Sum.elim δ X.D) (ι ∘ u ∘ e) = ψ * ι (w850248.w965591 w107538 u)

def w921464 : Prop :=
  ∀ (E : w439130.V.w618655.w198150) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (y : ι → E.K)
    (ρ : E.K), E.w889322 g c → E.w889322 g y → w439130.V.w618655.w854558 g E.y ρ →
      IsIntegral (Algebra.adjoin (w439130.V.w618655.gen c) (Set.range y)) ρ →
        ∃ S : Finset E.K, w439130.V.w618655.Field.w133511 (G g) E.y S ∧ (∀ a ∈ S, a ∈ w439130.V.w618655.gen c) ∧
          ∀ (F : Type) [Field F] (z : w439130.V.v294081 E.K F), (∀ a ∈ S, a ∈ z.A) → (∀ i, y i ∈ z.A) →
            ρ ∈ z.A → ∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ a ∈ S, w (z.val a) ≤ μ) →
              (∀ i, w (z.val (y i)) ≤ 1) →
                w (z.val ρ) ≤ G g * μ ∧ (IsNonarchimedean w → w (z.val ρ) ≤ μ)

def w364625 : Prop :=
  ∀ (g : ℕ) (X : w198709) (τ γ μ : Type) [Fintype τ] [Fintype γ] [Fintype μ]
    (y : τ → X.K) (c : γ → X.K) (w : μ → X.K), w459884 g X y c w →
    ∀ (K₀ : Type) [Field K₀] [CharZero K₀], (⊤ : IntermediateField ℚ K₀).FG →
    ∀ (ι : K₀ →+* X.K) (n : ℕ) (w107538 : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (T₀ : Fin X.s → K₀),
      X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), n + card B ≤ g →
        (∀ a i, w439130.V.w618655.w854558 g y (ι (u a i))) →
        (∀ a, w965591 w107538 (u a) ≠ 0 ∧ w439130.V.w618655.w854558 g y (ι (w965591 w107538 (u a)))) →
          ∃ (ψ : X.K) (S 𝒢 : Finset X.K), w439130.V.w618655.Field.w133511 (G g) y 𝒢 ∧
            (∀ a ∈ S, a ∈ X.κ) ∧ S ⊆ 𝒢 ∧
            ∀ (F : Type) [Field F] (z : w439130.V.v294081 X.K F), (∀ f ∈ 𝒢, f ∈ z.A) → z.val ψ ≠ 0 ∧
              ∀ (w : AbsoluteValue F ℝ) (m : ℝ), 1 ≤ m → (∀ a ∈ S, w (z.val a) ≤ m) →
                ∀ a, ∃ e : Fin X.s → Fin n, z.val (w965591 X.D (ι ∘ u a ∘ e)) ≠ 0 ∧
                  w (z.val ψ * z.val (ι (w965591 w107538 (u a)))) ≤
                    G g * m * w (z.val (w965591 X.D (ι ∘ u a ∘ e))) ∧
                  (IsNonarchimedean w →
                    w (z.val ψ * z.val (ι (w965591 w107538 (u a)))) ≤
                      m * w (z.val (w965591 X.D (ι ∘ u a ∘ e))))

def w395321 : Prop :=
  ∀ (g : ℕ) (X : w198709) (τ γ μ : Type) [Fintype τ] [Fintype γ] [Fintype μ]
    (y : τ → X.K) (c : γ → X.K) (w : μ → X.K), w459884 g X y c w →
    ∀ (K₀ : Type) [Field K₀] [CharZero K₀], (⊤ : IntermediateField ℚ K₀).FG →
    ∀ (ι : K₀ →+* X.K) (n : ℕ) (w107538 : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (T₀ : Fin X.s → K₀),
      X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), n + card B ≤ g →
        (∀ a i, w439130.V.w618655.w854558 g y (ι (u a i))) →
        (∀ a, w965591 w107538 (u a) ≠ 0 ∧ w439130.V.w618655.w854558 g y (ι (w965591 w107538 (u a)))) →
          ∃ 𝒢 : Finset X.K, w439130.V.w618655.Field.w133511 (G g) y 𝒢 ∧
            ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' →
              1 ≤ g' * r → ∀ (z : w439130.V.v294081 X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) →
                G g' * (1 + Real.log |(discr F : ℝ)|) ≤ J → (∀ j, G g' * ht (z.val (c j)) ≤ J) →
                (∀ l, ht (z.val (w l)) ≤ J) → ∀ a b,
                  finrank ℚ F * J ≤ (g + 1) * w439130.V.w449595
                      (fun β => z.val (ι (w965591 w107538 (u β))))
                    (fun β i => z.val (ι (u β i))) a b →
                    w403962.w764877 (G g) (r * J) fun i => z.val (X.T i)

end w403962.w003258.Field
