import P.M31363

set_option autoImplicit false
noncomputable section
namespace w399838.K
open MvPolynomial Matrix Filter

def w662836 (K : Type) [Field K] (P : ∀ (α β : Type) [v405338 K α] [v405338 K β], ℕ → Prop) : Prop :=
  ∀ (α β : Type) [v405338 K α] [v405338 K β] (R : ℕ), w524132 R → v811181 K α ≤ R → v811181 K β ≤ R → P α β R

def w061500 : Prop := ∀ R (z : ℂ), w123946 R z → ‖z‖ ≤ R + 1 ∧ (z ≠ 0 → 1 ≤ (R + 1) * ‖z‖) ∧ w123946 R z⁻¹ ∧ (∀ σ : ℂ ≃+* ℂ, w123946 R (σ z)) ∧
  IsIntegral ℤ (R.factorial * z) ∧ (Ab R fun _ V => z ∈ V) ∧ ∀ q : ℚ, z = q → q.den ≤ R ∧ |q.num| ≤ R
def w210990 : Prop := (w662836 ℂ fun α β _ _ R => ∀ (a : α) (b : β), w436018 ℂ R a → w816339 ℂ R a b → w436018 ℂ (A 1 R) b) ∧
  (w662836 ℝ fun α β _ _ R => ∀ (a : α) (b : β), w436018 ℝ R a → w816339 ℝ R a b → w436018 ℝ (A 1 R) b) ∧
  ∀ R (z : ℂ), w524132 R → (w123946 R z → w436018 ℝ (A 1 R) z) ∧ (w436018 ℝ R z → w123946 (A 1 R) z)
def w663842 : Prop := ∀ R (S : Set ℂ), w524132 R → (∀ z ∈ S, w123946 R z) → S.Finite ∧ S.ncard ≤ A 1 R ∧ ∃ ζ, w123946 (A 1 R) ζ ∧ IsIntegral ℤ ζ ∧
  IntermediateField.adjoin ℚ {ζ} = IntermediateField.adjoin ℚ S ∧
  (∀ z ∈ S, ∃ q : Polynomial ℚ, q.natDegree ≤ A 1 R ∧ (∀ i, w123946 (A 1 R) (q.coeff i)) ∧ Polynomial.aeval ζ q = z) ∧
  ∀ [NumberField (IntermediateField.adjoin ℚ S)], Module.finrank ℚ (IntermediateField.adjoin ℚ S) ≤ A 1 R ∧
    |NumberField.discr (IntermediateField.adjoin ℚ S)| ≤ A 1 R
def w064731 : Prop := ∀ (σ τ : Type) [Fintype σ] [Fintype τ] R (x : σ → ℂ) (z : τ → ℂ) k η, w524132 R → Fintype.card σ ≤ R →
  Fintype.card τ ≤ R → w357067 k η x → w816339 ℂ R x z → ∃ k', k ≤ k' ∧ Module.finrank ℚ k' ≤ A 1 R * Module.finrank ℚ k ∧
    w357067 k' (A 1 R * (η + 1)) z
def w047011 : Prop := ∀ (σ : Type) [Fintype σ] R (𝓛 : Set (σ → ℂ)), w524132 R → Fintype.card σ ≤ R → (∀ l ∈ 𝓛, w436018 ℂ R l) →
  let U := {x : σ → ℚ | ∀ l ∈ 𝓛, l ⬝ᵥ (fun i => (x i : ℂ)) = 0}
  let S := {x ∈ U | ∀ i, (x i).den = 1 ∧ |x i| ≤ A 1 R}
  (∀ x ∈ U, (∀ i, (x i).den = 1) → x ∈ AddSubgroup.closure S) ∧ ∀ P : MvPolynomial σ ℂ, P.totalDegree ≤ R →
    (∃ x ∈ U, eval (fun i => (x i : ℂ)) P ≠ 0) → ∃ x ∈ S, eval (fun i => (x i : ℂ)) P ≠ 0

def w126738 {K : Type} [Field K] (T : w385834 K) : Prop := w662836 K fun α β _ _ R => ∀ w (a : α) w' a', Eqv T (A 1 R) w a w' a' →
  ∀ b : β, ∃ b', Eqv T R w (a, b) w' (a', b')
def w879633 : Prop := w126738 w864701
def w388819 : Prop := w126738 w309952
def w570464 : Prop := w126738 w884241
def w316072 (K : Type) [Field K] : Prop := w662836 K fun α β _ _ R => w704041 K R (id : α → α) ∧ w704041 K R (Prod.fst : α × β → α) ∧
  w704041 K R (Prod.snd : α × β → β) ∧ (∀ b : β, w436018 K R b → w704041 K R fun _ : α => b) ∧
  (∀ (γ : Type) [v405338 K γ] (f : α → β) (g : β → γ), w704041 K R f → w704041 K R g → w704041 K (A 1 R) (g ∘ f)) ∧
  (∀ (ι : Type) (s : Finset ι) (f : ι → α → K), s.card ≤ R → (∀ i ∈ s, w704041 K R (f i)) →
    w704041 K (A 1 R) (fun a => ∑ i ∈ s, f i a) ∧ w704041 K (A 1 R) fun a => ∏ i ∈ s, f i a) ∧
  ∀ (T : w385834 K) (f : α → β) S, w704041 K R f → w108942 T R S → w108942 T (A 1 R) fun w a => S w (f a)
def w496632 : Prop := ∀ (σ : Type) [Fintype σ] R (S : (σ → ℂ) → Prop), w524132 R → Fintype.card σ ≤ R → w671894 R S →
  w580425 (A 1 R) S ∧ (w497769 (A 1 R) fun _ => S) ∧ ∀ τ : ℂ ≃+* ℂ, (∀ z, w123946 R z → τ z = z) → ∀ x, S x → S (τ ∘ x)
def w460388 {K : Type} [Field K] (T : w385834 K) : Prop := w662836 K fun α β _ _ R => ∀ S : T.W → α × β → Prop, w108942 T R S → ∀ w a b, S w (a, b) →
  (∃ b', S w (a, b') ∧ w816339 K (A 2 R) a b') ∧ ({b' | S w (a, b')}.Countable → w816339 K (A 2 R) a b ∧ {b' | S w (a, b')}.ncard ≤ A 2 R)
def w403636 : Prop := w460388 w864701
def w536094 : Prop := w460388 w309952
def w568767 : Prop := ∀ R, w524132 R → (∀ S : ℝ → Prop, w580425 R S → (∃ᶠ u in atTop, S u) → ∀ u ≥ (A 1 R : ℝ), S u) ∧
  ∀ S : ℝ × ℝ → Prop, w580425 R S → ∀ t ≥ (A 1 R : ℝ), (∃ᶠ u in atTop, S (t, u)) → ∀ u ≥ t ^ A 1 R, S (t, u)
def w971083 : Prop := ∀ (σ : Type) [Fintype σ] R (S : (σ → ℝ) → Prop), w524132 R → Fintype.card σ ≤ R → w580425 R S →
  (interior {x | S x}).Nonempty → ∃ q : σ → ℚ, (∀ i, w123946 (A 5 R) (q i)) ∧
    ∀ x, dist x (fun i => (q i : ℝ)) ≤ 1 / A 5 R → S x
def w844658 : Prop := ∀ R (S : ValuationSubring ℂ → Unit → Prop), w524132 R → w497769 R S →
  (∀ b, ∃ p : ℕ, p.Prime ∧ b < p ∧ ∃ V : ValuationSubring ℂ, V.valuation p < 1 ∧ S V ()) → Ab R fun _ V => S V ()
def w486047 : Prop := ∀ R (S : ValuationSubring ℂ → ℂ × ℂ → Prop) (V : ValuationSubring ℂ) (c : ℕ), w524132 R → w497769 R S →
  (∀ x y u u', V.valuation u = 1 → V.valuation u' = 1 → S V (x, y) → S V (u * x, u' * y)) →
  (∀ x ∈ V, ∀ y, S V (x, y) → (c.factorial * x) ^ c * y ∈ V) →
  ∀ x ∈ V, ∀ y, S V (x, y) → ((A 1 R).factorial * x) ^ A 1 R * y ∈ V
def w681475 : Prop := ∀ (σ : Type) [Fintype σ] R (U : Submodule ℂ (σ → ℂ)), w524132 R → Fintype.card σ ≤ R → w671894 R (· ∈ U) →
  U = Submodule.span ℂ {x ∈ U | w436018 ℂ (A 5 R) x}

def w841765 : Prop := ∀ (k σ μ ν : Type) [Field k] [Fintype σ] [Fintype ν] R (M : Matrix μ ν (MvPolynomial σ k)), w524132 R →
  Fintype.card σ ≤ R → Fintype.card ν ≤ R → (∀ i j, (M i j).totalDegree ≤ R) →
  (∀ x, M *ᵥ x = 0 → x ∈ Submodule.span (MvPolynomial σ k) {y | M *ᵥ y = 0 ∧ ∀ j, (y j).totalDegree ≤ A 1 R}) ∧
  ∀ x d, (∀ i, ((M *ᵥ x) i).totalDegree ≤ d) → ∃ y, M *ᵥ y = M *ᵥ x ∧ ∀ j, (y j).totalDegree ≤ A 1 R * (d + 1)
def w259524 : Prop := ∀ (σ μ ν : Type) [Fintype σ] [Fintype ν] R (M : Matrix μ ν (MvPolynomial σ ℂ)), w524132 R →
  Fintype.card σ ≤ R → Fintype.card ν ≤ R → (∀ i j, v071449 R (M i j)) → Ab (A 3 R) fun _ V => ∀ x,
    (∀ i m, ((M *ᵥ x) i).coeff m ∈ V) → ∃ y, M *ᵥ y = M *ᵥ x ∧ ∀ j m, (y j).coeff m ∈ V
def w660895 : Prop := ∀ (α σ : Type) [v405338 ℂ α] [Fintype σ] R (S : α × (σ → ℂ) → Prop) a, w524132 R → v811181 ℂ α ≤ R → Fintype.card σ ≤ R →
  w671894 R S → let I := vanishingIdeal ℂ {x | S (a, x)}
  I.minimalPrimes.ncard ≤ A 4 R ∧ ∀ q ∈ insert I I.minimalPrimes, q = Ideal.span {f ∈ q | f.totalDegree ≤ A 4 R} ∧
    (w436018 ℂ R a → q = Ideal.span {f ∈ q | v071449 (A 9 R) f})
def w902830 : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [Algebra (MvPolynomial σ ℂ) L] R (η : L)
  (q : Polynomial (MvPolynomial σ ℂ)), w524132 R → Fintype.card σ ≤ R → Function.Injective (algebraMap (MvPolynomial σ ℂ) L) →
  q.Monic → Irreducible q → q.natDegree ≤ R → (∀ i, (q.coeff i).totalDegree ≤ R) → Polynomial.aeval η q = 0 →
  let N := {g : Fin q.natDegree → MvPolynomial σ ℂ |
    IsIntegral (MvPolynomial σ ℂ) ((∑ i, g i • η ^ (i : ℕ)) / Polynomial.aeval η q.derivative)}
  ∀ g ∈ N, g ∈ Submodule.span (MvPolynomial σ ℂ) {g' ∈ N | ∀ i, (g' i).totalDegree ≤ A 9 R}

end w399838.K
