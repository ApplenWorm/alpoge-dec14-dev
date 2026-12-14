import P.M64548
import P.M31213

set_option autoImplicit false
noncomputable section
namespace w228282.w642562
open Matrix Complex w810138 NumberField IsDedekindDomain
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n : ℕ}

abbrev w870640 := IntermediateField ℚ ℂ
abbrev Y (g n : ℕ) := w300491 g × (w613553 g → ℝ) × (Fin n → ℂ)
abbrev w688233 (g M n : ℕ) := (w529675 g M × w529675 g M) ⊕ (w529675 g M × w529675 g M) ⊕ Fin n
def w151571 (τ : w300491 g) (y : w613553 g → ℚ) (z : Fin g → ℂ) : ℂ :=
  ∑' l : Fin g → ℤ, let a : Fin g → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin g → ℂ := fun j => l j + a j
    let b : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ (b + z) - a ⬝ᵥ b / 2)
def w972207 (M : ℕ) (τ : w300491 g) (p : w613553 g → ℝ) (c : w529675 g M) : ℂ := w151571 τ (fun i => ((c i : ℕ) : ℚ) / M) (w443008 τ p)
def co (M : ℕ) (x : Y g n) : w688233 g M n → ℂ
  | .inl c => w814753 M x.1 c.1 / w814753 M x.1 c.2
  | .inr (.inl c) => w972207 M x.1 x.2.1 c.1 / w972207 M x.1 x.2.1 c.2
  | .inr (.inr j) => ex (x.2.2 j)
def w882505 (M : ℕ) : ℂ := ex (1 / (8 * M ^ 2))
abbrev w772616 (g M n : ℕ) := w529675 g M ⊕ w529675 g M ⊕ Fin n
def w633917 {M : ℕ} (K : w870640) (F : MvPolynomial (w772616 g M n) ℂ) : Prop := (∀ m, F.coeff m ∈ K) ∧
  ∃ e : ℕ × ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => (1, 0)) (Sum.elim (fun _ => (0, 1)) fun _ => (0, 0))) e
def w142202 {M : ℕ} (𝒢 : Set (MvPolynomial (w772616 g M n) ℂ)) : Set (Y g n) := {x | x.1 ∈ w499241 g ∧ ∀ F ∈ 𝒢,
  MvPolynomial.eval (Sum.elim (w814753 M x.1) (Sum.elim (w972207 M x.1 x.2.1) fun j => ex (x.2.2 j))) F = 0}
def w768904 (V : Set (Y g n)) (x : Y g n) : Prop := ∀ (v : Fin g → ℂ) (v' : Fin n → ℂ),
  (∀ (t : ℂ) p', w443008 x.1 p' = w443008 x.1 x.2.1 + t • v → (x.1, p', x.2.2 + t • v') ∈ V) → v = 0 ∧ v' = 0

structure w806956 (g n : ℕ) where
  𝔥 : Lie g
  B : Submodule ℚ (w613553 g → ℚ)
  v₀ : w613553 g → ℚ
  L : Submodule ℚ (Fin n → ℚ)
  w₀ : Fin n → ℚ
abbrev w806956.w459012 (D : w806956 g n) : Submodule ℝ (w613553 g → ℝ) := w534672 ℝ (D.B : Set (w613553 g → ℚ))
abbrev w806956.w205746 (D : w806956 g n) : Submodule ℂ (Fin n → ℂ) := w534672 ℂ (D.L : Set (Fin n → ℚ))
def w806956.v364617 (D : w806956 g n) : Prop := w522554 D.𝔥 ∧ ∀ A ∈ D.𝔥, ∀ b ∈ D.B, A *ᵥ b ∈ D.B
def w806956.v202846 (D : w806956 g n) : Set (Y g n) := {x | x.1 ∈ v232593 D.𝔥 ∧ (x.2.1 - fun i => (D.v₀ i : ℝ)) ∈ D.w459012 ∧
  (x.2.2 - fun j => (D.w₀ j : ℂ)) ∈ D.w205746}
def v540313 (x : Y g n) : Set (Y g n) := {x' | ∀ D : w806956 g n, D.v364617 → x ∈ D.v202846 → x' ∈ D.v202846}
def w806956.w632472 (D : w806956 g n) (N : ℕ) : Prop := v699124 (D.𝔥 : Set (v460876 g ℚ)) N ∧
  (∃ P : v460876 g ℤ, Pᵀ * J (Fin g) ℤ = J (Fin g) ℤ * P ∧ (∀ v, v886128 P *ᵥ v ∈ D.B) ∧ ∀ v ∈ D.B, v886128 P *ᵥ v = (N : ℚ) • v) ∧
  (∀ i, (D.v₀ i).den ∣ N) ∧ (∀ j, (D.w₀ j).den ∣ N) ∧
  ∃ b : Fin n → Fin n → ℤ, (∀ i j, |b i j| ≤ N) ∧ D.L = Submodule.span ℚ (Set.range fun i j => (b i j : ℚ))
def v721114 (x : Y g n) (X : ℝ) : Prop := ∃ (D : w806956 g n) (N : ℕ), D.v364617 ∧ D.v202846 = v540313 x ∧ D.w632472 N ∧ (N : ℝ) ≤ X
def w806956.w625294 (D : w806956 g n) (x : Y g n) : Prop := D.v364617 ∧ w496948 D.𝔥 x.1 ∧ (∀ b ∈ D.w459012, w040329 x.1 *ᵥ b ∈ D.w459012) ∧
  ∀ A ∈ D.𝔥, toR A *ᵥ (x.2.1 - fun i => (D.v₀ i : ℝ)) ∈ D.w459012
def w806956.w906080 (D : w806956 g n) (x : Y g n) : Set (Y g n) :=
  {x' | x'.1 ∈ v460018 D.𝔥 x.1 ∧ x'.2.1 - x.2.1 ∈ D.w459012 ∧ x'.2.2 - x.2.2 ∈ D.w205746}
def v908891 (x x' : Y g n) : Y (g + g) (n + n) :=
  (reindex finSumFinEquiv finSumFinEquiv (fromBlocks x.1 0 0 x'.1),
    Sum.elim (Fin.append (x.2.1 ∘ .inl) (x'.2.1 ∘ .inl)) (Fin.append (x.2.1 ∘ .inr) (x'.2.1 ∘ .inr)),
    Fin.append x.2.2 x'.2.2)
def Lift (M : ℕ) (ξ : w688233 g M n → ℂ) (x : Y g n) : Prop := x.1 ∈ w499241 g ∧ co M x = ξ
def w375998 (M : ℕ) (X : ℝ) (ξ w005195 : w688233 g M n → ℂ) : Prop := ∃ x x', Lift M ξ x ∧ Lift M w005195 x' ∧
  ∃ (D : w806956 (g + g) (n + n)) (N : ℕ), D.v364617 ∧ D.w632472 N ∧ (N : ℝ) ≤ X ∧ v908891 x x' ∈ D.v202846 ∧
    ∀ x'', v908891 x x'' ∈ D.v202846 → x'' ∈ v540313 x'
def w707501 (M : ℕ) (𝒩 : Set (w806956 g n)) (ξ : w688233 g M n → ℂ) : Prop := ∃ x, Lift M ξ x ∧ ∃ D ∈ 𝒩, D.w625294 x ∧
  D.w906080 x ⊆ v540313 x ∧ ∃ x' ∈ D.w906080 x, x' ≠ x

section
variable {κ : Type} [Fintype κ]
def w773707 (K : w870640) (ξ : κ → ℂ) : Set (κ → ℂ) := {w005195 | ∃ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) ∧ w005195 = fun i => σ (ξ i)}
def ht {k : w870640} [NumberField k] (y : κ → k) : ℝ := (∑ i, Height.logHeight₁ (y i)) / Module.finrank ℚ k
def w909225 (k : w870640) [NumberField k] : ℝ := Real.log |(discr k : ℝ)| / Module.finrank ℚ k
def w521768 (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ) : Prop :=
  ∀ a, IsAlgebraic ℚ a → a ∈ O → O.valuation (σ a - a) < 1
def w654877 (k : w870640) [NumberField k] (P : ValuationSubring ℂ → Prop) (t : ℝ) : Prop :=
  ∀ S : Finset (HeightOneSpectrum (𝓞 k)), (∀ v ∈ S, ∃ O, P O ∧ ∀ a : 𝓞 k, O.valuation ((a : k) : ℂ) < 1 ↔ a ∈ v.asIdeal) →
    ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) ≤ t * Module.finrank ℚ k
def w337852 (ξ w005195 : κ → ℂ) (O : ValuationSubring ℂ) : Prop := ∃ σ, w521768 O σ ∧ w005195 = fun i => σ (ξ i)
end
def w839332 {M : ℕ} (ξ : w688233 g M n → ℂ) (O : ValuationSubring ℂ) : Prop := ∃ j, O.valuation (ξ (.inr (.inr j))) ≠ 1

def w506229 : Prop := ∀ g n, w143928 fun M => ∀ (K : w870640) [NumberField K] (𝒢 : Set (MvPolynomial (w772616 g M n) ℂ)) (C : ℝ → ℝ),
  (∀ F ∈ 𝒢, w633917 K F) → ∃ (c κ : ℕ) (𝒩 : Set (w806956 g n)), 𝒩.Finite ∧ ∀ x ∈ w142202 𝒢, ∀ (k : w870640) [NumberField k],
    (∀ i, co M x i ∈ k) → w768904 (w142202 𝒢) x →
    (∀ ε X : ℝ, 0 < ε → 1 ≤ X → ({w005195 ∈ w773707 K (co M x) | w375998 M X (co M x) w005195}.ncard : ℝ) ≤ C ε * X ^ ε) →
      v721114 x (c * (Module.finrank ℚ k : ℝ) ^ κ) ∨ ∃ w005195 ∈ w773707 K (co M x), w707501 M 𝒩 w005195

def w771909 : Prop := ∀ (K : w870640) [NumberField K], ∃ c : ℝ, ∀ (κ : Type) [Fintype κ] (ξ : κ → ℂ) (k : w870640) [NumberField k]
  (T : Finset (κ → ℂ)) (lam : (κ → ℂ) → ℝ), k = K ⊔ IntermediateField.adjoin ℚ (Set.range ξ) → ↑T = w773707 K ξ \ {ξ} →
  (∀ w005195 ∈ T, ∀ (k' : w870640) [NumberField k'], k ≤ k' → (∀ i, w005195 i ∈ k') → w654877 k' (w337852 ξ w005195) (lam w005195)) →
    w909225 k ≤ c * (Module.finrank ℚ k : ℝ) ^ 2 + ∑ w005195 ∈ T, lam w005195
def w231710 : Prop := ∀ g n, w143928 fun M => ∀ (K : w870640) [NumberField K] (𝒢 : Set (MvPolynomial (w772616 g M n) ℂ)),
  (∀ F ∈ 𝒢, w633917 K F) → ∃ C : ℝ, ∀ x ∈ w142202 𝒢, ∀ (k : w870640) [NumberField k] (y : w688233 g M n → k) (t : ℝ), K ≤ k → w882505 M ∈ k →
    (∀ i, (y i : ℂ) = co M x i) → w768904 (w142202 𝒢) x → w654877 k (w839332 (co M x)) t → ht y ≤ C * (w909225 k + t + Module.finrank ℚ k)
def w743030 : Prop := ∀ g n, w143928 fun M => ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∃ 𝒩 : Set (w806956 g n), 𝒩.Finite ∧
  ∀ (x : Y g n) (w005195 : w688233 g M n → ℂ) (k : w870640) [NumberField k] (y : w688233 g M n → k), x.1 ∈ w499241 g → w882505 M ∈ k →
    (∀ i, (y i : ℂ) = co M x i) → (∀ i, w005195 i ∈ k) →
    w654877 k (fun O => w337852 (co M x) w005195 O ∧ (w005195 ≠ co M x ∨ w839332 w005195 O)) (ht y / A + A ^ c) ∨
      w707501 M 𝒩 w005195 ∧ w375998 M (A ^ c) (co M x) w005195
def w205746 : Prop := ∀ g n, w143928 fun M => ∃ c : ℕ, ∀ (x : Y g n) (k : w870640) [NumberField k] (y : w688233 g M n → k),
  x.1 ∈ w499241 g → (∀ i, (y i : ℂ) = co M x i) → v721114 x ((Module.finrank ℚ k + ht y + 2) ^ c)
def w929357 : Prop := w771909 → w231710 → w743030 → w205746 → w506229

def w092648 : Prop := ∀ g, w143928 fun M => ∃ C : ℝ, ∀ τ ∈ w499241 g, ∀ (k : w870640) [NumberField k] (y : w529675 g M × w529675 g M → k),
  w882505 M ∈ k → (∀ c, (y c : ℂ) = w814753 M τ c.1 / w814753 M τ c.2) → ht y ≤ C * (w909225 k + Module.finrank ℚ k)
def w451927 (σ : ℂ ≃+* ℂ) (τ τ' : w300491 g) (u : ℕ → v460876 g ℤ) (p p' : w613553 g → ℝ) (c : ℕ → w613553 g → ℤ) : Prop :=
  (∀ (N N' : ℕ) i, 0 < N' → N ∣ N' → (N : ℤ) ∣ c N i - c N' i) ∧ ∀ (N N' : ℕ) (j : ℤ), 0 < N' → 2 * N ^ 2 ∣ N' → ∃ s : ℂ, s ≠ 0 ∧ ∀ a : w613553 g → ℤ,
    σ (w151571 τ (fun i => (a i : ℚ) / N) (w443008 τ fun i => j * p i / N)) =
      s * w151571 τ' (fun i => ((u N' *ᵥ a) i : ℚ) / N) (w443008 τ' fun i => j * (p' i + c N' i) / N)
def w093650 : Prop := ∀ g σ (τ τ' : w300491 g) u, w180751 σ τ τ' u → (∀ p, ∃ p' c, w451927 σ τ τ' u p p' c) ∧
  (∀ p p' c q q' e, w451927 σ τ τ' u p p' c → w451927 σ τ τ' u q q' e → w451927 σ τ τ' u (p + q) (p' + q') (c + e)) ∧
  ∀ (φ φ' : v460876 g ℤ) p p' c, w040329 τ * toR (v886128 φ) = toR (v886128 φ) * w040329 τ → w502244 u u (v886128 φ) (v886128 φ') →
    w451927 σ τ τ' u p p' c → w451927 σ τ τ' u (toR (v886128 φ) *ᵥ p) (toR (v886128 φ') *ᵥ p') fun N => φ' *ᵥ c N
def w193528 (M : ℕ) (k : w870640) (τ : w300491 g) (p : w613553 g → ℝ) : Prop := ∀ c c', w972207 M τ p c / w972207 M τ p c' ∈ k
def v512523 : Prop := ∀ g, w143928 fun M => ∃ c : ℕ, ∀ τ ∈ w499241 g, ∀ (k : w870640) [NumberField k] (y : w529675 g M × w529675 g M → k),
  w882505 M ∈ k → (∀ c, (y c : ℂ) = w814753 M τ c.1 / w814753 M τ c.2) → ∃ (G : AddSubgroup (w613553 g → ℝ)) (q : (w613553 g → ℝ) → ℝ),
    (∀ p, w193528 M k τ p → p ∈ G) ∧ (∀ p ∈ G, 0 ≤ q p ∧ ∀ p' ∈ G, q (p + p') + q (p - p') = 2 * q p + 2 * q p') ∧
    (∀ p (z : w529675 g M × w529675 g M → k), (∀ c, (z c : ℂ) = w972207 M τ p c.1 / w972207 M τ p c.2) → q p ≤ ht z + c * (ht y + 1)) ∧
    (∀ φ : v460876 g ℤ, w040329 τ * toR (v886128 φ) = toR (v886128 φ) * w040329 τ → ∀ p ∈ G, toR (v886128 φ) *ᵥ p ∈ G ∧
      q (toR (v886128 φ) *ᵥ p) ≤ -((φ * J (Fin g) ℤ * φᵀ * J (Fin g) ℤ).trace : ℝ) * q p) ∧
    ∀ p ∈ G, q p * (Module.finrank ℚ k + ht y + 2) ^ c < 1 → ∃ (e : ℕ) (l : w613553 g → ℤ), 0 < e ∧
      (e : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ c ∧ (e : ℝ) • p = fun i => (l i : ℝ)

end w228282.w642562
