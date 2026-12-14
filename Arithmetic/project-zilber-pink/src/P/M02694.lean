import P.M85544

set_option autoImplicit false
noncomputable section
namespace w581521.w476154
open Matrix
variable (p : ℕ) [Fact p.Prime]
structure w342987 where
  Λ : Type
  [r : NormedCommRing Λ]
  [al : NormedAlgebra ℚ_[p] Λ]
  [w204465 : IsUltrametricDist Λ]
  [on : NormOneClass Λ]
  G : Type
  [w779923 : Group G]
  a : G →* Λ ≃ₐ[ℚ_[p]] Λ
  χ : G →* ℤ_[p]ˣ
  𝒪 : Set (Subgroup G)
attribute [instance] w342987.r w342987.al w342987.w204465 w342987.on w342987.w779923
variable {p} (S : w342987 p) {κ κ' : Type} [Fintype κ] [DecidableEq κ]
def w536022 {R : Type} [Norm R] (r : ℝ) (A : Matrix κ' κ R) : Prop := ∀ i j, ‖A i j‖ ≤ r
namespace w342987
def up (A : Matrix κ' κ ℚ_[p]) : Matrix κ' κ S.Λ := A.map (algebraMap ℚ_[p] S.Λ)
def z (g : S.G) : ℚ_[p] := ((S.χ g : ℤ_[p]) : ℚ_[p]) - 1
def w409063 (N : Subgroup S.G) (x : S.Λ) : Prop := ∀ g ∈ N, S.a g x = x
def w873598 (ρ : S.G → Matrix κ κ ℚ_[p]) : Prop := ∀ ε : ℝ, 0 < ε → ∃ N ∈ S.𝒪, ∀ g ∈ N, w536022 ε (ρ g - 1)
def w236054 (N : Subgroup S.G) (ρ : S.G → Matrix κ κ ℚ_[p]) : Prop := ρ 1 = 1 ∧ ∀ g ∈ N, ∀ h ∈ N, ρ (g * h) = ρ g * ρ h
def w476154 (ρ : S.G → Matrix κ κ ℚ_[p]) (Θ : Matrix κ κ S.Λ) : Prop := ∃ (B B' : Matrix κ κ S.Λ) (C : ℝ), ∃ N ∈ S.𝒪, B * B' = 1 ∧
  ∀ g ∈ N, (∀ i j, S.w409063 N ((B' * S.up (ρ g) * B.map (S.a g)) i j)) ∧
    w536022 (C * ‖S.z g‖ ^ 2) (S.up (ρ g) * B.map (S.a g) * B' - 1 - S.z g • Θ)
open Classical in
structure w611102 (ζ : ℕ → S.Λ) (A : Subalgebra ℚ_[p] S.Λ) : Prop where
  odd : 2 < p
  iso : ∀ g x, ‖S.a g x‖ = ‖x‖
  w831843 : ∀ N ∈ S.𝒪, N.Normal ∧ N.FiniteIndex ∧ (∀ N' ∈ S.𝒪, ∃ N'' ∈ S.𝒪, N'' ≤ N ⊓ N') ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ u : ℤ_[p]ˣ, ‖u.1 - 1‖ ≤ ε → ∃ g ∈ N, S.χ g = u
  w344779 : ∀ ε : ℝ, 0 < ε → ∃ N ∈ S.𝒪, ∀ g ∈ N, ‖S.z g‖ ≤ ε
  w942729 : Dense (A : Set S.Λ) ∧ ∀ y ∈ A, (∀ g, S.a g y ∈ A) ∧ ∃ N ∈ S.𝒪, S.w409063 N y
  bas : ∀ N ∈ S.𝒪, ∃ (n : ℕ) (x y : Fin n → S.Λ) (α : S.Λ),
    (∀ w, w = α ∨ (∃ i, w = x i ∨ w = y i) → w ∈ A ∧ S.w409063 (N ⊓ S.χ.ker) w ∧ ‖w‖ ≤ p) ∧
    (∀ h ∈ S.χ.ker, ∑ i, x i * S.a h (y i) = if h ∈ N then 1 else 0) ∧
    ∑ᶠ c : S.χ.ker ⧸ N.subgroupOf S.χ.ker, S.a c.out.1 α = 1
  w022064 : ζ 0 = 1 ∧ ∑ i ∈ Finset.range p, ζ 1 ^ i = 0 ∧ ∀ j, ζ (j + 1) ^ p = ζ j ∧ ‖ζ j‖ ≤ 1 ∧
    ∀ g, S.a g (ζ j) = ζ j ^ (S.χ g).1.appr j
  cyc : ∀ x ∈ A, S.w409063 S.χ.ker x → ‖x‖ ≤ 1 →
    x ∈ AddSubgroup.closure {w | ∃ c ∈ A, ∃ j i, S.w409063 ⊤ c ∧ ‖c‖ ≤ p ∧ w = c * ζ j ^ i}
end w342987
def w142417 (Q : ∀ {p : ℕ} [Fact p.Prime], w342987 p → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : w342987 p) ζ A,
  CompleteSpace S.Λ → S.w611102 ζ A → Q S
def w407817 (Q : ∀ {p : ℕ} [Fact p.Prime] (S : w342987 p) {κ : Type} [Fintype κ] [DecidableEq κ], (S.G → Matrix κ κ ℚ_[p]) → Prop) :
    Prop := w142417 fun S => ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (ρ : S.G → Matrix κ κ _), Q S ρ

def w187040 : Prop := w142417 fun {p _} S => ∀ N ∈ S.𝒪, ∃ N' ∈ S.𝒪, N' ≤ N ∧ ∀ γ ∈ N', S.χ γ ≠ 1 → ∀ x, S.w409063 (N ⊓ S.χ.ker) x →
  (∃ x₀ y, S.w409063 (N ⊓ S.χ.ker) y ∧ S.a γ x₀ = x₀ ∧ x = x₀ + (S.a γ y - y) ∧ ‖x₀‖ ≤ p ^ 5 * ‖x‖ ∧ ‖y‖ ≤ p ^ 5 * ‖x‖) ∧
  (S.a γ (S.a γ x - x) = S.a γ x - x → S.a γ x = x) ∧
  (S.a γ x = x → ∀ g ∈ N, ‖S.z g‖ ≤ ‖S.z γ‖ → S.a g x = x)
def w583614 : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : w342987 p) ζ A, S.w611102 ζ A → ∀ x, S.w409063 ⊤ x → x ∈ closure {y | y ∈ A ∧ S.w409063 ⊤ y}
def v998734 : Prop := w407817 fun {p _} S κ _ _ ρ => S.w873598 ρ → ∀ N ∈ S.𝒪, ∀ r : ℝ, S.w236054 N ρ → 0 ≤ r → r * p < 1 → (∀ g ∈ N, w536022 r (ρ g - 1)) →
  ∃ B : Matrix κ κ S.Λ, w536022 (r * p) (B - 1) ∧ ∀ h ∈ N ⊓ S.χ.ker, S.up (ρ h) * B.map (S.a h) = B
def w024916 : Prop := ∀ (A : Type) [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A] [NormOneClass A] (γ : A →+* A) (c r : ℝ),
  1 ≤ c → 0 ≤ r → r * c ^ 3 < 1 → (∀ x, ‖γ x‖ = ‖x‖) →
  (∀ x, ∃ x₀ y, γ x₀ = x₀ ∧ x = x₀ + (γ y - y) ∧ ‖x₀‖ ≤ c * ‖x‖ ∧ ‖y‖ ≤ c * ‖x‖) → ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
    (U : Matrix κ κ A), w536022 r (U - 1) → ∃ B U' : Matrix κ κ A, w536022 (r * c) (B - 1) ∧ w536022 (r * c) (U' - 1) ∧ U'.map γ = U' ∧ U * B.map γ = B * U'
def w291520 : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : w342987 p) (κ : Type) [Fintype κ] [DecidableEq κ] (U : Matrix κ κ S.Λ) (z : ℚ_[p]),
  CompleteSpace S.Λ → 2 < p → w536022 (p : ℝ)⁻¹ (U - 1) → ‖z - 1‖ < 1 → z ≠ 1 → (∃ Θ, w536022 ‖z - 1‖⁻¹ Θ ∧ ∀ k : ℕ,
    w536022 (‖z ^ k - 1‖ ^ 2 / ‖z - 1‖ ^ 2) (U ^ k - 1 - (z ^ k - 1) • Θ)) ∧
  ∀ (w : ℚ_[p]) (ε : ℝ), ‖w - 1‖ ≤ ‖z - 1‖ → 0 < ε → ∃ k : ℕ, ‖z ^ k - w‖ ≤ ε
def w755360 : Prop := w142417 fun {p _} S => ∀ N ∈ S.𝒪, ∃ C : ℝ, ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (ρ : S.G → Matrix κ κ ℚ_[p]),
  S.w873598 ρ → S.w236054 N ρ → (∀ g ∈ N, w536022 ((p : ℝ)⁻¹ ^ 20) (ρ g - 1)) → ∃ Θ, S.w476154 ρ Θ ∧ w536022 C Θ
def w670887 : Prop := w407817 fun {p _} S κ _ _ ρ => ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (ρ' : S.G → Matrix κ' κ' ℚ_[p])
  (T : Matrix κ' κ ℚ_[p]) Θ w223361,
  S.w476154 ρ Θ → S.w476154 ρ' w223361 → (∃ N ∈ S.𝒪, ∀ g ∈ N, T * ρ g = ρ' g * T) → S.up T * Θ = w223361 * S.up T
def w885430 : Prop := w407817 fun S _ _ _ ρ => ∀ Θ g, S.w236054 ⊤ ρ → S.w476154 ρ Θ → S.up (ρ g) * Θ.map (S.a g) = Θ * S.up (ρ g)
def w538605 : Prop := w407817 fun S _ _ _ ρ => ∀ N ∈ S.𝒪, ∀ Θ (ε : ℝ), S.w873598 ρ → S.w236054 N ρ → S.w476154 ρ Θ → 0 < ε → ∃ δ : ℝ, 0 < δ ∧
  ∀ ρ' w223361, S.w873598 ρ' → S.w236054 N ρ' → S.w476154 ρ' w223361 → (∀ g ∈ N, w536022 δ (ρ' g - ρ g)) → w536022 ε (w223361 - Θ)
def w748115 : Prop := ∀ (p : ℕ) [Fact p.Prime] (S S' : w342987 p) (f : S.Λ →ₐ[ℚ_[p]] S'.Λ) (κ : Type) [Fintype κ] [DecidableEq κ] ρ ρ'
  (Θ : Matrix κ κ S.Λ), (∀ x, ‖f x‖ ≤ ‖x‖) → (∀ N ∈ S.𝒪, ∃ N' ∈ S'.𝒪, ∀ σ ∈ N', ∃ g ∈ N, ρ' σ = ρ g ∧ S'.χ σ = S.χ g ∧
    ∀ x, f (S.a g x) = S'.a σ (f x)) → S.w476154 ρ Θ → S'.w476154 ρ' (Θ.map f)
def w279745 : Prop := w407817 fun S κ _ _ ρ => ∀ w : κ → ℤ, (∃ N ∈ S.𝒪, ∀ g ∈ N, ρ g = diagonal fun i => (S.z g + 1) ^ w i) →
  S.w476154 ρ (diagonal fun i => (w i : S.Λ))
def w025473 : Prop := w407817 fun {p _} S κ _ _ ρ => ∀ N ∈ S.𝒪, ∀ Θ (Q : MvPolynomial (κ × κ) ℚ_[p]), S.w873598 ρ → S.w236054 N ρ → S.w476154 ρ Θ →
  (∀ g ∈ N, MvPolynomial.eval (fun i => ρ g i.1 i.2) Q = 0) → ∀ M, Polynomial.X ^ M ∣ MvPolynomial.aeval (fun i =>
    (∑ k ∈ Finset.range M, (Polynomial.X : Polynomial S.Λ) ^ k • (((k.factorial : ℚ_[p])⁻¹ • Θ ^ k).map Polynomial.C)) i.1 i.2) Q
def w942839 : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : w342987 p) ζ, S.w611102 ζ ⊤ → ∃ (S' : w342987 p) (ι : S.Λ →ₐ[ℚ_[p]] S'.Λ) (e : S'.G ≃* S.G),
  CompleteSpace S'.Λ ∧ S'.w611102 (ι ∘ ζ) ι.range ∧ (∀ x, ‖ι x‖ = ‖x‖) ∧ (∀ g, S'.χ g = S.χ (e g) ∧ ∀ x, S'.a g (ι x) = ι (S.a (e g) x)) ∧
    (∀ N, N ∈ S'.𝒪 ↔ N.map e.toMonoidHom ∈ S.𝒪) ∧ ∀ (S₀ : w342987 p) (f : S.Λ →ₐ[ℚ_[p]] S₀.Λ), CompleteSpace S₀.Λ →
      (∀ x, ‖f x‖ ≤ ‖x‖) → ∃ f' : S'.Λ →ₐ[ℚ_[p]] S₀.Λ, f'.comp ι = f ∧ ∀ x, ‖f' x‖ ≤ ‖x‖

open w245920 (w509195 w938593 w855840 w854281 w612381 w043453 w765278 v729306)
def w811198 : Prop := ∀ (p : ℕ) (ν : AbsoluteValue ℂ ℝ) (K : Subfield ℂ) (b : Finset ℂ) (r : ℝ), p.Prime → IsNonarchimedean ν →
  ν p < 1 → (∀ a ∈ K, (ν a < 1 → ν a ≤ ν p) ∧ (ν a ≤ 1 → ∃ c ∈ K, ν (a - c ^ p) < 1)) →
  (∀ σ : w509195, (∀ a ∈ K, σ a = a) → ∀ a, IsAlgebraic K a → ν (σ a) = ν a) → (∀ a ∈ b, IsAlgebraic K a) → r < 1 →
  ∃ y ∈ Subfield.closure (K ∪ b ∪ {ζ | ∃ j, ζ ^ p ^ j = 1} : Set ℂ), ν y ≤ 1 ∧ ∀ σ : w509195, (∀ a ∈ K, σ a = a) →
    (∀ ζ j, ζ ^ p ^ j = 1 → σ ζ = ζ) → (∃ a ∈ b, σ a ≠ a) → r < ν (σ y - y)
structure w558391 (u : w938593 p) (S : w342987 p) (ι : ℂ ≃+* S.Λ) (k : S.G →* w509195) : Prop where
  cp : CompleteSpace S.Λ ∧ (∀ x, ‖ι x‖ = u.v.ν x) ∧ ∀ c, algebraMap ℚ_[p] S.Λ c = ι (u.j c)
  w670872 : Function.Injective k ∧ Set.range k = u.G ∅ ∧ ∀ g, w855840 (k g) (S.χ g) ∧ ∀ x, S.a g (ι x) = ι (k g x)
  w955998 : (∀ N ∈ S.𝒪, ∃ b, u.w123946 b ∧ ∀ g, g ∈ N ↔ k g ∈ u.G b) ∧ ∀ b, u.w123946 b → ∃ N ∈ S.𝒪, ∀ g ∈ N, k g ∈ u.G b
def w994896 : Prop := ∀ (p : ℕ) [Fact p.Prime] (u : w938593 p), (∀ σ : w509195, (∀ a ∈ u.K, σ a = a) → ∃ τ ∈ u.G ∅, ∀ a, IsAlgebraic u.K a → τ a = σ a) ∧
  (∀ z : ℤ_[p]ˣ, ∃ σ ∈ u.G ∅, w855840 σ z) ∧ ∀ (j : ℕ) (ζ : ℂ), ζ ^ p ^ j = 1 →
    (∀ x ∈ Subfield.closure (insert ζ u.K), u.v.ν x ≤ 1 → x ∈ Subring.closure (insert ζ u.W)) ∧
    IsDiscreteValuationRing (Subring.closure (insert ζ u.W : Set ℂ))
def w663842 : Prop := ∀ (p : ℕ) [Fact p.Prime] (u : w938593 p), 2 < p → ∃ S ι k ζ A, w558391 u S ι k ∧ S.w611102 ζ A ∧ ∀ x, ι x ∈ A → IsAlgebraic u.K x

def w021657 : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (e : PowerSeries O →+* ℂ) (b : Finset ℂ),
  Function.Injective e → (∀ x ∈ b, IsAlgebraic e.range x) → IsIntegrallyClosed (PowerSeries O) ∧
    ∃ (n : ℕ) (x : Fin (n + 1) → ℂ), x 0 = 1 ∧ LinearIndependent e.range x ∧ ∀ y, y ∈ Submodule.span e.range (Set.range x) ↔
      y ∈ Subfield.closure (e.range ∪ b : Set ℂ) ∧ IsIntegral e.range y
variable (u : w938593 p) (e : PowerSeries u.W →+* ℂ) (t : ℕ → ℂ)
def w816339 : Prop := t 0 = e .X ∧ ∀ j, t (j + 1) ^ p = t j
def w517287 : Set w509195 := {σ | σ ∈ w612381 e ∧ ∀ j, σ (t j) = t j}
def w175255 (Q : ∀ {p : ℕ} [Fact p.Prime] (u : w938593 p), (PowerSeries u.W →+* ℂ) → (ℕ → ℂ) → Subring ℂ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (u : w938593 p) e t O, 2 < p → w245920.w676963 u e O → w816339 u e t → Q u e t O
def w485410 : Prop := w175255 fun u e t _ => ∃ u' s, w043453 u e u' s ∧ ∀ j, s (t j) ∈ u'.K
def w491011 : Prop := w175255 fun {p _} u e t _ => ∀ (j : ℕ) (ζ : ℂ), ζ ^ p ^ j = 1 → ∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O')
  (_ : IsDiscreteValuationRing O') (e' : PowerSeries O' →+* ℂ), Function.Injective e' ∧
    e'.range = Subring.closure (e.range ∪ {t j, ζ} : Set ℂ)
def w876214 : Prop := w175255 fun {p _} u e t O => ∀ u' s x (m : ℕ), w043453 u e u' s → (∀ j, s (t j) ∈ u'.K) → (p : ℂ) ^ m * x ∈ O →
  (∀ σ ∈ w517287 u e t, u'.v.ν (s (σ x)) ≤ 1) → x ∈ O
def w496632 : Prop := w175255 fun u e t O => ∀ s s' : O →+* ℂ, (∀ a : O, (∀ σ ∈ w517287 u e t, σ a = a) → s a = s' a) →
  ∃ σ ∈ w517287 u e t, ∀ a a' : O, σ a = a' → s a' = s' a
def w973852 : Prop := w175255 fun {p _} u e t O => ∀ u' s (b : Finset ℂ) (r : ℝ), w043453 u e u' s → (∀ j, s (t j) ∈ u'.K) → r < 1 →
  (∀ σ ∈ w517287 u e t, ∀ a ∈ b, σ a ∈ b) → ∀ h ∈ w517287 u e t, w855840 (p := p) h 1 → (∃ a ∈ b, h a ≠ a) → ∃ y ∈ O,
    (∀ σ ∈ w517287 u e t, w855840 (p := p) σ 1 → (∀ a ∈ b, σ a = a) → σ y = y) ∧ r < u'.v.ν (s (h y - y))
def w581013 {n : ℕ} (ρ : w509195 → w427199 n ℤ_[p]) : Prop := w765278 (w612381 e) (fun _ => True) ρ ∧ ∀ V : ValuationSubring ℂ, (∀ f, e f ∈ V) →
  (p : ℂ)⁻¹ ∈ V → ∀ σ ∈ w612381 e, (∀ a ∈ V, V.valuation (σ a - a) < 1) → ρ σ = 1
def w881677 : Prop := w175255 fun {p _} u e _ O => ∀ n (ρ : w509195 → w427199 n ℤ_[p]) (ε : ℝ), w581013 u e ρ → 0 < ε → ∀ h ∈ w612381 e, ¬ w536022 ε (ρ h - 1) →
  ∃ (m k : ℕ) (x y : Fin k → O), (∀ σ ∈ w612381 e, w536022 ε (ρ σ - 1) → ∀ i, σ (x i) = x i ∧ σ (y i) = y i) ∧
    ∑ i, x i * (h (y i) - y i) = (p : ℂ) ^ m
def w041253 : Prop := w175255 fun {p _} u e t O => ∀ n (ρ : w509195 → w427199 n ℤ_[p]) u' s, w581013 u e ρ → w043453 u e u' s → (∀ j, s (t j) ∈ u'.K) →
  ∃ (S : w342987 p) (k : S.G →* w509195), (∃ ζ A, S.w611102 ζ A) ∧ CompleteSpace S.Λ ∧ Set.range k = w517287 u e t ∧ (S.w873598 fun g => v729306 (ρ (k g))) ∧
    ∀ (u₀ : w938593 p) S₀ ι₀ k₀ (s₀ : O →+* ℂ), w558391 u₀ S₀ ι₀ k₀ → (∀ a : O, a.1 ∈ e.range ∨ a.1 ∈ Set.range t → s₀ a ∈ u₀.W) →
      ∃ f : S.Λ →ₐ[ℚ_[p]] S₀.Λ, (∀ x, ‖f x‖ ≤ ‖x‖) ∧ (∀ N ∈ S.𝒪, ∃ N' ∈ S₀.𝒪, ∀ σ ∈ N', ∃ g ∈ N, S₀.χ σ = S.χ g ∧
        (∀ a a' : O, k g a = a' → k₀ σ (s₀ a) = s₀ a') ∧ ∀ x, f (S.a g x) = S₀.a σ (f x)) ∧
        (u₀ = u' → (∀ a, s₀ a = s a) → ∀ x, (∀ g, f (S.a g x) = 0) → x = 0)
def w312615 : Prop := w291520 → w187040
def w725274 : Prop := w187040 → v998734 → w024916 → w291520 → w755360
def w098674 : Prop := w187040 → w670887
def w037117 : Prop := w670887 → w885430
def w178750 : Prop := w755360 → w670887 → w538605
def w147228 : Prop := w755360 → w670887 → w025473
def w232696 : Prop := w811198 → w994896 → w663842
def w335698 : Prop := w994896 → w491011
def w287713 : Prop := w491011 → w021657 → w876214
def w264408 : Prop := w811198 → w994896 → w491011 → w973852
def w750956 : Prop := w942839 → w994896 → w021657 → w491011 → w876214 → w496632 → w973852 → w881677 → w041253
def w928124 : Prop := w755360 → w670887 → w885430 → w538605 → w748115 → w279745 → w025473 → w994896 → w663842 → w485410 → w041253 → w245920.w315102
def w369978 : Prop := w583614 → w994896 → w663842 → w245920.w194293
end w581521.w476154
