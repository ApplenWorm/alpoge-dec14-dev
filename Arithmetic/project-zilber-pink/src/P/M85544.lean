import P.M32103

set_option autoImplicit false
noncomputable section
namespace w581521.w245920
open Matrix Filter Topology
open w692049 (w793557)

abbrev w509195 := ℂ ≃+* ℂ
structure w938593 (p : ℕ) [Fact p.Prime] where
  v : w793557 p
  K : Subfield ℂ
  W : Subring ℂ
  j : ℚ_[p] →+* ℂ
  hW : ∀ a, a ∈ W ↔ a ∈ K ∧ v.ν a ≤ 1
  hj : ∀ a, j a ∈ K ∧ v.ν (j a) = ‖a‖
  w619158 : ∀ x : ℕ → ℂ, Tendsto (fun i => v.ν (x (i + 1) - x i)) atTop (𝓝 0) →
    ∃ a, Tendsto (fun i => v.ν (x i - a)) atTop (𝓝 0) ∧ ((∀ i, x i ∈ K) → a ∈ K)
  w420516 : (∀ a ∈ K, v.ν a < 1 → v.ν a ≤ (p : ℝ)⁻¹) ∧ ∀ a, v.ν a ≤ 1 → ∃ b ∈ K, v.ν (a - b) < 1
  den : ∀ a (ε : ℝ), 0 < ε → ∃ b, IsAlgebraic K b ∧ v.ν (a - b) < ε
  w007366 : ∀ a, v.σ a ∈ K ↔ a ∈ K
variable {p n : ℕ} [Fact p.Prime] (u : w938593 p)
def w938593.G (b : Finset ℂ) : Set w509195 := {σ | (∀ a, u.v.ν (σ a) = u.v.ν a) ∧ (∀ a ∈ u.K, σ a = a) ∧ ∀ a ∈ b, σ a = a}
def w938593.w123946 (b : Finset ℂ) : Prop := ∀ a ∈ b, IsAlgebraic u.K a
def w765278 (G : Set w509195) (w123946 : Finset ℂ → Prop) (ρ : w509195 → w427199 n ℤ_[p]) : Prop := ρ 1 = 1 ∧ (∀ σ ∈ G, ∀ τ ∈ G, ρ (σ * τ) = ρ σ * ρ τ) ∧
  ∀ ε : ℝ, 0 < ε → ∃ b, w123946 b ∧ ∀ σ ∈ G, (∀ a ∈ b, σ a = a) → ∀ i i', ‖(ρ σ - 1) i i'‖ < ε
def w938593.v208099 (b : Finset ℂ) (ρ : w509195 → w427199 n ℤ_[p]) : Prop := u.w123946 b ∧ w765278 (u.G b) u.w123946 ρ
def v729306 (A : w427199 n ℤ_[p]) : w427199 n ℚ_[p] := A.map (↑)
abbrev w704041 (n : ℕ) (R : Type) [CommRing R] := MvPolynomial (Fin n × Fin n) R
def ev {R : Type} [CommRing R] (j : ℚ_[p] →+* R) (Q : w704041 n ℚ_[p]) (A : w427199 n R) : R := MvPolynomial.eval₂ j (fun i => A i.1 i.2) Q
def w477691 (j : ℚ_[p] →+* ℂ) (Q : w704041 n ℚ_[p]) (Θ : w427199 n ℂ) : Prop := ∀ N, Polynomial.X ^ N ∣ ev (Polynomial.C.comp j) Q
  (∑ i ∈ Finset.range N, (Polynomial.X : Polynomial ℂ) ^ i • (((i.factorial : ℂ)⁻¹ • Θ ^ i).map Polynomial.C))
def w855840 (σ : w509195) (z : ℤ_[p]ˣ) : Prop := ∀ (i : ℕ) (ζ : ℂ), ζ ^ p ^ i = 1 → σ ζ = ζ ^ z.1.appr i
def w854281 (O : Subring ℂ) (s : O →+* ℂ) (G G' : Set w509195) (ρ ρ' : w509195 → w427199 n ℤ_[p]) : Prop := ∀ σ ∈ G, ∀ σ' ∈ G',
  (∀ a a' : O, σ a = a' → σ' (s a) = s a') → ρ' σ' = ρ σ
structure w676963 (e : PowerSeries u.W →+* ℂ) (O : Subring ℂ) : Prop where
  inj : Function.Injective e
  alg : ∀ a : ℂ, IsAlgebraic e.range a
  int : ∀ a, a ∈ O ↔ IsIntegral e.range a
def w612381 {A : Type} [CommRing A] (e : A →+* ℂ) : Set w509195 := {σ | ∀ f, σ (e f) = e f}
def w043453 (e : PowerSeries u.W →+* ℂ) (u' : w938593 p) (s : ℂ →+* ℂ) : Prop :=
  ∀ f, s (e f) ∈ u'.W ∧ (u'.v.ν (s (e f)) < 1 ↔ (p : PowerSeries u.W) ∣ f)
structure w476154 (S : w938593 p → (w509195 → w427199 n ℤ_[p]) → w427199 n ℂ) : Prop where
  w358394 : ∀ (u : w938593 p) b ρ ρ' (h : w427199 n ℚ_[p]), u.v208099 b ρ → u.v208099 b ρ' → (∀ σ ∈ u.G b, h * v729306 (ρ σ) = v729306 (ρ' σ) * h) →
    h.map u.j * S u ρ = S u ρ' * h.map u.j
  nat : ∀ (u u' : w938593 p) (s : ℂ →+* ℂ) b b' ρ ρ', (∀ a, u'.v.ν (s a) = u.v.ν a) → (∀ a ∈ u.K, s a ∈ u'.K) → u.v208099 b ρ →
    u'.v208099 b' ρ' → w854281 ⊤ (s.comp (Subring.subtype ⊤)) (u.G b) (u'.G b') ρ ρ' → S u' ρ' = (S u ρ).map s
  w138151 : ∀ (u : w938593 p) b ρ, u.v208099 b ρ → ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ ρ', u.v208099 b ρ' →
    (∀ σ ∈ u.G b, ∀ i i', ‖(ρ' σ - ρ σ) i i'‖ < η) → ∀ i i', u.v.ν ((S u ρ' - S u ρ) i i') < ε
  loc : ∀ (u : w938593 p) b ρ Q, u.v208099 b ρ → (∀ σ ∈ u.G b, ev (RingHom.id _) Q (v729306 (ρ σ)) = 0) → w477691 u.j Q (S u ρ)
  cyc : ∀ (u : w938593 p) b ρ (w : Fin n → ℤ), u.v208099 b ρ → (∀ σ ∈ u.G b, ∀ z : ℤ_[p]ˣ, w855840 σ z → ρ σ = diagonal fun i => (z ^ w i).1) →
    S u ρ = diagonal fun i => (w i : ℂ)
  w754461 : ∀ (u : w938593 p) (e : PowerSeries u.W →+* ℂ) (O : Subring ℂ) (s₀ : O →+* ℂ) ρ ρ₀ (Q : w704041 n ℚ_[p]), w676963 u e O → w765278 (w612381 e) (fun _ => True) ρ →
    (∀ V : ValuationSubring ℂ, (∀ f, e f ∈ V) → (p : ℂ)⁻¹ ∈ V → ∀ σ ∈ w612381 e, (∀ a ∈ V, V.valuation (σ a - a) < 1) → ρ σ = 1) →
    (∀ f (a : O), a.1 = e f → s₀ a = (PowerSeries.constantCoeff f : u.W).1) → u.v208099 ∅ ρ₀ → w854281 O s₀ (w612381 e) (u.G ∅) ρ ρ₀ →
    (∀ (u' : w938593 p) (s : ℂ →+* ℂ) ρ', w043453 u e u' s → u'.v208099 ∅ ρ' → w854281 ⊤ (s.comp (Subring.subtype ⊤)) (w612381 e) (u'.G ∅) ρ ρ' → ev u'.j Q (S u' ρ') = 0) →
    ev u.j Q (S u ρ₀) = 0
def w315102 : Prop := ∀ (p n : ℕ) [Fact p.Prime], 2 < p → ∃ S, w476154 (p := p) (n := n) S
def w194293 : Prop := ∀ (p : ℕ) [Fact p.Prime] (u : w938593 p) (a : ℂ), 2 < p → ((∀ σ ∈ u.G ∅, σ a = a) → a ∈ u.K) ∧
  (a ∈ u.K → u.v.σ a = a → a ∈ u.j.range)

def v601406 (D : w063846) (Q : MvPolynomial (Fin D.n) ℚ) : Prop := ∀ x : w295602 D.n ℚ,
  ∑ i, MvPolynomial.pderiv i Q * ((ad D.L ℚ x).map MvPolynomial.C *ᵥ MvPolynomial.X) i = 0
def w704268 {D : w063846} (C : D.v410370) (σ : w509195) (y y' : w295602 D.n ℝ) (a : w427199 D.n ℤ_[p]) : Prop := ∃ w, C.w180751 σ y y' w ∧
  ∀ j i i', (p : ℤ_[p]) ^ j ∣ a i i' - (w (p ^ j) i i' : ℤ_[p])
def w851953 (S : w911996) : Prop := ∀ D, Top.w976102 D → ∀ y k, (S.C D).w231743 k y → ∀ r : ℕ, 0 < r → ∃ (p : ℕ) (_ : Fact p.Prime) (j : ℚ_[p] →+* ℂ)
  (θ : w295602 D.n ℂ) (ε : ℤˣ), ¬ p ∣ r ∧ (∀ Q, v601406 D Q → MvPolynomial.aeval θ Q = MvPolynomial.aeval (ε • Complex.I • v337716 D.y₀) Q) ∧
    ∀ (k' : Top.w559729) (Q : w704041 D.n ℚ_[p]), FiniteDimensional ℚ k' →
      (∀ σ a, (∀ z ∈ k', σ z = z) → w704268 (S.C D) σ y y a → ev (RingHom.id _) Q (v729306 a) = 0) → w477691 j Q (ad D.L ℂ θ)

end w581521.w245920
