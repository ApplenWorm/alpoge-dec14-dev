import P.M99124

set_option autoImplicit false
noncomputable section
namespace w581521.w933418
open Matrix MvPolynomial NumberField

variable {D : w063846} (C : D.v410370) (s : v088177) (K : IntermediateField ℚ ℂ) (N : ℕ)
structure w132440 where
  R : Type
  [ring : CommRing R]
  dom : IsDomain R
  o : 𝓞 K →+* R
  un : IsUnit (N : R)
  t : Fin s.m → R
  w368920 : (eval₂Hom o t).Etale
  d : Fin s.m → Derivation ℤ R R
  dt : ∀ i j, d i (t j) = if i = j then 1 else 0
  A : Fin s.m → w295602 s.N R
  w642268 : ∀ i j a, d i (A j a) - d j (A i a) = (ad s.L R (A i) *ᵥ A j) a
  w076561 : IsUnit (Matrix.of fun i j => A i (s.low j).1).det
  i : Fin (C.r 3)
  f : Fin (C.r 3) → R
  w344779 : ∃ T ∈ C.𝒯 3, ∀ j ∈ T, IsUnit (f j)
  eta : ∃ h : Rˣ, h.1 ∈ Subring.closure (Set.range o ∪ Set.range f) ∧
    (Subring.closure (insert h⁻¹.1 (Set.range o ∪ Set.range f))).subtype.Etale
  w662836 : (R →+* ℂ) → w295602 D.n ℝ → Matrix (Fin s.N) (Fin D.n) ℂ → Prop
  all : ∀ x, (∃ y E, w662836 x y E) ↔ ∀ a, x (o a) = (a : K)
  fr : ∀ x y E, w662836 x y E → y ∈ D.X ∧ Frame s y E ∧ (∀ j, x (f j) * C.θ 3 y i = C.θ 3 y j) ∧ ∀ y' E', w662836 x y' E' ↔
    ∃ γ ∈ D.w499190 3, y' = v089970 γ y ∧ E' * γ.1.map (Int.cast : ℤ → ℂ) = E
  w513605 : ∀ x y E w, w662836 x y E → D.w676963 w → w 0 = y → ∃ (ξ : ℂ → R →+* ℂ) (F : ℂ → Matrix (Fin s.N) (Fin D.n) ℂ), ξ 0 = x ∧ F 0 = E ∧
    ∀ᶠ z in nhds (0 : ℂ), w662836 (ξ z) (w z) (F z) ∧ (∀ h, DifferentiableAt ℂ (ξ · h) z) ∧ ∀ c k, HasDerivAt (F · c k)
      ((ad s.L ℂ (∑ j, deriv (ξ · (t j)) z • fun c' => ξ z (A j c')) * F z) c k) z
attribute [instance] w132440.ring
variable {K N}
structure w176095 (𝒢 : Set (w132440 C s K N)) : Prop where
  fin : 𝒢.Finite ∧ FiniteDimensional ℚ K ∧ C.ζ 3 ∈ K
  gen : ∀ y ∈ D.X, ∃ g ∈ 𝒢, ∃ x E, g.w662836 x y E
  w511153 : ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ (v : v921748 p) y, w605271 v C y → ∃ g ∈ 𝒢, ∃ x E, g.w662836 x y E ∧ ∀ r, x r ∈ v.V
  w670872 : ∀ g ∈ 𝒢, ∀ g' ∈ 𝒢, ∀ (σ : ℂ ≃+* ℂ) d α β x x' y y' E E' F F' u u' (c : w427199 s.N ℂ), (∀ a ∈ K, σ a = a) → w940399 D D d α →
    C.w180751 σ y y' u → C.w180751 σ (v159054 α y) (v159054 β y') u' → w502244 u u' α β → g.w662836 x y E → g'.w662836 x' (v159054 α y) E' →
    g.w662836 (σ.toRingHom.comp x) y' F → g'.w662836 (σ.toRingHom.comp x') (v159054 β y') F' → E' * v083616 α = c * E → F' * v083616 β = c.map σ * F
  int : ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ (v : v921748 p), ∀ d ∈ w015331 D.n p, ∀ g ∈ 𝒢, ∀ g' ∈ 𝒢, ∀ α x x' y E E' (c : w427199 s.N ℂ),
    w940399 D D d α → g.w662836 x y E → g'.w662836 x' (v159054 α y) E' → (∀ r, x r ∈ v.V) → (∀ r, x' r ∈ v.V) → E' * v083616 α = c * E → ∀ i j, c i j ∈ v.V
variable {p : ℕ} [Fact p.Prime] (v : v921748 p) {l : ℕ} (H : w692049.w555103 s.N l)
structure w842727 (𝒢 : Set (w132440 C s K N)) (δ : w427199 D.n ℚ) (𝒜 : ∀ M, Set (w289150 v C s M))
    (Φ : ∀ {M} (a : w289150 v C s M), (a.R →+* a.R) → w427199 s.N a.R) : Prop extends w768955 v C s H δ 𝒜 Φ where
  w700060 : ∀ g ∈ 𝒢, ∀ (x : g.R →+* v.V) y E, g.w662836 (v.V.subtype.comp x) y E → ∃ a ∈ 𝒜 3, ∃ (j : g.R →+* a.R) (x' : a.R →+* v.V),
    x'.comp j = x ∧ (∀ i, j (g.t i) = a.t i ∧ ∀ c, j (g.A i c) = a.A i c) ∧ (∀ r, ∃ r₀, (p : a.R) ∣ r - j r₀) ∧
      ∀ ξ y' E', a.w662836 ξ y' E' ↔ g.w662836 (v.V.subtype.comp (ξ.comp j)) y' E'
  w955998 : ∀ a ∈ 𝒜 3, ∀ b ∈ 𝒜 3, ∀ i f f', v209447 a i f → v209447 b i f' → ∀ (A : Type) [CommRing A] (ξ : a.R →+* A) (w005195 : b.R →+* A),
    IsAdicComplete (Ideal.span {(p : A)}) A → IsDomain (A ⧸ Ideal.span {(p : A)}) → (∀ j, ξ (f j) = w005195 (f' j)) →
    ∃ c ∈ 𝒜 3, ∃ η η' g g' ζ, Over c a η g 1 ∧ Over c b η' g' 1 ∧ RingHom.comp ζ η = ξ ∧ RingHom.comp ζ η' = w005195
def w769818 (S : w911996) : Prop := ∀ D c 𝔱, w524132 D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : v088177) (l : ℕ) (H : w692049.w555103 s.N l) (μ : Fin l → ℤ)
  (r N₀ : ℕ) (K : IntermediateField ℚ ℂ) (𝒢 : Set (w132440 (S.C D) s K N₀)), s.L = H.L ∧ w476069.Std H ∧
  (∀ i, H.wt i ⬝ᵥ μ + 1 = (s.w i : ℕ)) ∧ r.Prime ∧ ¬ r ∣ 3 * m ∧ 0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ w176095 (S.C D) s 𝒢 ∧
  ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : v921748 p, (∀ M ∈ w015331 D.n p, w581013 v (S.C D) M 0) ∧
    ((∀ a ∈ K, a ∈ v.V → v.V.valuation (a ^ p - a) < 1) → ∃ δ, w396890 v (S.C D) r (3 * m) c 𝔱 δ ∧
      (IsAdicComplete (Ideal.span {(p : v.V)}) v.V → ∃ 𝒜 Φ, w842727 (S.C D) s v H 𝒢 δ 𝒜 Φ))
def w744272 : Prop := w476069.v783589 fun H c Λ => ∀ (p : ℕ) [Fact p.Prime] (ϖ : ℚ_[p]ˣ) ν (s : Finset _), c < p → ϖ.1 = p →
  (∀ i, |H.wt i ⬝ᵥ ν| ≤ 1) → (∀ i, i ∈ s ↔ H.wt i ∈ Λ ∧ H.wt i ⬝ᵥ ν = 1) → Set.encard {S : Set (w427199 _ ℚ_[p]) |
    ∃ k ∈ w476069.G H Λ (PadicInt.subring p), S = (k * H.w857491 ν ϖ * ·) '' w476069.G H Λ (PadicInt.subring p)} < (2 * p ^ s.card : ℕ)

end w581521.w933418
