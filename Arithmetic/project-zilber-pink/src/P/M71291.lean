import P.M30652

set_option autoImplicit false
noncomputable section
namespace w581521.v169275
open Matrix MvPowerSeries w581521.w397618 w581521.w397618.w534253

section
variable {Ω : Type} [Field Ω] (K L : Subfield Ω) (w : ValuationSubring Ω)
def w943908 (N : ℕ) : Prop := K ≤ L ∧ ∃ b : Fin N → Ω, ∀ y ∈ L, y ∈ Submodule.span K (Set.range b)
def w322545 (π : Ω) : Prop := π ∈ K ∧ π ≠ 0 ∧ w.valuation π < 1 ∧ (∀ a ∈ K, w.valuation a < 1 → w.valuation a ≤ w.valuation π) ∧
  ∀ y, ∃ j : ℕ, π ^ j * y ∈ w
def v658437 {f : ℕ} (x : Fin f → Ω) : Prop := (∀ i, x i ∈ L ∧ x i ∈ w) ∧ ∀ c : Fin f → Ω, (∀ i, c i ∈ K ∧ c i ∈ w) →
  w.valuation (∑ i, c i * x i) < 1 → ∀ i, w.valuation (c i) < 1
def w022940 (p : ℕ) (π : Ω) {ι : Type} (t : ι → Ω) : Prop := (∀ y ∈ L, w.valuation y < 1 → w.valuation y ≤ w.valuation π) ∧
  (∀ y ∈ L, y ∈ w → ∃ a ∈ K, w.valuation (y ^ p - a) < 1) ∧ ∃ b, ∀ a ∈ K, 1 ≤ w.valuation (t b - a)
end
def w025473 : Prop := ∀ (Ω : Type) [Field Ω] (S : Subring Ω) (w : ValuationSubring Ω) (P : Polynomial Ω) y, (∀ i, P.coeff i ∈ S ∧
  P.coeff i ∈ w) → (∃ i, w.valuation (P.coeff i) = 1) → P.eval y = 0 → y ∈ w → ∃ s ∈ Subring.closure (insert y (S : Set Ω)),
    w.valuation s = 1 ∧ ∀ O : ValuationSubring Ω, (∀ i, P.coeff i ∈ O) → s ∈ O ∧ s * y ∈ O
def w446365 : Prop := ∀ (Ω : Type) [Field Ω] (K L : Subfield Ω) N, w943908 K L N → ∀ (r : ℕ) (w : Fin r → ValuationSubring Ω)
  (f : Fin r → ℕ) (x : ∀ i, Fin (f i) → Ω), (∀ i j, ∀ a ∈ K, a ∈ w i → a ∈ w j) →
  (∀ i j, (∀ y ∈ L, y ∈ w i ↔ y ∈ w j) → i = j) → (∀ i, v658437 K L (w i) (x i)) → ∑ i, f i ≤ N
def w028297 : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (K L : Subfield Ω) w π N, w943908 K L N → w322545 K w π → ∀ θ : Ω →+ Ω,
  (∀ a ∈ L, ∀ b ∈ L, a ∈ w → b ∈ w → θ (a * b) - a * θ b - b * θ a ∈ w) → (∀ a ∈ K, a ∈ w → θ a ∈ w) →
    ∃ C : ℕ, ∀ y ∈ L, y ∈ w → π ^ C * θ y ∈ w
def w811198 : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (K L : Subfield Ω) w π (p : ℕ), p.Prime → w943908 K L (p + 1) → w322545 K w π →
  w.valuation p < 1 → ∀ (r : ℕ) (D : Fin r → Derivation ℤ Ω Ω) (t : Fin r → Ω), (∀ i, D i π = 0 ∧ t i ∈ L ∧ t i ∈ w ∧
    ∀ a ∈ K, a ∈ w → D i a ∈ w) → w.valuation (p * (of fun i b => D i (t b)).det) ≤ 1 ∧
  (w.valuation (p * (of fun i b => D i (t b)).det) = 1 → w022940 K L w p π t ∧ ∀ P : MvPolynomial (Fin r) ℤ,
    w.valuation (MvPolynomial.aeval t P) < 1 → ∀ μ, (p : ℤ) ∣ P.coeff μ)

variable {T : w534253} (m m' : T.w558391) (V : ValuationSubring ℂ)
abbrev w529675 := Fin (T.n + 1) → m.κ
abbrev v071449 (T : w534253) (R : Type) := MvPowerSeries (Fin (T.n + 1)) R
def w161820 (p : ℕ) : Prop := p.Prime ∧ ∃ K π s, m.v282432 K ∧ m.w767388 V K π s p
def v674267 (c : m.κ →₀ ℕ) (I : w529675 m) : T.R := m.v454453 c * (m.z (I 0) * m.J I)
def w268332 (x : T.X) (I : w529675 m) (τ : T.R →ₐ[w340002] v071449 T ℂ) : Prop :=
  (∀ f, constantCoeff (τ f) = T.ev x f) ∧ ∀ b, τ (m.z (I b)) = C (T.ev x (m.z (I b))) + X b
def w387077 {σ : Type} (F : MvPowerSeries σ ℂ) : Prop := ∀ a, coeff a F ∈ V
def w943200 {σ : Type} (F : MvPowerSeries σ ℂ) : Prop := ∀ a, V.valuation (coeff a F) < 1
def w082618 (x : T.X) (I : w529675 m) (τ : T.R →ₐ[w340002] v071449 T ℂ) : Prop :=
  m.w300491 V x ∧ (∃ c ∈ m.χ, V.valuation (T.ev x (v674267 m c I)) = 1) ∧ w268332 m x I τ
def w497977 (s : ℂˣ) (g : T.G) (Φ : T.R ≃ₐ[w340002] T.R) : Prop := ∀ x f, T.ev x (Φ f) = T.ev (s • g • x) f
def w601501 (Φ : T.R ≃ₐ[w340002] T.R) (w : ValuationSubring T.Ω) : ValuationSubring T.Ω := w.comap (T.ext Φ.toRingEquiv).toRingHom
def w925012 (T : w534253) (K : IntermediateField ℚ ℂ) (u : Set T.R) : Subfield T.Ω := .closure (T.ι '' ((T.w220534 ⊤ K : Set T.R) ∪ u))
abbrev v990159 (T : w534253) (a : w340002) : T.Ω := T.ι (algebraMap w340002 T.R a)
def w435135 (P : IntermediateField ℚ ℂ → w340002 → Prop) : Prop := ∃ K₀ : IntermediateField ℚ ℂ, FiniteDimensional ℚ K₀ ∧ ∀ K, K₀ ≤ K →
  FiniteDimensional ℚ K → ∀ π : w340002, π.1 ∈ K → π ≠ 0 → V.valuation π.1 < 1 → (∀ a ∈ K, V.valuation a < 1 → a / π.1 ∈ V) → P K π
def w714109 (P : ∀ (T : w534253) (_ : T.w558391), ValuationSubring ℂ → ℕ → Prop) : Prop := ∀ T m V p, w161820 m V p → P T m V p

def w681509 : Prop := ∀ T : w534253, (∀ f, (∀ x, T.ev x f = 0) → f = 0) ∧ (∃ γ : T.R →ₐ[w340002] Polynomial T.R,
  ∀ f x (s : ℂˣ), (γ f).eval₂ (T.ev x : T.R →+* ℂ) s.1 = T.ev (s • x) f) ∧ ∀ (s : ℂˣ) (g : T.G), s.1 ∈ w340002 → ∃ Φ, w497977 s g Φ
def w211167 : Prop := w714109 fun T m V p => (∃ w, m.v878938 V w) ∧ (∀ f : T.R, (∃ j : ℕ, IsIntegral (m.A V ⊤) (p ^ j * f)) ∧
    ((∀ w, m.v878938 V w → T.ι f ∈ w) → IsIntegral (m.A V ⊤) f) ∧ (IsIntegral (m.A V ⊤) f → ∃ N : ℕ,
      ∀ w, m.v878938 V w → w.valuation (T.ι f) < 1 → w.valuation (T.ι f) ^ N ≤ w.valuation p)) ∧
  ∀ w, m.v878938 V w → ∀ y, ∃ c : w340002, w.valuation y = w.valuation (v990159 T c)
def w802107 : Prop := w714109 fun _ m V p => ∀ (L : Type) [Field L] (χ : m.A V ⊤ →+* L) (y : Fin (_ + 1) → m.A V ⊤) (I : w529675 m),
  (∀ b, (y b).1 = m.z (I b)) → (∀ a ∈ m.v657442 V ⊤, χ a = 0) → (∀ P : MvPolynomial _ ℤ, χ (MvPolynomial.aeval y P) = 0 →
    ∀ μ, (p : ℤ) ∣ P.coeff μ) → ∀ a, χ a = 0 → a ∈ m.v657442 V ⊤
def w647341 : Prop := w714109 fun T m V _ => ∀ c ∈ m.χ, ∀ I (M : Type) [AddCommGroup M],
  (∀ [Module T.R M] (δ : T.R →+ M), (∀ f g, δ (f * g) = f • δ g + g • δ f) → (∀ a, δ (algebraMap w340002 T.R a) = 0) →
    (∀ b, δ (m.z (I b)) = 0) → ∀ f, ∃ N : ℕ, v674267 m c I ^ N • δ f = 0) ∧
  ∀ [Module (m.A V ⊤) M] (δ : m.A V ⊤ →+ M), (∀ f g, δ (f * g) = f • δ g + g • δ f) →
    (∀ a, a.1 ∈ T.w220534 V ⊤ ∨ a.1 ∈ Set.range (m.z ∘ I) → δ a = 0) → ∀ f h : m.A V ⊤, h.1 = v674267 m c I → ∃ N : ℕ, h ^ N • δ f = 0
structure w385834 (c : m.κ →₀ ℕ) (I : w529675 m) (Θ : T.Ω →+* v071449 T T.Ω) : Prop where
  c0 : ∀ y, constantCoeff (Θ y) = y
  cs : ∀ a, Θ (v990159 T a) = C (v990159 T a)
  co : ∀ b, Θ (T.ι (m.z (I b))) = C (T.ι (m.z (I b))) + X b
  reg : ∀ f a, ∃ (N : ℕ) (g : T.R), T.ι (v674267 m c I ^ N) * coeff a (Θ (T.ι f)) = T.ι g ∧ (f ∈ m.A V ⊤ → g ∈ m.A V ⊤)
  ev : ∀ x, T.ev x (v674267 m c I) ≠ 0 → ∃ τ, w268332 m x I τ ∧ ∀ f a h g, T.ι h * coeff a (Θ (T.ι f)) = T.ι g →
    T.ev x h * coeff a (τ f) = T.ev x g
def w015360 : Prop := w714109 fun _ m V _ => ∀ c ∈ m.χ, ∀ I, v674267 m c I ≠ 0 → ∃ Θ, w385834 m V c I Θ
def w456900 : Prop := w714109 fun T m _ _ => ∀ c ∈ m.χ, ∀ x I τ, T.ev x (v674267 m c I) ≠ 0 → w268332 m x I τ → ∀ (r : ℕ)
  (σ : T.R →ₐ[w340002] MvPowerSeries (Fin r) ℂ), (∀ f, constantCoeff (σ f) = T.ev x f) →
    ∀ f, σ f = subst (fun b => σ (m.z (I b)) - C (T.ev x (m.z (I b)))) (τ f)
def w256031 : Prop := w714109 fun _ m V _ => ∀ x, (m.w300491 V x → ∃ I τ, w082618 m V x I τ) ∧ ∀ I τ, w082618 m V x I τ →
  ∀ a : m.A V ⊤, w387077 V (τ a.1) ∧ (w943200 V (τ a.1) ↔ a ∈ m.v657442 V ⊤)
def w412175 : Prop := ∀ (T : w534253) (m m' : T.w558391) s g Φ s' g' Φ' (a a' : w340002), T.w878729 → w497977 s g Φ → w497977 s' g' Φ' → a.1 = s.1 → a'.1 = s'.1 →
  ∀ (I : w529675 m) (I' : w529675 m') (D : Fin (T.n + 1) → Derivation ℤ T.Ω T.Ω), (of fun i b => D i (T.ι (Φ (m.z (I b))))) = 1 →
    v990159 T a * T.ι (Φ' (m'.J I')) = v990159 T a' * T.ι (Φ (m.J I)) * (of fun i b => D i (T.ι (Φ' (m'.z (I' b))))).det ^ T.k
def w681056 : Prop := (∀ (T : w534253) V (p : ℕ) P, p.Prime → V.valuation p < 1 → w435135 V P → ∀ (r : ℕ) (u : Fin r → Set T.R) (y : Fin r → T.Ω),
    (∀ i, y i ∈ w925012 T ⊤ (u i)) → ∃ K π, P K π ∧ ∀ i, y i ∈ w925012 T K (u i)) ∧
  w714109 fun T m V _ => ∀ A ∈ T.Op, ∀ u ⊆ T.v062926 A, u.Finite → w435135 V fun K π =>
    w943908 (w925012 T K (.range m.z)) (w925012 T K (.range m.z ∪ u)) (A.relIndex m.Γ) ∧
      ∀ w, m.v878938 V w → w322545 (w925012 T K (.range m.z)) w (v990159 T π) ∧ ∀ y ∈ w925012 T K (.range m.z), y ∈ w →
        ∃ a b : m.A V ⊤, b ∉ m.v657442 V ⊤ ∧ y * T.ι b.1 = T.ι a.1

end w581521.v169275
