import P.M82902

set_option autoImplicit false
noncomputable section
namespace w581521.w243304
open Matrix MvPowerSeries w581521.w397618 w581521.w397618.w534253 w581521.v169275
open scoped Classical

variable {T : w534253} (m : T.w558391) (V : ValuationSubring ℂ)
abbrev w509195 (T : w534253) := T.R ≃ₐ[w340002] T.R
abbrev w213904 (T : w534253) := T.R →ₐ[w340002] v071449 T ℂ
def v080436 (A : Subgroup T.G) : Prop := A ∈ T.Op ∧ A ≤ m.Γ ∧ (A.subgroupOf m.Γ).Normal
abbrev w391106 (g : T.G) (A : Subgroup T.G) : Subgroup T.G := A.comap (MulAut.conj g).toMonoidHom
structure w931005 (q : ℕ) (s : ℂˣ) (g : T.G) (Φ : w509195 T) (x : T.X) (I : w529675 m) (τ : w213904 T) : Prop where
  w219048 : w082618 m V x I τ ∧ m.v542217 w340002 x
  pb : w497977 s g Φ ∧ s • g • x = x
  fr : ∀ i, w387077 V (τ (Φ (m.z i))) ∧ ∀ j, w943200 V (τ (Φ (m.z i) * m.z j ^ q - Φ (m.z j) * m.z i ^ q))
def w335949 (q : ℕ) (σ : ℂ ≃+* ℂ) : Prop := ∀ a ∈ V, IsAlgebraic ℚ a → V.valuation (σ a - a ^ q) < 1
def w715144 (σ : ℂ ≃+* ℂ) (Ψ : T.R ≃+* T.R) (A : Subgroup T.G) (x : T.X) : Prop :=
  T.w926396 σ Ψ ∧ (∀ i, Ψ (m.z i) = m.z i) ∧ (∀ f, Ψ f ∈ T.v062926 A ↔ f ∈ T.v062926 A) ∧ T.w737117 σ Ψ A x x
def w654877 (τ : w213904 T) (w : ValuationSubring T.Ω) : Prop :=
  m.v878938 V w ∧ ∀ f, w387077 V (τ f) → T.ι f ∈ w ∧ (w.valuation (T.ι f) < 1 ↔ w943200 V (τ f))
def w662836 (w : ValuationSubring T.Ω) (A : Subgroup T.G) (y : T.X) : Prop :=
  m.w300491 V y ∧ ∀ f ∈ m.B V A, w.valuation (T.ι f) < 1 → V.valuation (T.ev y f) < 1
def w682062 (Φ : w509195 T) (A : Subgroup T.G) (y : T.X) : Prop := ∃ e ∈ m.B V A, V.valuation (T.ev y e) = 1 ∧ ∀ i, e * Φ (m.z i) ∈ m.B V A

namespace w701186
def w193571 : Prop := w714109 fun _ m V p => ∀ A, v080436 m A → ¬ p ∣ A.relIndex m.Γ → m.w862183 V A
def w785010 : Prop := ∀ (T : w534253) (m m' : T.w558391) V p (g : T.G) A A', T.w878729 → w161820 m V p → w161820 m' V p → A ≤ m.Γ → A' ≤ m'.Γ → m.w862183 V A →
  m'.w862183 V A' → (∀ a ∈ A, g * a * g⁻¹ ∈ m'.Γ) → (∀ a ∈ A', g⁻¹ * a * g ∈ m.Γ) →
  (∀ x, (∃ s : ℂˣ, m.w300491 V (s • x)) ↔ ∃ s : ℂˣ, m'.w300491 V (s • g • x)) → m.v463352 V m' g
def w830746 : Prop := ∀ (T : w534253) (m m' : T.w558391), (∀ g, w274932 fun _ V => m.v463352 V m' g) ∧ ∀ x, m.v542217 w340002 x → w274932 fun _ V => m.w300491 V x
def w337583 : Prop := ∀ (T : w534253) (m : T.w558391), T.w878729 → w274932 fun p V => w161820 m V p
end w701186

def w244553 : Prop := ∀ (T : w534253) (m : T.w558391) A, A ∈ T.Op → (∀ (L : Type) [CommRing L] [IsDomain L] (a b : T.R →+* L) B, B ≤ m.Γ →
    (∀ f ∈ T.v062926 B, a f = b f) → ∃ γ ∈ B, ∀ f ∈ T.v062926 A, a f = b (T.ρ γ f)) ∧
  ∀ a : T.R →ₐ[w340002] ℂ, (∃ c ∈ m.χ, a (m.v454453 c) ≠ 0) → ∃ y, ∀ f ∈ T.v062926 A, a f = T.ev y f
def w796849 : Prop := ∀ (T : w534253) (m : T.w558391) A, v080436 m A → ∀ c ∈ m.χ, ∃ (N l : ℕ) (d : Fin l → ℕ) (a b : Fin l → T.R),
  (∀ i, a i ∈ T.v062926 A ∧ b i ∈ T.v062926 A ∧ T.v593690 (d i) (a i)) ∧ ∀ γ ∈ m.Γ, ∑ i, a i * T.ρ γ (b i) = if γ ∈ A then m.v454453 c ^ N else 0
def w551677 : Prop := ∀ (T : w534253) (m : T.w558391) (E : Set T.R) f, E.Finite → (∀ γ ∈ m.Γ, (∀ e ∈ E, T.ρ γ e = e) → T.ρ γ f = f) →
  T.ι f ∈ w925012 T ⊤ (.range m.z ∪ E)
def w121271 : Prop := w714109 fun T m V _ => ∀ A x I τ, A ∈ T.Op → A ≤ m.Γ → w082618 m V x I τ → ∀ τ' : w213904 T,
  (∀ f ∈ T.v062926 A, constantCoeff (τ' f) = T.ev x f) → (∀ b, τ' (m.z (I b)) = τ (m.z (I b))) → ∀ f ∈ T.v062926 A, τ' f = τ f
def w885918 : Prop := w714109 fun T m V _ => ∀ x I τ, w082618 m V x I τ → (m.v542217 w340002 x → ∀ f a, coeff a (τ f) ∈ w340002) ∧
  ∀ σ Ψ, ∀ A ∈ T.Op, A ≤ m.Γ → T.w926396 σ Ψ → (∀ i, Ψ (m.z i) = m.z i) → T.w737117 σ Ψ A x x → ∀ f ∈ T.v062926 A,
    τ (Ψ f) = map (σ : ℂ →+* ℂ) (τ f)
def w526132 : Prop := ∀ (V : ValuationSubring ℂ) (r : ℕ) (F d : MvPowerSeries (Fin r) ℂ), d ≠ 0 → (∀ a, coeff a F ∈ w340002 ∧ coeff a d ∈ w340002) →
  (∀ n, w387077 V (d * F ^ n)) → w387077 V F
def w158891 : Prop := w714109 fun T m V _ => ∀ A ∈ T.Op, A ≤ m.Γ → m.w862183 V A → (∀ x I τ, w082618 m V x I τ → ∀ f ∈ m.B V A, w387077 V (τ f)) ∧
  ∀ (L : Type) [CommRing L] [IsDomain L] (𝔪 : Ideal L) (a b : m.B V A →+* L), 𝔪 ≠ ⊤ → (∀ f, f.1 ∈ m.A V ⊤ → a f = b f) →
    (∃ c ∈ m.χ, ∀ f, f.1 = m.v454453 c → IsUnit (a f)) → (∀ f, a f - b f ∈ 𝔪) → a = b
def w147521 : Prop := w714109 fun T m V _ => m.B V m.Γ = m.A V ⊤ ∧ ∀ A f, (f ∈ m.B V A ↔ f ∈ T.v062926 A ∧ IsIntegral (m.A V ⊤) f) ∧
  (f ∈ m.B V A → ∃ (N : ℕ) (u : ℕ → T.R), (∀ j, T.v593690 j (u j) ∧ u j ∈ m.B V A) ∧ f = ∑ j ∈ Finset.range N, u j)
def w348657 : Prop := w714109 fun _ m V _ => ∀ x I τ, w082618 m V x I τ → ∃ w, w654877 m V τ w
def w051211 : Prop := w714109 fun T m V _ => ∀ w, m.v878938 V w → ∀ A ∈ T.Op, ∀ y, m.w300491 V y → ∃ γ ∈ m.Γ, w662836 m V w A (γ • y)

def w251610 : Prop := w714109 fun T m V _ => ∀ x I τ, w082618 m V x I τ → m.v542217 w340002 x → ∀ E : Finset T.R,
  (∀ f ∈ E, ∀ γ ∈ m.Γ, w387077 V (τ (T.ρ γ f))) → ∃ A, v080436 m A ∧ m.w862183 V A ∧ ∀ f ∈ E, f ∈ T.v062926 A
def w517581 : Prop := w914087 fun T m _ V p _ _ _ _ r _ => ∀ x s δ Φ φ, w889322 p r x s δ Φ φ →
  (∀ j l, (List.ofFn φ).prod (r (w470140 m V j) / r (w470140 m V l)) = (r (w470140 m V j) / r (w470140 m V l)) ^ p) → ∀ (t : ℂˣ) I τ,
    w082618 m V (t • x) I τ → m.v542217 w340002 (t • x) → ∃ s' Φ', w931005 m V p s' (List.ofFn δ).prod Φ' (t • x) I τ

def w379299 : Prop := w714109 fun T m V p => ∀ s g Φ x I τ A, w931005 m V p s g Φ x I τ → v080436 m A →
  (∀ γ ∈ m.Γ, (∀ f ∈ T.v062926 A, T.ρ (g * γ * g⁻¹) f = f) → γ ∈ A) → m.w862183 V A
def w671555 (P : ∀ (T : w534253) (m : T.w558391) (_ : ValuationSubring ℂ) (_ : ℕ) (_ : ℂˣ) (_ : T.G) (_ : w509195 T) (_ : w213904 T)
    (_ : ℂ ≃+* ℂ) (_ : T.R ≃+* T.R), Subgroup T.G → Prop) : Prop := w714109 fun T m V p => ∀ (e : ℕ) s g Φ x I τ σ Ψ A,
  w931005 m V (p ^ e) s g Φ x I τ → w335949 V (p ^ e) σ → w715144 m σ Ψ A x → v080436 m A → m.w862183 V A → P T m V (p ^ e) s g Φ τ σ Ψ A
def w556136 : Prop := w671555 fun T m V q _ _ Φ τ _ Ψ A => (∀ f, Ψ f ∈ m.B V A ↔ f ∈ m.B V A) ∧ ∀ j, ∀ f ∈ m.B V A, T.v593690 j f →
  w387077 V (τ (Φ (Ψ f))) ∧ ∀ i, w943200 V (τ (m.z i ^ (q * j) * Φ (Ψ f) - Φ (m.z i) ^ j * f ^ q))
def w065527 : Prop := w671555 fun T m V _ _ g _ _ _ Ψ A => m.w388782 V → ∀ γ ∈ m.Γ, ∃ d ∈ m.Γ ⊓ w391106 g m.Γ,
  d⁻¹ * γ ^ (w899098 m m g).factorial ∈ A ∧ ∀ f ∈ T.v062926 A, Ψ (T.ρ d f) = T.ρ (g * d * g⁻¹) (Ψ f)
def w778952 : Prop := w671555 fun T m V q s g Φ τ σ Ψ A => ∀ w A' y y', w654877 m V τ w → A' ≤ A ⊓ w391106 g A → w662836 m V w A' y → m.w300491 V (s • g • y) →
  w682062 m V Φ A' y → T.w737117 σ Ψ A y y' → (∀ f ∈ m.B V A, V.valuation (σ (T.ev y f) - T.ev y f ^ q) < 1) →
    ∃ t : ℂˣ, m.w217210 V A (t • g • y) y'

variable {m} in
def w293545 (x : T.X) (I : w529675 m) (τ : w213904 T) (F : w509195 T) : Matrix (Fin T.n) (Fin T.n) ℂ := of fun b c =>
  coeff (.single c.succ 1) (τ (F (m.z (I b.succ)))) - T.ev x (m.z (I b.succ)) * coeff (.single c.succ 1) (τ (F (m.z (I 0))))
def w271790 (p : ℕ) (Φ : w509195 T) (τ : w213904 T) : Prop := ∀ i j a, coeff a (τ (Φ (m.z i) * m.z j ^ p - Φ (m.z j) * m.z i ^ p)) / p ∈ V
def w878822 : Prop := w714109 fun T m V _ => ∀ x I τ v, w082618 m V x I τ → T.ev x (m.z (I 0)) = 1 → w253276 m x v → ∃ P : Matrix _ _ ℂ, P.det ≠ 0 ∧
  ∀ s g F (l : Fin T.n → ℂ), w497977 s g F → s • g • x = x → (∀ i f, v i (F f) = l i * v i f) → w293545 x I τ F * P = P * diagonal l
def w566216 : Prop := ∀ (V : ValuationSubring ℂ) (p : ℕ) (a : ℂ), p.Prime → V.valuation p < 1 → a ∈ w340002 → V.valuation a < 1 →
  (∀ σ, w335949 V 1 σ → σ a = a) → a / p ∈ V
def w146940 : Prop := ∀ (V : ValuationSubring ℂ) (p r : ℕ) (π : ℂ) (ψ : Fin r → MvPowerSeries (Fin r) ℂ) (S₀ : Fin r → ℂ)
  (𝒪 : Subring (MvPowerSeries (Fin r) ℂ)), p.Prime → V.valuation p < 1 → π ^ (p - 1) = -p →
  (∀ F, F ∈ 𝒪 ↔ w387077 V F ∧ ∀ a, coeff a F ∈ w340002) → (∀ b, ψ b ∈ 𝒪 ∧ constantCoeff (ψ b) = 0 ∧ S₀ b ∈ V ∧ S₀ b ∈ w340002 ∧
    V.valuation (S₀ b ^ p - ∑ c, coeff (.single c 1) (ψ b) * S₀ c) < 1) →
  V.valuation (of fun b c => coeff (.single c 1) (ψ b)).det = 1 → ∃ ε : 𝒪 →+* ℂ, (∀ F a, F.1 = C a → ε F = a) ∧
    (∀ F G : 𝒪, F.1 = subst (fun b => MvPowerSeries.X b ^ p + p • ψ b) G.1 → ε F = constantCoeff G.1) ∧ ∀ F, ε F ∈ w340002 →
      V.valuation ((ε F - constantCoeff F.1) / π - ∑ c, coeff (.single c 1) F.1 * S₀ c) < 1
def w644194 : Prop := w714109 fun T m V p => ∀ s g Φ x I τ A (π : ℂ) (S₀ : Fin T.n → ℂ), w931005 m V p s g Φ x I τ → w271790 m V p Φ τ →
  T.ev x (m.z (I 0)) = 1 → V.valuation ((p : ℂ)⁻¹ • w293545 x I τ Φ).det = 1 → A ∈ T.Op → A ≤ m.Γ → (∀ f ∈ m.B V A, w387077 V (τ f)) →
  π ^ (p - 1) = -p → (∀ b, S₀ b ∈ V ∧ S₀ b ∈ w340002 ∧ V.valuation (S₀ b ^ p - (((p : ℂ)⁻¹ • w293545 x I τ Φ) *ᵥ S₀) b) < 1) →
  ∃ y, (∃ a ∈ A, ∃ t : ℂˣ, t • g • y = a • x) ∧ m.v542217 w340002 y ∧ ∀ f ∈ T.v062926 A, w387077 V (τ f) →
    V.valuation ((T.ev y f - T.ev x f) / π - ∑ c : Fin T.n, coeff (.single c.succ 1) (τ f) * S₀ c) < 1
def w513514 : Prop := w714109 fun T m V p => ∀ s g Φ x I τ A (π : ℂ) s' θ Θ σ, w931005 m V p s g Φ x I τ → w271790 m V p Φ τ → T.ev x (m.z (I 0)) = 1 →
  V.valuation ((p : ℂ)⁻¹ • w293545 x I τ Φ).det = 1 → A ∈ T.Op → A ≤ m.Γ ⊓ w391106 θ m.Γ → (∀ f ∈ m.B V A, w387077 V (τ f)) → π ^ (p - 1) = -p →
  w497977 s' θ Θ → s' • θ • x = x → (∀ i, w387077 V (τ (Θ (m.z i)))) → w335949 V 1 σ → (∀ i, σ (T.ev x (m.z i)) = T.ev x (m.z i)) →
  (∀ a ∈ A, ∃ t : ℂ, ∀ i, σ (T.ev (g⁻¹ • a • x) (m.z i)) = t * T.ev (θ • g⁻¹ • a • x) (m.z i)) →
    ∀ b c, V.valuation (w293545 x I τ Θ b c - if b = c then σ π / π else 0) < 1

def w929671 (Δ : Subgroup T.G) (x : T.X) (f : T.R) : Prop := ∀ η ∈ Δ, ∀ t : ℂˣ, V.valuation t.1 = 1 → V.valuation (T.ev (t • η • x) f) < 1
def w962158 (Δ : Subgroup T.G) (x : T.X) : Prop := ∀ a : m.A V ⊤, w929671 V Δ x a.1 → a ∈ m.v657442 V ⊤
def w146726 (f : T.R) : Prop := ∀ w, m.v878938 V w → w.valuation (T.ι f) < 1
def w646443 (Δ : Subgroup T.G) : Prop := ∀ η ∈ Δ, m.v463352 V m η ∧ ∀ y I τ, w082618 m V y I τ → ∀ i, w387077 V (τ (T.ρ η (m.z i)))
def w303082 : Prop := w714109 fun T m V _ => ∀ Δ x I τ, w646443 m V Δ → w082618 m V x I τ → (∀ j, ∀ f ∈ m.B V ⊥, T.v593690 j f →
  (∀ y I τ, w082618 m V y I τ → w387077 V (τ f)) → w929671 V Δ x f → ∀ b, V.valuation (coeff (.single b 1) (τ f)) < 1) → w962158 m V Δ x
def w252635 : Prop := w714109 fun T m V _ => (∀ f ∈ m.B V ⊥, w146726 m V f → ∀ y, m.w300491 V y → V.valuation (T.ev y f) < 1) ∧
  ∀ Δ x, w646443 m V Δ → m.Γ ≤ Δ → m.w300491 V x → w962158 m V Δ x → (∀ f ∈ m.B V ⊥, w929671 V Δ x f → w146726 m V f) ∧
    (m.w388782 V → m.v542217 w340002 x → ∀ Δ' : Subgroup T.G, Δ'.relIndex Δ ≠ 0 → ∀ f ∈ m.B V ⊥, ∀ f' ∈ m.B V ⊥,
      (∀ y I τ, w082618 m V y I τ → m.v542217 w340002 y → w387077 V (τ f) ∧ w387077 V (τ f')) → w929671 V Δ' x (f * f') → w146726 m V f ∨ w146726 m V f')
structure w779333 (T T₁ : w534253) where
  l : T₁.X → T.X
  N : ℕ
  lam : Fin N → T.R →ₐ[w340002] T₁.R
  s : Fin N → T₁.X → ℂ
  b : ℕ
  ev : 0 < b ∧ ∀ a j f, T.v593690 j f → T₁.v593690 (b * j) (lam a f) ∧ ∀ y, T₁.ev y (lam a f) = s a y ^ j * T.ev (l y) f
  w511153 : ∀ y, ∃ a, s a y ≠ 0
def w792789 : Prop := ∀ (T T₁ : w534253) (m : T.w558391) (m₁ : T₁.w558391) (L : w779333 T T₁), (w274932 fun _ V => (∀ a, ∀ f ∈ m.B V ⊥, L.lam a f ∈ m₁.B V ⊥) ∧
    ∀ y, m₁.w300491 V y → ∃ a, ∃ t : ℂˣ, t.1 = L.s a y ∧ m.w300491 V (t • L.l y)) ∧
  ∀ V p x I τ a y (t : ℂˣ) (τ₁ : w213904 T₁), w161820 m V p → w082618 m V x I τ → t.1 = L.s a y → x = t • L.l y →
    (∀ f, constantCoeff (τ₁ f) = T₁.ev y f) → ∀ f c, coeff (.single c 1) (τ₁ (L.lam a f)) =
      ∑ b, coeff (.single b 1) (τ f) * coeff (.single c 1) (τ₁ (L.lam a (m.z (I b))))

def w868536 : Prop := ∀ (T : w534253) (m : T.w558391) (E : Finset T.R), w274932 fun _ V => ∀ x (k : IntermediateField ℚ ℂ) (σ : ℂ ≃+* ℂ), m.w300491 V x →
  m.v542217 k x → (∀ a ∈ V, IsAlgebraic k a → V.valuation (σ a - a) < 1) → (∀ i, σ (T.ev x (m.z i)) = T.ev x (m.z i)) →
    ∀ f ∈ E, σ (T.ev x f) = T.ev x f
structure Ext {T' : w534253} (m' : T'.w558391) where
  x : T'.X ≃ T.X
  g : T'.G ≃* T.G
  r : T.R →ₐ[w340002] T'.R
  κ : m'.κ ≃ m.κ
  n : T'.n = T.n
  act : ∀ y, (∀ t : ℂˣ, x (t • y) = t • x y) ∧ (∀ a, x (a • y) = g a • x y) ∧ ∀ f, T'.ev y (r f) = T.ev (x y) f
  w457948 : (∀ i, m'.z i = r (m.z (κ i))) ∧ (∀ a, a ∈ m'.Γ ↔ g a ∈ m.Γ) ∧ (∀ c, c ∈ m'.χ ↔ c.mapDomain κ ∈ m.χ) ∧
    ∀ I, m'.J I = r (m.J fun b => κ (I (b.cast (congrArg (· + 1) n.symm))))
def w987805 : Prop := ∀ (T T' : w534253) (m : T.w558391) (m' : T'.w558391) (e : Ext m m') V p, w161820 m V p → w161820 m' V p →
  (∀ y, m'.w300491 V y ↔ m.w300491 V (e.x y)) ∧ (m.w388782 V → m'.w388782 V) ∧ ∀ Δ, (w646443 m V Δ → w646443 m' V (Δ.comap e.g.toMonoidHom)) ∧
    ∀ y, w962158 m V Δ (e.x y) → w962158 m' V (Δ.comap e.g.toMonoidHom) y

end w581521.w243304
