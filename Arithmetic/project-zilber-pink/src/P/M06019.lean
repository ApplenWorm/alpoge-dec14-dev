import P.M29731
import P.M30939
import P.M46223

set_option autoImplicit false
noncomputable section
namespace w581521.w556393
open Matrix w380013 w063846
open Lie (v298013)
open w933418 (w289150 w940399 v159054 v083616 Over w846758)

variable {D : w063846} {𝒞 : D.v410370} {p : ℕ} [Fact p.Prime] (e : w579524 D 𝒞 p)
abbrev w110935 := w798693 p e.W e.s.m
abbrev w873598 (L : ℕ) := w289150 e.w 𝒞 e.s L
abbrev w397618 := w427199 e.s.N e.W
def v747052 (D : w063846) (p : ℕ) (β : w427199 D.n ℚ) : Prop := ∃ d, Nat.Coprime d p ∧ w940399 D D d β
def w364621 {a b : Type} (g : Matrix a b e.W) : Matrix a b ℂ := g.map fun w => (e.ι w : ℂ)
def w931492 : Set (w427199 e.s.N e.W) := {t | t ∈ w476069.T e.H ⊤ ∧ t.map e.w836620 = t}
def w934137 (N : ℕ) (τ : w427199 D.n ℚ) : Prop := ∃ h, w933418.v261831 e.w e.𝔱 3 h τ ∧ w940399 D D (p ^ N) τ ∧
  h ∈ Submodule.span ℂ (v337716 '' (w398963 e.𝔱 : Set (w295602 D.n ℝ))) ∧ ∀ x, (∀ y ∈ D.X, D.w046811 y *ᵥ x = 0) → ad D.L ℂ h *ᵥ x = 0
structure w862183 (F : Matrix (Fin e.s.N) (Fin D.n) e.W) : Prop where
  fr : w933418.Frame e.s D.y₀ (w364621 e F) ∧ F.map e.w836620 = F ∧ ∀ a ∈ e.𝔱, w476069.w111766 e.H (w364621 e F *ᵥ v337716 (w729349 a))
  sec : ∃ S : Matrix (Fin D.n) (Fin e.s.N) e.W, F * S = 1 ∧ ∀ d α, w940399 D D d α → Commute (v083616 α) (w364621 e (S * F))
  w857745 : ∀ L, ∀ a ∈ e.𝒜 L, ∀ x y E, a.w662836 x y E → ∃ g ∈ w476069.G e.H ⊤ (⊤ : Subring ℂ), E = g * w364621 e F
  del : w940399 D D p e.δ ∧ w846758 e.w D e.δ
  ty1 : ∀ N τ, w934137 e N τ → w846758 e.w D τ ∧ ∃ ν, ∃ t ∈ w931492 e, (∀ i, |e.H.wt i ⬝ᵥ ν| ≤ N) ∧
    (p : ℂ) ^ (2 * N) • (w364621 e F * v083616 (τ * e.δ ^ N)) = w364621 e (t * w225860 p e.H e.μ N ν e.W * F)
  ty2 : ∀ (N : ℕ) ν, (∀ i, |e.H.wt i ⬝ᵥ ν| ≤ N) → ∃ τ, ∃ t ∈ w931492 e, w934137 e N τ ∧
    (p : ℂ) ^ (2 * N) • (w364621 e F * v083616 (τ * e.δ ^ N)) = w364621 e (t * w225860 p e.H e.μ N ν e.W * F)
def w816339 (E₀ : w387038 e) : Prop := (∃ F, ∃ t ∈ w476069.T e.H (⊤ : Subring ℂ), w862183 e F ∧ E₀ = t * w364621 e F) ∧ ∀ M, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M),
  ∀ β ξ E, v747052 D p β → a.w662836 ξ (v159054 β D.y₀) E → ∃ x, ∃ ε : w397618 e, ξ = e.ι.comp x ∧ v298013 e.H.L ε ∧ w925180 e.H e.μ ε ∧ w364621 e ε * E * v083616 β = E₀ ∧
    ∀ G, w394300 e a e.w836620 x G → w697109 e.w836620 G (w237790 p e.H e.μ e.W) ε
def w413510 (θ : w427199 D.n ℚ) (y : w295602 D.n ℝ) (E : w387038 e) (l : Fin e.s.N → e.W) : Prop := v747052 D p θ ∧ v159054 θ y = y ∧ w933418.Frame e.s y E ∧
  E * v083616 θ = w364621 e (diagonal l) * E ∧ (∀ i j, e.H.wt i ≠ e.H.wt j → IsUnit (l i - l j)) ∧ (∀ i, e.H.wt i = 0 → l i = 1) ∧
  ∀ i, ∃ j, e.w836620 (l i) = l j ∧ e.s.w i = e.s.w j
variable {e} {L L' : ℕ} (a : w873598 e L) (N : ℕ) (a' : w873598 e L) (κ : w427199 D.n (w119390 p)) (U : w110935 e)
def w219439 (x : a.R →+* U.S) : Prop := (∀ i, x (a.t i) = U.t i) ∧ ∀ z : U.S →+* e.w.V, z.comp U.j = e.ι → ∃ y E, a.w662836 (z.comp x) y E
def w559729 {A : Type} [CommRing A] (b : w873598 e L') (x : a.R →+* A) (x' : b.R →+* A) (Γ : w427199 e.s.N A) : Prop :=
  ∀ φ φ' d, w373940 e.H (e.v157470 a φ) (e.v157470 b φ') d x x' Γ
def w145145 {A : Type} [CommRing A] (b : w873598 e L') (x : a.R →+* A) (x' : b.R →+* A) (Γ : w427199 e.s.N A) : Prop :=
  ∀ (B : Type) [CommRing B] φ (z : A →+* B) G G', w590302 p B → Lift p φ → w394300 e a φ (z.comp x) G → w394300 e b φ (z.comp x') G' →
    w697109 φ G G' (Γ.map z)
structure w417289 (x : a.R →+* U.S) (x' : a'.R →+* U.S) (Γ : w427199 e.s.N U.S) : Prop where
  nb : w219439 a U x ∧ ∀ φ, w933418.Lift a φ → IsUnit (w644965 e.H e.μ ((e.Φ a φ).map x))
  w807418 : U.w962158 {z | ∃ α y, w038703 e N α y ∧ w279396 e N a a' κ α y ((e.ι.comp z).comp x) ((e.ι.comp z).comp x') (Γ.map (e.ι.comp z))}
  fl : w559729 a a' x x' Γ
def w292459 (b : w873598 e L') (β : w427199 D.n ℚ) (x : a.R →+* U.S) (x' : b.R →+* U.S) (c : w427199 e.s.N U.S) : Prop := v298013 e.H.L c ∧ w925180 e.H e.μ c ∧
  w559729 a b x x' c ∧ w145145 a b x x' c ∧ ∀ z : U.S →+* e.w.V, z.comp U.j = e.ι → ∃ y E E', a.w662836 (z.comp x) y E ∧
    b.w662836 (z.comp x') (v159054 β y) E' ∧ E' * v083616 β = (c.map fun f => (z f : ℂ)) * E
variable (e) in
def w161820 (α : w427199 D.n ℚ) (y : w295602 D.n ℝ) : Prop := w933418.Eqv p 3 α 1 ∧ ∃ M, M.Coprime p ∧ ∃ a ∈ e.𝒜 (3 * M), ∃ a' ∈ e.𝒜 (3 * M), ∃ U x x' Γ,
  w417289 a N a' (w342685 p α) U x x' Γ ∧ ∃ z ∈ U.w380327, w279396 e N a a' (w342685 p α) α y ((e.ι.comp z).comp x) ((e.ι.comp z).comp x') (Γ.map (e.ι.comp z))
abbrev w958087 (φ : a.R →+* a.R) (k : ℕ) := w387077 p e.H e.μ e.w836620 k (e.v157470 a φ) U
variable {a U} {φ : a.R →+* a.R} {k : ℕ} (I : w958087 a U φ k)
def w649967 (E₀ : w387038 e) (g : w427199 e.s.N e.W) : Set (U.S →+* e.W) := {z | z ∈ U.w380327 ∧ ∃ β E, ∃ ε : w397618 e, v747052 D p β ∧
  a.w662836 ((e.ι.comp z).comp I.x) (v159054 β D.y₀) E ∧ w364621 e ε * E * v083616 β = E₀ ∧ w686899 p k (I.e.map z) (g * ε)}
def w131897 (E₀ : w387038 e) : Set (U.S →+* e.W) := {z | z ∈ U.w380327 ∧ ∀ f, (∀ z' ∈ w649967 I E₀ 1, (p : e.W) ∣ z' f) → (p : e.W) ∣ z f}
def w681938 (n : w427199 e.s.N e.W) (V : w110935 e) (π : U.S →+* V.S) (x' : a'.R →+* V.S) (g : w427199 e.s.N V.S) : Prop := a' ∈ e.𝒜 L ∧ κ ∈ w784683 D p 3 ∧
  w954675 U V π ∧ v298013 e.H.L g ∧ w417289 a N a' κ V (π.comp I.x) x' (g * n.map V.j * I.e.map π)
variable (e)
def w175255 (Q : ∀ {L : ℕ}, w873598 e L → Prop) : Prop := ∀ M, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M), Q a
def w725118 (k : ℕ) (Q : ∀ {L : ℕ} {a : w873598 e L} {U : w110935 e} {φ : a.R →+* a.R}, w958087 a U φ k → Prop) : Prop :=
  w175255 e fun a => ∀ U φ (I : w958087 a U φ k), w933418.Lift a φ → w219439 a U I.x → Q I
def w357067 (k : ℕ) (E₀ : w387038 e) : Set (w427199 e.s.N e.W) := {g | g ∈ w619142 e.H e.μ e.w836620 ∧ w725118 e k fun I => w649967 I E₀ g ⊆ w131897 I E₀}

def w749978 : Prop := w632955 fun {D _ _ _} e _ => w933418.w164906 e.𝒜 e.r 3 D.y₀ e.𝔱
def w989905 : Prop := w632955 fun e _ => w933418.w412132 e.𝒜
def w375998 : Prop := w632955 fun {D _ p _} e _ => w175255 e fun a => (∀ c, (∀ i, a.d i c = 0) → (∀ x : a.R →+* e.w.V, x c ∈ e.ι.range) ∧
    ∀ (A : Type) [CommRing A] (j : e.W →+* A) (x : a.R →+* A), w590302 p A → (w584435 p A).IsPrime → x c ∈ j.range) ∧
  (∃ U x, w219439 a U x ∧ ∀ (A : Type) [CommRing A] j ξ, IsAdicComplete (w584435 p A) A → w682678 e a j ξ → ∃! y : U.S →+* A, y.comp x = ξ ∧ y.comp U.j = j) ∧
  ∀ U x, w219439 a U x → (∀ (A : Type) [CommRing A] (y : U.S →+* A), IsHausdorff (w584435 p A) A → (w584435 p A).IsPrime →
      w682678 e a (y.comp U.j) (y.comp x)) ∧
    (∀ T, T = ⊤ ∨ w933418.w014786 D.y₀ e.𝔱 T → ∀ z ∈ U.w380327, ∀ y ∈ D.v460018 T D.y₀, ∀ E f, a.w662836 ((e.ι.comp z).comp x) y E → IsUnit (z f) →
      ∃ α E', ∃ z' : U.S →+* e.w.V, w933418.w788159 D e.r 3 T α ∧ z'.comp U.j = e.ι ∧ a.w662836 (z'.comp x) (v159054 α D.y₀) E' ∧ IsUnit (z' f)) ∧
    ∀ φ k, w933418.Lift a φ → IsUnit (w644965 e.H e.μ ((e.Φ a φ).map x)) → ∃ (J : w110935 e) (I : w958087 a J φ k), ∃ π, w763072 I π x
def w350496 : Prop := w632955 fun {D _ p _} e _ => w175255 e fun a => w175255 e fun b => (∀ η g β U x, v747052 D p β → Over a b η g β → w219439 a U x →
    w377851 p η ∧ w292459 a U b β x (x.comp η) (g.1.map x)) ∧ ∀ β (U V : w110935 e) x x' y E E', ∀ z ∈ U.w380327, ∀ z' ∈ V.w380327, v747052 D p β → w219439 a U x → w219439 b V x' →
  a.w662836 ((e.ι.comp z).comp x) y E → b.w662836 ((e.ι.comp z').comp x') (v159054 β y) E' → ∀ M₀, Nat.Coprime M₀ p →
    ∃ M, M.Coprime p ∧ M₀ ∣ M ∧ ∃ c ∈ e.𝒜 (3 * M), ∃ η g η' g' E₁, ∃ (T : w110935 e) (π : U.S →+* T.S) (ρ : V.S →+* T.S) (x₁ : c.R →+* T.S), ∃ w ∈ T.w380327, Over c a η g 1 ∧ Over c b η' g' β ∧ w954675 U T π ∧
      T.w806956 ∧ ρ.comp V.j = T.j ∧ w377851 p (MvPolynomial.eval₂Hom T.j (ρ ∘ V.t)) ∧ w377851 p (MvPolynomial.eval₂Hom T.j (x₁ ∘ c.t)) ∧
      RingHom.comp x₁ η = π.comp x ∧ RingHom.comp x₁ η' = ρ.comp x' ∧ w.comp π = z ∧ w.comp ρ = z' ∧ c.w662836 ((e.ι.comp w).comp x₁) y E₁
def w790947 : Prop := w632955 fun {D 𝒞 _ _} e _ => w175255 e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ,
  (∀ ξ w005195 Γ, (v017302 e N a a' κ e.ι ξ w005195 Γ → ∃ α y, w279396 e N a a' κ α y ξ w005195 Γ) ∧ ((∀ f, (∀ α y ζ ζ' Γ', w846758 e.w D α →
    w279396 e N a a' κ α y ζ ζ' Γ' → val e a a' e.ι ζ ζ' Γ' f = 0) → val e a a' e.ι ξ w005195 Γ f = 0) →
      ∃ α y, w846758 e.w D α ∧ w279396 e N a a' κ α y ξ w005195 Γ)) ∧
  ∀ (K : Type) [Field K] [CharZero K] (j : e.W →+* K) x x' Γ, v017302 e N a a' κ j x x' Γ → (∀ i, IsAlgebraic x.range (x' (a'.t i))) ∧
    (∀ i i', IsAlgebraic x.range (Γ i i')) ∧ ∀ i f (O : ValuationSubring K), w933418.v209447 a' i f → (∀ r, x r ∈ O) →
      ∃ T ∈ 𝒞.𝒯 3, ∀ l ∈ T, x' (f l) ≠ 0 ∧ ∀ l', x' (f l') / x' (f l) ∈ O
def w972990 : Prop := w632955 fun e _ => w175255 e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ, ∃ P : Polynomial a.R, P ≠ 0 ∧ ∀ α y
  (x : a.R →+* w380013.w413510 e.s.m e.W) x' Γ, (∀ i, ∃ c, x (a.t i) = .C c + .X i) → w925180 e.H e.μ Γ → w559729 a a' x x' Γ →
  let z := e.ι.comp MvPowerSeries.constantCoeff
  w279396 e N a a' κ α y (z.comp x) (z.comp x') (Γ.map z) → (∀ i, P.eval₂ x (x' (a'.t i)) = 0) ∧ ∀ i j, P.eval₂ x (Γ i j) = 0

def w252930 : Prop := w632955 fun e _ => ∃ F, w862183 e F
def w593892 : Prop := w632955 fun {D _ p _} e _ => ∀ F, w862183 e F → (∀ k, ∀ t ∈ w931492 e, ∃ θ, ∃ t' ∈ w931492 e, v747052 D p θ ∧ v159054 θ D.y₀ = D.y₀ ∧
  w364621 e F * v083616 θ = w364621 e (t' * F) ∧ w686899 p k t' t) ∧ ∃ θ l, w413510 e θ D.y₀ (w364621 e F) l ∧ ∀ i, e.w836620 (l i) = l i
def w794137 : Prop := w632955 fun {D _ p _} e _ => ∀ F, w862183 e F → ∀ i, e.H.wt i ≠ 0 → e.H.wt i ⬝ᵥ e.μ = 0 → ∃ T θ' l, ∃ π : w397618 e, ∃ y ∈ D.v460018 T D.y₀,
  ∃ g ∈ w476069.G e.H ⊤ (⊤ : Subring ℂ), w933418.w014786 D.y₀ e.𝔱 T ∧ w609625 e.H π i ∧ w413510 e θ' y (g * w364621 e F) l ∧
    (∃ j, w609625 e.H π j ∧ IsUnit (l j ^ (2 * (p - 1)) - 1)) ∧ ∀ ν (u : e.Wˣ), w943703 e.H π i ν → e.w836620 u = u → ∃ θ, ∃ t ∈ w931492 e, v747052 D p θ ∧
      w364621 e F * v083616 θ = w364621 e (t * F) ∧ w686899 p 1 t (e.H.w857491 ν u) ∧ Commute θ θ' ∧ (∀ x ∈ D.v460018 T D.y₀, v159054 θ x = x) ∧
      ∀ α, w933418.w788159 D e.r 3 T α → Commute α θ
def w779700 : Prop := w632955 fun {_ _ p _} e _ => w175255 e fun a => ∀ θ y (E : w387038 e) l ξ, ∀ g ∈ w476069.G e.H ⊤ (⊤ : Subring ℂ), a.w662836 ξ y E → w413510 e θ y (g * E) l →
  ∃ x, ∃ ε : w397618 e, ∃ t ∈ w476069.T e.H (⊤ : Subring ℂ), ξ = e.ι.comp x ∧ w060560 e.H ε ∧ w925180 e.H e.μ ε ∧ w364621 e ε = t * g ∧ ∀ G, w394300 e a e.w836620 x G →
    ∃ u : w397618 e, w231902 e.H (w476069.w095070 ⊤ e.μ) u ∧ w697109 e.w836620 G (w237790 p e.H e.μ e.W * u) ε ∧ diagonal (e.w836620 ∘ l) * u = u * diagonal l
def w767177 : Prop := w632955 fun e _ => ∃ E₀, w816339 e E₀
def w774716 : Prop := w632955 fun {D _ p _} e _ => ∀ k E₀, w816339 e E₀ → (∀ g ∈ w357067 e k E₀, ∀ g' ∈ w357067 e k E₀, g * g' ∈ w357067 e k E₀) ∧
  (∀ g ∈ w619142 e.H e.μ e.w836620, w686899 p k g 1 ∨ g ∈ w476069.T e.H ⊤ → g ∈ w357067 e k E₀) ∧ w725118 e k fun {_ a _ _} I => ∀ z ∈ w131897 I E₀, ∀ θ y E (c : w397618 e),
    ∀ g ∈ w619142 e.H e.μ e.w836620, v747052 D p θ → v159054 θ y = y → a.w662836 ((e.ι.comp z).comp I.x) y E → E * v083616 θ = w364621 e c * E →
      w686899 p k (g * I.e.map z * c) (I.e.map z) → g ∈ w357067 e k E₀
def w915286 : Prop := w632955 fun {_ _ p _} e _ => ∀ k E₀, 0 < k → w816339 e E₀ → ∀ i, e.H.wt i ≠ 0 → e.H.wt i ⬝ᵥ e.μ = 0 → ∃ h ∈ w357067 e k E₀, ∃ π : w397618 e,
  w609625 e.H π i ∧ (∀ ν (u : e.Wˣ), w943703 e.H π i ν → e.w836620 u = u → w686899 p 1 (h * e.H.w857491 ν u) (e.H.w857491 ν u * h)) ∧ ∃ (x : e.W) (v : w295602 e.s.N e.W),
    IsUnit (x ^ (2 * (p - 1)) - 1) ∧ (∃ j, IsUnit (v j)) ∧ π *ᵥ v = v ∧ ∀ j, (p : e.W) ∣ (h *ᵥ v - x • v) j
def w189954 : Prop := w632955 fun e _ => ∀ k E₀, w816339 e E₀ → w725118 e k fun {_ _ U _} I => ∀ g ∈ w619142 e.H e.μ e.w836620, U.w962158 (w649967 I E₀ g)

def w610366 : Prop := w632955 fun {D _ p _} e _ => w175255 e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ U x x' Γ, w417289 a N a' κ U x x' Γ →
  w760293 e N a a' κ U.j x x' Γ ∧ w925180 e.H e.μ Γ ∧ w145145 a a' x x' Γ ∧
  (∀ φ, w933418.Lift a' φ → IsUnit (w644965 e.H e.μ ((e.Φ a' φ).map x'))) ∧ (∀ z : U.S →+* e.w.V, z.comp U.j = e.ι →
    ∃ α y, w846758 e.w D α ∧ w279396 e N a a' κ α y (z.comp x) (z.comp x') (Γ.map z)) ∧
  (∀ V π, w954675 U V π → w417289 a N a' κ V (π.comp x) (π.comp x') (Γ.map π)) ∧
  ∀ b ∈ e.𝒜 L, ∀ c ∈ e.𝒜 L, ∀ γ ∈ D.w499190 3, ∀ η g η' g', Over c a' η g 1 → Over c b η' g' (w933418.w277309 γ.1) → ∀ (A : Type) [CommRing A]
    (z : U.S →+* A) (ζ : c.R →+* A), IsAdicComplete (w584435 p A) A → ζ.comp η = z.comp x' → ∃ (V : w110935 e) (π : _) (ζ' : c.R →+* V.S) (z' : V.S →+* A),
      w954675 U V π ∧ z'.comp π = z ∧ z'.comp ζ' = ζ ∧ RingHom.comp ζ' η = π.comp x' ∧ w417289 a N b (w342685 p (w933418.w277309 γ.1) * κ) V (π.comp x)
        (RingHom.comp ζ' η') ((g' * g⁻¹).1.map ζ' * Γ.map π)
def w802107 : Prop := w632955 fun {_ _ p _} e _ => ∀ N, w725118 e (4 * N + 1) fun {_ _ U _} I => U.w806956 → ∀ n ∈ v885827 p e.H e.μ e.w836620 N,
  ∃ a' κ V π x' g, w681938 N a' κ I n V π x' g ∧ V.w806956
def w033972 : Prop := w632955 fun {D _ p _} e _ => ∀ N α y β β' α', w161820 e N α y → v747052 D p β → v747052 D p β' → α' * β = β' * α →
  w940399 D D (p ^ (2 * N)) α' → w175255 e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ ξ w005195 E E', a.w662836 ξ (v159054 β y) E → a'.w662836 w005195 (v159054 α' (v159054 β y)) E' →
    ∃ U x x' Γ, w417289 a N a' (w342685 p α') U x x' Γ ∧ ∃ z ∈ U.w380327, ξ = (e.ι.comp z).comp x ∧ w005195 = (e.ι.comp z).comp x' ∧
      w279396 e N a a' (w342685 p α') α' (v159054 β y) ξ w005195 (Γ.map (e.ι.comp z))
def w681509 : Prop := w632955 fun {D _ p _} e _ => ∀ N α, w161820 e N α D.y₀ → w846758 e.w D α ∧ w940399 D D (p ^ N) (α * (e.δ ^ N)⁻¹) ∧
  (∃ j, 0 < j ∧ w940399 D D (p ^ j) (α * e.δ ^ j * α⁻¹))
def w018890 : Prop := w632955 fun {D _ p _} e _ => ∀ N β, v747052 D p β → (∀ α, w038703 e N α (v159054 β D.y₀) → w940399 D D (p ^ (2 * N)) α → w933418.Eqv p 3 α 1 →
    w161820 e N α (v159054 β D.y₀)) ∧ ∀ α α', w161820 e N α (v159054 β D.y₀) → w161820 e N α' (v159054 β D.y₀) → w175255 e fun b => w175255 e fun b' => ∀ ξ w005195 (E E' : w387038 e)
      (g : w427199 e.s.N e.w.V), b.w662836 ξ (v159054 α (v159054 β D.y₀)) E → b'.w662836 w005195 (v159054 α' (v159054 β D.y₀)) E' → IsUnit g →
      E' * v083616 α' = g.map e.w.V.subtype * E * v083616 α → ∃ γ ∈ D.w499190 3, α' = w933418.w277309 γ.1 * α
def w059462 : Prop := w632955 fun {D _ p _} e _ => w175255 e fun {L} a => ∀ a₁ ∈ e.𝒜 L, ∀ a₂ ∈ e.𝒜 L, ∀ N, ∀ κ₁ ∈ w784683 D p 3, ∀ κ₂ ∈ w784683 D p 3,
  ∀ (U : w110935 e) x x₁ x₂ (Γ g : w427199 e.s.N U.S), IsUnit g → w417289 a N a₁ κ₁ U x x₁ Γ → w417289 a N a₂ κ₂ U x x₂ (g * Γ) →
    w760293 e 0 a₁ a₂ (κ₂ * κ₁⁻¹) U.j x₁ x₂ g
def w973852 : Prop := w632955 fun {D _ p _} e _ => w175255 e fun {L} a => ∀ (A : Type) [CommRing A] (j : e.W →+* A), w590302 p A →
  ∀ κ ∈ w784683 D p 3, (∀ b ∈ e.𝒜 L, ∀ x x' g i f i' f', w760293 e 0 a b κ j x x' g → w933418.v209447 a i f → w933418.v209447 b i' f' →
    ∀ l l', x (f l) * x' (f' l') = x (f l') * x' (f' l)) ∧ ∃ (n : ℕ) (u u' : Fin n → a.R), (p : a.R) ∣ ∑ l, u l * u' l - 1 ∧
    ∀ (x x' : a.R →+* A) g, w760293 e 0 a a κ j x x' g → IsUnit (∑ l, x (u l) * x' (u' l)) → Nontrivial A → x = x' ∧ g = 1 ∧ w929197 L κ 1
def w492923 : Prop := w632955 fun {_ _ p _} e _ => ∀ N k, w725118 e k fun I => ∀ n a' κ V π x' g, w681938 N a' κ I n V π x' g →
  ∀ (O K : Type) [CommRing O] [Field K] [IsAlgClosed K] (ρ : O →+* LaurentSeries K) (z : V.S →+* O), w590302 p O → Function.Surjective ρ →
    RingHom.ker ρ = w584435 p O → w419489 ρ (z.comp (π.comp I.x)) → ∃ (V' : w110935 e) (z' : V'.S →+* O), ∃ b π' y g', w954675 V V' π' ∧
      w681938 N b κ I n V' (π'.comp π) y g' ∧ z'.comp π' = z ∧ w419489 ρ (z'.comp y)
def w672629 : Prop := w632955 fun {_ _ p _} e _ => ∀ N, w725118 e (4 * N + 1) fun {_ _ U _} I => ∀ n ∈ v885827 p e.H e.μ e.w836620 N,
  ∀ P : Ideal U.S, P.IsPrime → (p : U.S) ∈ P → ∃ a' κ V π x' g, w681938 N a' κ I n V π x' g ∧ ∃ Q : Ideal V.S, Q.IsPrime ∧ Q.comap π = P
def w716099 : Prop := w632955 fun {D _ p _} e _ => ∀ N, w725118 e (4 * N + 1) fun {L a U _} I => ∀ a' ∈ e.𝒜 L, ∀ κ ∈ w784683 D p 3,
  ∀ (O : Type) [CommRing O] φ (z : U.S →+* O) x' Γ, w733712 p φ φ (RingHom.id O) → w760293 e N a a' κ (z.comp U.j) (z.comp I.x) x' Γ →
    ∃ (T : Type) (_ : CommRing T) (ψ : T →+* T) (i : O →+* T), ∃ n ∈ v885827 p e.H e.μ e.w836620 N, ∃ (V : w110935 e) (w : V.S →+* T), ∃ π y g, w733712 p φ ψ i ∧
      w681938 N a' κ I n V π y g ∧ w.comp π = i.comp z ∧ w.comp y = i.comp x' ∧ (g * n.map V.j * I.e.map π).map w = Γ.map i
def w760506 : Prop := w460388 → w183076 → w300258 → w433442 → w875007 → w920562 → w711959 → w760503 → w748115 → w842124 → w258687 → w494866 → w789242 → w355945 → w836032 → w854589 → w515952 → w375998 → w790947 →
  w610366 → w059462 → w973852 → w492923 → w672629 → w716099 → w600981
def w047345 : Prop := w460388 → w015664 → w258687 → w214240 → w375998 → w350496 → w767177 → w931461

end w581521.w556393
