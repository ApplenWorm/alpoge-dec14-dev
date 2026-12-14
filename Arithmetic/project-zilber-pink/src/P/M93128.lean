import P.M06019
import P.M86607
import P.M78803
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w556393
open Matrix w380013 w063846
open Lie (v298013)
open w933418 (w289150 w940399 v159054 v083616 Over w846758)
variable {D : w063846} {𝒞 : D.v410370} {p : ℕ} [Fact p.Prime] (e : w579524 D 𝒞 p)
variable {e} {L L' : ℕ} (a : w873598 e L) (N : ℕ) (a' : w873598 e L) (κ : w427199 D.n (w119390 p)) (U : w110935 e)
variable {a U} {φ : a.R →+* a.R} {k : ℕ} (I : w958087 a U φ k)
variable (e)
def w818735 : Prop := w786381 (w185926 := (w399838.Y.v836415 2)) (Sₜ := w399838.Y.w632472.top) fun e _ => w933418.w412132 e.𝒜
def w976151 : Prop := w786381 (w185926 := (w399838.Y.v836415 7)) (Sₜ := w399838.Y.w632472.top) fun {D _ p _} e _ => w175255 e fun a => (∀ c, (∀ i, a.d i c = 0) → (∀ x : a.R →+* e.w.V, x c ∈ e.ι.range) ∧
    ∀ (A : Type) [CommRing A] (j : e.W →+* A) (x : a.R →+* A), w590302 p A → (w584435 p A).IsPrime → x c ∈ j.range) ∧
  (∃ U x, w219439 a U x ∧ ∀ (A : Type) [CommRing A] j ξ, IsAdicComplete (w584435 p A) A → w682678 e a j ξ → ∃! y : U.S →+* A, y.comp x = ξ ∧ y.comp U.j = j) ∧
  ∀ U x, w219439 a U x → (∀ (A : Type) [CommRing A] (y : U.S →+* A), IsHausdorff (w584435 p A) A → (w584435 p A).IsPrime →
      w682678 e a (y.comp U.j) (y.comp x)) ∧
    (∀ T, T = ⊤ ∨ w933418.w014786 D.y₀ e.𝔱 T → ∀ z ∈ U.w380327, ∀ y ∈ D.v460018 T D.y₀, ∀ E f, a.w662836 ((e.ι.comp z).comp x) y E → IsUnit (z f) →
      ∃ α E', ∃ z' : U.S →+* e.w.V, w933418.w788159 D e.r 3 T α ∧ z'.comp U.j = e.ι ∧ a.w662836 (z'.comp x) (v159054 α D.y₀) E' ∧ IsUnit (z' f)) ∧
    ∀ φ k, w933418.Lift a φ → IsUnit (w644965 e.H e.μ ((e.Φ a φ).map x)) → ∃ (J : w110935 e) (I : w958087 a J φ k), ∃ π, w763072 I π x
def w544598 : Prop := w786381 (w185926 := (w399838.Y.v836415 6)) (Sₜ := w399838.Y.w632472.top) fun {D _ p _} e _ => w175255 e fun a => w175255 e fun b => (∀ η g β U x, v747052 D p β → Over a b η g β → w219439 a U x →
    w377851 p η ∧ w292459 a U b β x (x.comp η) (g.1.map x)) ∧ ∀ β (U V : w110935 e) x x' y E E', ∀ z ∈ U.w380327, ∀ z' ∈ V.w380327, v747052 D p β → w219439 a U x → w219439 b V x' →
  a.w662836 ((e.ι.comp z).comp x) y E → b.w662836 ((e.ι.comp z').comp x') (v159054 β y) E' → ∀ M₀, Nat.Coprime M₀ p →
    ∃ M, M.Coprime p ∧ M₀ ∣ M ∧ ∃ c ∈ e.𝒜 (3 * M), ∃ η g η' g' E₁, ∃ (T : w110935 e) (π : U.S →+* T.S) (ρ : V.S →+* T.S) (x₁ : c.R →+* T.S), ∃ w ∈ T.w380327, Over c a η g 1 ∧ Over c b η' g' β ∧ w954675 U T π ∧
      T.w806956 ∧ ρ.comp V.j = T.j ∧ w377851 p (MvPolynomial.eval₂Hom T.j (ρ ∘ V.t)) ∧ w377851 p (MvPolynomial.eval₂Hom T.j (x₁ ∘ c.t)) ∧
      RingHom.comp x₁ η = π.comp x ∧ RingHom.comp x₁ η' = ρ.comp x' ∧ w.comp π = z ∧ w.comp ρ = z' ∧ c.w662836 ((e.ι.comp w).comp x₁) y E₁
def w822996 : Prop := w786381 (w185926 := (w399838.Y.v836415 1)) (Sₜ := w399838.Y.w632472.top) fun {D 𝒞 _ _} e _ => w175255 e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ,
  (∀ ξ w005195 Γ, (v017302 e N a a' κ e.ι ξ w005195 Γ → ∃ α y, w279396 e N a a' κ α y ξ w005195 Γ) ∧ ((∀ f, (∀ α y ζ ζ' Γ', w846758 e.w D α →
    w279396 e N a a' κ α y ζ ζ' Γ' → val e a a' e.ι ζ ζ' Γ' f = 0) → val e a a' e.ι ξ w005195 Γ f = 0) →
      ∃ α y, w846758 e.w D α ∧ w279396 e N a a' κ α y ξ w005195 Γ)) ∧
  ∀ (K : Type) [Field K] [CharZero K] (j : e.W →+* K) x x' Γ, v017302 e N a a' κ j x x' Γ → (∀ i, IsAlgebraic x.range (x' (a'.t i))) ∧
    (∀ i i', IsAlgebraic x.range (Γ i i')) ∧ ∀ i f (O : ValuationSubring K), w933418.v209447 a' i f → (∀ r, x r ∈ O) →
      ∃ T ∈ 𝒞.𝒯 3, ∀ l ∈ T, x' (f l) ≠ 0 ∧ ∀ l', x' (f l') / x' (f l) ∈ O
def w766973 : Prop := w786381 (w185926 := (w399838.Y.v836415 2)) (Sₜ := w399838.Y.w632472.top) fun e _ => w175255 e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ, ∃ P : Polynomial a.R, P ≠ 0 ∧ ∀ α y
  (x : a.R →+* w380013.w413510 e.s.m e.W) x' Γ, (∀ i, ∃ c, x (a.t i) = .C c + .X i) → w925180 e.H e.μ Γ → w559729 a a' x x' Γ →
  let z := e.ι.comp MvPowerSeries.constantCoeff
  w279396 e N a a' κ α y (z.comp x) (z.comp x') (Γ.map z) → (∀ i, P.eval₂ x (x' (a'.t i)) = 0) ∧ ∀ i j, P.eval₂ x (Γ i j) = 0
def w808606 : Prop := w786381 (w185926 := (w399838.Y.v836415 1)) (Sₜ := w399838.Y.w632472.top) fun e _ => ∃ F, w862183 e F
def w645423 : Prop := w786381 (w185926 := (w399838.Y.v836415 1)) (Sₜ := w399838.Y.w632472.top) fun {D _ p _} e _ => ∀ F, w862183 e F → (∀ k, ∀ t ∈ w931492 e, ∃ θ, ∃ t' ∈ w931492 e, v747052 D p θ ∧ v159054 θ D.y₀ = D.y₀ ∧
  w364621 e F * v083616 θ = w364621 e (t' * F) ∧ w686899 p k t' t) ∧ ∃ θ l, w413510 e θ D.y₀ (w364621 e F) l ∧ ∀ i, e.w836620 (l i) = l i
def w832332 : Prop := w786381 (w185926 := (w399838.Y.v836415 1)) (Sₜ := w399838.Y.w632472.top) fun {D _ p _} e _ => ∀ F, w862183 e F → ∀ i, e.H.wt i ≠ 0 → e.H.wt i ⬝ᵥ e.μ = 0 → ∃ T θ' l, ∃ π : w397618 e, ∃ y ∈ D.v460018 T D.y₀,
  ∃ g ∈ w476069.G e.H ⊤ (⊤ : Subring ℂ), w933418.w014786 D.y₀ e.𝔱 T ∧ w609625 e.H π i ∧ w413510 e θ' y (g * w364621 e F) l ∧
    (∃ j, w609625 e.H π j ∧ IsUnit (l j ^ (2 * (p - 1)) - 1)) ∧ ∀ ν (u : e.Wˣ), w943703 e.H π i ν → e.w836620 u = u → ∃ θ, ∃ t ∈ w931492 e, v747052 D p θ ∧
      w364621 e F * v083616 θ = w364621 e (t * F) ∧ w686899 p 1 t (e.H.w857491 ν u) ∧ Commute θ θ' ∧ (∀ x ∈ D.v460018 T D.y₀, v159054 θ x = x) ∧
      ∀ α, w933418.w788159 D e.r 3 T α → Commute α θ
def w010525 : Prop := w786381 (w185926 := (w399838.Y.v836415 6)) (Sₜ := w399838.Y.w632472.top) fun {_ _ p _} e _ => w175255 e fun a => ∀ θ y (E : w387038 e) l ξ, ∀ g ∈ w476069.G e.H ⊤ (⊤ : Subring ℂ), a.w662836 ξ y E → w413510 e θ y (g * E) l →
  ∃ x, ∃ ε : w397618 e, ∃ t ∈ w476069.T e.H (⊤ : Subring ℂ), ξ = e.ι.comp x ∧ w060560 e.H ε ∧ w925180 e.H e.μ ε ∧ w364621 e ε = t * g ∧ ∀ G, w394300 e a e.w836620 x G →
    ∃ u : w397618 e, w231902 e.H (w476069.w095070 ⊤ e.μ) u ∧ w697109 e.w836620 G (w237790 p e.H e.μ e.W * u) ε ∧ diagonal (e.w836620 ∘ l) * u = u * diagonal l
def w526299 : Prop := w786381 (w185926 := (w399838.Y.v836415 7)) (Sₜ := w399838.Y.w632472.top) fun e _ => ∃ E₀, w816339 e E₀
def w387321 : Prop := w786381 (w185926 := (w399838.Y.v836415 19)) (Sₜ := w399838.Y.w632472.top) fun {D _ p _} e _ => ∀ k E₀, w816339 e E₀ → (∀ g ∈ w357067 e k E₀, ∀ g' ∈ w357067 e k E₀, g * g' ∈ w357067 e k E₀) ∧
  (∀ g ∈ w619142 e.H e.μ e.w836620, w686899 p k g 1 ∨ g ∈ w476069.T e.H ⊤ → g ∈ w357067 e k E₀) ∧ w725118 e k fun {_ a _ _} I => ∀ z ∈ w131897 I E₀, ∀ θ y E (c : w397618 e),
    ∀ g ∈ w619142 e.H e.μ e.w836620, v747052 D p θ → v159054 θ y = y → a.w662836 ((e.ι.comp z).comp I.x) y E → E * v083616 θ = w364621 e c * E →
      w686899 p k (g * I.e.map z * c) (I.e.map z) → g ∈ w357067 e k E₀
def w782289 : Prop := w786381 (w185926 := (w399838.Y.v836415 20)) (Sₜ := w399838.Y.w632472.top) fun {_ _ p _} e _ => ∀ k E₀, 0 < k → w816339 e E₀ → ∀ i, e.H.wt i ≠ 0 → e.H.wt i ⬝ᵥ e.μ = 0 → ∃ h ∈ w357067 e k E₀, ∃ π : w397618 e,
  w609625 e.H π i ∧ (∀ ν (u : e.Wˣ), w943703 e.H π i ν → e.w836620 u = u → w686899 p 1 (h * e.H.w857491 ν u) (e.H.w857491 ν u * h)) ∧ ∃ (x : e.W) (v : w295602 e.s.N e.W),
    IsUnit (x ^ (2 * (p - 1)) - 1) ∧ (∃ j, IsUnit (v j)) ∧ π *ᵥ v = v ∧ ∀ j, (p : e.W) ∣ (h *ᵥ v - x • v) j
def w197801 : Prop := w786381 (w185926 := (w399838.Y.v836415 21)) (Sₜ := w399838.Y.w632472.top) fun e _ => ∀ k E₀, w816339 e E₀ → w725118 e k fun {_ _ U _} I => ∀ g ∈ w619142 e.H e.μ e.w836620, U.w962158 (w649967 I E₀ g)
def w153586 : Prop := w786381 (w185926 := (w399838.Y.v836415 9)) (Sₜ := w399838.Y.w632472.top) fun {D _ p _} e _ => w175255 e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ U x x' Γ, w417289 a N a' κ U x x' Γ →
  w760293 e N a a' κ U.j x x' Γ ∧ w925180 e.H e.μ Γ ∧ w145145 a a' x x' Γ ∧
  (∀ φ, w933418.Lift a' φ → IsUnit (w644965 e.H e.μ ((e.Φ a' φ).map x'))) ∧ (∀ z : U.S →+* e.w.V, z.comp U.j = e.ι →
    ∃ α y, w846758 e.w D α ∧ w279396 e N a a' κ α y (z.comp x) (z.comp x') (Γ.map z)) ∧
  (∀ V π, w954675 U V π → w417289 a N a' κ V (π.comp x) (π.comp x') (Γ.map π)) ∧
  ∀ b ∈ e.𝒜 L, ∀ c ∈ e.𝒜 L, ∀ γ ∈ D.w499190 3, ∀ η g η' g', Over c a' η g 1 → Over c b η' g' (w933418.w277309 γ.1) → ∀ (A : Type) [CommRing A]
    (z : U.S →+* A) (ζ : c.R →+* A), IsAdicComplete (w584435 p A) A → ζ.comp η = z.comp x' → ∃ (V : w110935 e) (π : _) (ζ' : c.R →+* V.S) (z' : V.S →+* A),
      w954675 U V π ∧ z'.comp π = z ∧ z'.comp ζ' = ζ ∧ RingHom.comp ζ' η = π.comp x' ∧ w417289 a N b (w342685 p (w933418.w277309 γ.1) * κ) V (π.comp x)
        (RingHom.comp ζ' η') ((g' * g⁻¹).1.map ζ' * Γ.map π)
def w467560 : Prop := w786381 (w185926 := (w399838.Y.v836415 24)) (Sₜ := w399838.Y.w632472.top) fun {_ _ p _} e _ => ∀ N, w725118 e (4 * N + 1) fun {_ _ U _} I => U.w806956 → ∀ n ∈ v885827 p e.H e.μ e.w836620 N,
  ∃ a' κ V π x' g, w681938 N a' κ I n V π x' g ∧ V.w806956
def w220994 : Prop := w786381 (w185926 := (w399838.Y.v836415 10)) (Sₜ := w399838.Y.w632472.top) fun {D _ p _} e _ => ∀ N α y β β' α', w161820 e N α y → v747052 D p β → v747052 D p β' → α' * β = β' * α →
  w940399 D D (p ^ (2 * N)) α' → w175255 e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ ξ w005195 E E', a.w662836 ξ (v159054 β y) E → a'.w662836 w005195 (v159054 α' (v159054 β y)) E' →
    ∃ U x x' Γ, w417289 a N a' (w342685 p α') U x x' Γ ∧ ∃ z ∈ U.w380327, ξ = (e.ι.comp z).comp x ∧ w005195 = (e.ι.comp z).comp x' ∧
      w279396 e N a a' (w342685 p α') α' (v159054 β y) ξ w005195 (Γ.map (e.ι.comp z))
def w804083 : Prop := w786381 (w185926 := (w399838.Y.v836415 11)) (Sₜ := w399838.Y.w632472.top) fun {D _ p _} e _ => ∀ N α, w161820 e N α D.y₀ → w846758 e.w D α ∧ w940399 D D (p ^ N) (α * (e.δ ^ N)⁻¹) ∧
  (∃ j, 0 < j ∧ w940399 D D (p ^ j) (α * e.δ ^ j * α⁻¹))
def w918227 : Prop := w786381 (w185926 := (w399838.Y.v836415 26)) (Sₜ := w399838.Y.w632472.top) fun {D _ p _} e _ => ∀ N β, v747052 D p β → (∀ α, w038703 e N α (v159054 β D.y₀) → w940399 D D (p ^ (2 * N)) α → w933418.Eqv p 3 α 1 →
    w161820 e N α (v159054 β D.y₀)) ∧ ∀ α α', w161820 e N α (v159054 β D.y₀) → w161820 e N α' (v159054 β D.y₀) → w175255 e fun b => w175255 e fun b' => ∀ ξ w005195 (E E' : w387038 e)
      (g : w427199 e.s.N e.w.V), b.w662836 ξ (v159054 α (v159054 β D.y₀)) E → b'.w662836 w005195 (v159054 α' (v159054 β D.y₀)) E' → IsUnit g →
      E' * v083616 α' = g.map e.w.V.subtype * E * v083616 α → ∃ γ ∈ D.w499190 3, α' = w933418.w277309 γ.1 * α
def w852720 : Prop := w786381 (w185926 := (w399838.Y.v836415 27)) (Sₜ := w399838.Y.w632472.top) fun {D _ p _} e _ => w175255 e fun {L} a => ∀ a₁ ∈ e.𝒜 L, ∀ a₂ ∈ e.𝒜 L, ∀ N, ∀ κ₁ ∈ w784683 D p 3, ∀ κ₂ ∈ w784683 D p 3,
  ∀ (U : w110935 e) x x₁ x₂ (Γ g : w427199 e.s.N U.S), IsUnit g → w417289 a N a₁ κ₁ U x x₁ Γ → w417289 a N a₂ κ₂ U x x₂ (g * Γ) →
    w760293 e 0 a₁ a₂ (κ₂ * κ₁⁻¹) U.j x₁ x₂ g
def w704743 : Prop := w786381 (w185926 := (w399838.Y.v836415 2)) (Sₜ := w399838.Y.w632472.top) fun {D _ p _} e _ => w175255 e fun {L} a => ∀ (A : Type) [CommRing A] (j : e.W →+* A), w590302 p A →
  ∀ κ ∈ w784683 D p 3, (∀ b ∈ e.𝒜 L, ∀ x x' g i f i' f', w760293 e 0 a b κ j x x' g → w933418.v209447 a i f → w933418.v209447 b i' f' →
    ∀ l l', x (f l) * x' (f' l') = x (f l') * x' (f' l)) ∧ ∃ (n : ℕ) (u u' : Fin n → a.R), (p : a.R) ∣ ∑ l, u l * u' l - 1 ∧
    ∀ (x x' : a.R →+* A) g, w760293 e 0 a a κ j x x' g → IsUnit (∑ l, x (u l) * x' (u' l)) → Nontrivial A → x = x' ∧ g = 1 ∧ w929197 L κ 1
def w829230 : Prop := w786381 (w185926 := (w399838.Y.v836415 10)) (Sₜ := w399838.Y.w632472.top) fun {_ _ p _} e _ => ∀ N k, w725118 e k fun I => ∀ n a' κ V π x' g, w681938 N a' κ I n V π x' g →
  ∀ (O K : Type) [CommRing O] [Field K] [IsAlgClosed K] (ρ : O →+* LaurentSeries K) (z : V.S →+* O), w590302 p O → Function.Surjective ρ →
    RingHom.ker ρ = w584435 p O → w419489 ρ (z.comp (π.comp I.x)) → ∃ (V' : w110935 e) (z' : V'.S →+* O), ∃ b π' y g', w954675 V V' π' ∧
      w681938 N b κ I n V' (π'.comp π) y g' ∧ z'.comp π' = z ∧ w419489 ρ (z'.comp y)
def w604362 : Prop := w786381 (w185926 := (w399838.Y.v836415 30)) (Sₜ := w399838.Y.w632472.top) fun {_ _ p _} e _ => ∀ N, w725118 e (4 * N + 1) fun {_ _ U _} I => ∀ n ∈ v885827 p e.H e.μ e.w836620 N,
  ∀ P : Ideal U.S, P.IsPrime → (p : U.S) ∈ P → ∃ a' κ V π x' g, w681938 N a' κ I n V π x' g ∧ ∃ Q : Ideal V.S, Q.IsPrime ∧ Q.comap π = P
def w685350 : Prop := w786381 (w185926 := (w399838.Y.v836415 31)) (Sₜ := w399838.Y.w632472.top) fun {D _ p _} e _ => ∀ N, w725118 e (4 * N + 1) fun {L a U _} I => ∀ a' ∈ e.𝒜 L, ∀ κ ∈ w784683 D p 3,
  ∀ (O : Type) [CommRing O] φ (z : U.S →+* O) x' Γ, w733712 p φ φ (RingHom.id O) → w760293 e N a a' κ (z.comp U.j) (z.comp I.x) x' Γ →
    ∃ (T : Type) (_ : CommRing T) (ψ : T →+* T) (i : O →+* T), ∃ n ∈ v885827 p e.H e.μ e.w836620 N, ∃ (V : w110935 e) (w : V.S →+* T), ∃ π y g, w733712 p φ ψ i ∧
      w681938 N a' κ I n V π y g ∧ w.comp π = i.comp z ∧ w.comp y = i.comp x' ∧ (g * n.map V.j * I.e.map π).map w = Γ.map i
end w581521.w556393
