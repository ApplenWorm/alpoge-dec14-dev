import P.M51321
import P.M03304

set_option autoImplicit false
noncomputable section
namespace w581521.w438664
open Matrix w581521.w380013 Filter Topology
open w692049 (w793557 v080436 Eqv w277309 w042895 v166931 v558972)

def w169058 (φ : ℂ → ℂ) (S : PowerSeries ℂ) : Prop :=
  AnalyticAt ℂ φ 0 ∧ ∀ n, PowerSeries.coeff n S = iteratedDeriv n φ 0 / n.factorial
section
variable {D : w063846} (s : w681938)
abbrev w196953 (D : w063846) := Matrix (Fin s.s.N) (Fin D.n) ℂ
def v071449 (E : w196953 s D) (Z : w295602 s.s.N ℂ) (x : w295602 D.n ℝ) : Prop := x ∈ D.X ∧ w933418.Frame s.s x (ex s.H (-Z) * E)
def w433119 (E : w196953 s D) (Z : w295602 s.s.N ℂ) (w : ℂ → w295602 D.n ℝ) : Prop := ad s.H.L ℂ Z ^ 3 = 0 ∧ ∀ᶠ z in 𝓝 (0 : ℂ), v071449 s E (z • Z) (w z)
def w559729 (Λ : w476069.v574918 s.l) (E : w196953 s D) : Set (w295602 D.n ℝ) := {x | ∃ Z, w135607 s.H s.μ Λ Z ∧ v071449 s E Z x}
def w141995 (Λ : w476069.v574918 s.l) (E : w196953 s D) (S : Set (w295602 D.n ℝ)) : Prop :=
  ∀ Z w, w135607 s.H s.μ Λ Z → w433119 s E Z w → ∀ᶠ z in 𝓝 (0 : ℂ), w z ∈ S
def w778375 (Λ : w476069.v574918 s.l) : Set (w295602 s.s.N ℂ) := {a | ∀ i, a i ≠ 0 → s.H.wt i ∈ Λ}
def w242892 (U : w508236 D.n) (t : w295602 D.n ℤ) (y : w295602 D.n ℝ) (Λ : w476069.v574918 s.l) (E : w196953 s D) : Prop :=
  v893965 D U t y ∧ v071449 s E 0 y ∧ E.mulVec '' w341874 D U t y = w778375 s Λ
def v231836 (Λ : w476069.v574918 s.l) : ℕ := Nat.card {i // s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ}
end
def w142417 (Q : ∀ (D : w063846) (s : w681938), w196953 s D → w295602 D.n ℝ → Prop) : Prop := ∀ D s E y, v071449 s E 0 y → Q D s E y
def w314186 : Prop := w142417 fun D s E y => (∀ x, v071449 s E 0 x → x = y) ∧ (∀ q, Lie.v298013 s.H.L q → w925180 s.H s.μ q → v071449 s (q * E) 0 y) ∧
  (∀ E', v071449 s E' 0 y → ∃ q, Lie.v298013 s.H.L q ∧ w925180 s.H s.μ q ∧ E' = q * E) ∧
  (∀ d α E', w933418.w940399 D D d α → E' * w933418.v083616 α = E → v071449 s E' 0 (w933418.v159054 α y)) ∧ ∀ Z, ad s.H.L ℂ Z ^ 3 = 0 → (∃ w, w433119 s E Z w) ∧
    ∀ w, w433119 s E Z w → AnalyticAt ℂ (fun z => D.co D.y₀ (w z)) 0 ∧ (fun z => w z - y) =O[𝓝 0] fun z => z
def w031924 : Prop := w142417 fun D s E _ => ∀ V y₁, D.w496948 V y₁ → ∃ T : Set (MvPolynomial (Fin s.s.N) ℂ), ∀ Z x,
  w135607 s.H s.μ ⊤ Z → v071449 s E Z x → (x ∈ D.v460018 V y₁ ↔ ∀ P ∈ T, MvPolynomial.eval Z P = 0)
def w972990 : Prop := w142417 fun D s E _ => ∀ Λ M U y₀, D.w496948 U y₀ → w141995 s Λ E (w059429 (D.w499190 M) (D.v460018 U y₀)) →
  ∃ γ ∈ D.w499190 M, w559729 s Λ E ⊆ v089970 γ '' D.v460018 U y₀
def w472668 : Prop := w142417 fun _ s E _ => ∀ Λ, ∀ q ∈ w476069.G s.H Λ ⊤, w925180 s.H s.μ q → w141995 s Λ (q * E) (w559729 s Λ E)
def w988332 : Prop := ∀ (D : w063846) s U t y Λ (E : w196953 s D), w242892 s U t y Λ E → w559729 s Λ E ⊆ D.v460018 U y ∧ v231836 s Λ = D.w457948 U y ∧
  ∀ᶠ x in 𝓝[D.v460018 U y] y, x ∈ w559729 s Λ E

variable {D : w063846} {C : D.v410370} {p : ℕ}
def v115716 (C : D.v410370) (v : w793557 p) (κ : ℕ) (f : w295602 D.n ℝ → ℂ) (y : w295602 D.n ℝ) : ℝ := v.ν (f y) / v558972 C v y ^ κ
def w357067 (D : w063846) {p : ℕ} (j M : ℕ) (k : w427199 D.n (w119390 p)) : Set (w427199 D.n ℚ) := {α | w933418.w940399 D D (p ^ j) α ∧ w929197 M (w342685 p α) k}
def w195365 : Prop := ∀ (D : w063846) (C : D.v410370) p (v : w793557 p) k M, v568754.w654877 D 3 (C.θ 3) k → 0 < M → 3 ∣ M →
  (∀ κ f, (w042895 C v M κ f → D.w387038 M (k * κ) f) ∧ (D.w387038 M (k * κ) f → ∃ a : ℂ, a ≠ 0 ∧ w042895 C v M κ (a • f))) ∧
  (∀ y ∈ D.X, ∃ (κ : ℕ) (g : w295602 D.n ℝ → ℂ), g y ≠ 0 ∧ ∀ a, w042895 C v M κ fun x => g x * C.θ M x a) ∧
  (∀ S, w234091.w056596 D M S → ∀ y ∈ D.X, y ∉ S → ∃ κ f, w042895 C v M κ f ∧ f y ≠ 0 ∧ ∀ x ∈ S, f x = 0) ∧
  ∀ (w : w933418.v921748 p) κ f i, (∀ x, x ∈ w.V ↔ v.ν x ≤ 1) → w042895 C v M κ f → w933418.w488775 w C M i fun x => f x / C.θ 3 x i ^ κ
def w007593 : Prop := ∀ (D : w063846) (C : D.v410370) k M κ f i, Top.w976102 D → v568754.w654877 D 3 (C.θ 3) k → 0 < M → 3 ∣ M → D.w387038 M (k * κ) f →
  ∀ y ∈ D.X, C.θ 3 y i ≠ 0 → ∃ (n : ℕ) (g : Bool → w295602 D.n ℝ → ℂ), (∀ x ∈ D.X, f x * C.θ 3 x i ^ n = g true x - g false x) ∧
    ∀ b, D.w387038 M (k * (κ + n)) (g b) ∧ ∃ P : Polynomial (MvPolynomial (Fin (C.r 3)) ℂ),
      (∀ x ∈ D.X, C.θ 3 x i ≠ 0 → P.eval₂ (MvPolynomial.eval (w810138.F.v343061 (C.θ 3) i x)) (g b x / C.θ 3 x i ^ (κ + n)) = 0) ∧
      P.derivative.eval₂ (MvPolynomial.eval (w810138.F.v343061 (C.θ 3) i y)) (g b y / C.θ 3 y i ^ (κ + n)) ≠ 0
def w024336 : Prop := ∀ (D : w063846) (d M : ℕ), 0 < M → (∃ T : Finset (w427199 D.n ℚ), ∀ α, w933418.w940399 D D d α → ∃ β ∈ T, ∃ γ ∈ D.w499190 M,
    α = w430843 γ * β) ∧ ∀ (p j : ℕ) (k : w427199 D.n (w119390 p)), M.Coprime p → ∃ T : Finset (w427199 D.n ℚ), T.card ≤ p ^ (2 * j * D.n ^ 2) ∧
    ↑T ⊆ w357067 D j M k ∧ ∀ α ∈ w357067 D j M k, ∃! β, β ∈ T ∧ ∃ γ ∈ D.w499190 M, α = w430843 γ * β
def w956105 : Prop := ∀ (D : w063846) (C : D.v410370) (p : ℕ) [Fact p.Prime] (v : w793557 p) j a M κ f (k : w427199 D.n (w119390 p)), v080436 p M → w448691 C v j a →
  w042895 C v M κ f → (w357067 D j M k).Nonempty →
  ∃ (n : ℕ) (Ψ : w295602 D.n ℝ → ℂ), 0 < n ∧ n ≤ p ^ (2 * j * D.n ^ 2) ∧ w042895 C v M (n * κ) Ψ ∧ ∀ y ∈ D.X,
    (∀ β ∈ w357067 D j M k, v115716 C v (n * κ) Ψ y ≤ v115716 C v κ f (w933418.v159054 β y) ∧ ∀ m, v166931 D f (w933418.v159054 β y) m → v166931 D Ψ y m) ∧
    ∃ β ∈ w357067 D j M k, v115716 C v κ f (w933418.v159054 β y) ^ n ≤ p ^ ((a + 1) * κ * n) * v115716 C v (n * κ) Ψ y
def w979626 : Prop := w195365 → w024336 → w510760

def w897359 (s : w681938) {m : ℕ} {R A : Type} [CommRing R] [CommRing A] (t : Fin m → R) (B : Fin m → w295602 s.s.N R)
    (ψ : R →+* PowerSeries A) (Z : w295602 s.s.N A) : Prop := ∃ Y : w427199 s.s.N (PowerSeries A),
  Y.map PowerSeries.constantCoeff = 1 ∧ w925180 s.H s.μ (Y * ex s.H fun i => .X * .C (Z i)) ∧
    Y.map PowerSeries.derivativeFun = ad s.H.L _ (∑ j, (ψ (t j)).derivativeFun • fun c => ψ (B j c)) * Y
def w940771 : Prop := ∀ (D : w063846) (C : D.v410370) (s : w681938) K N (g : w933418.w132440 C s.s K N) (ψ ψ' : g.R →+* PowerSeries ℂ) Z,
  (∀ r, (ψ r).constantCoeff = (ψ' r).constantCoeff) → (∀ a, ψ (g.o a) = ψ' (g.o a)) → w897359 s g.t g.A ψ Z → w897359 s g.t g.A ψ' Z → ψ = ψ'
def w605767 : Prop := ∀ (D : w063846) (C : D.v410370) (s : w681938) K N (g : w933418.w132440 C s.s K N) x y E Z w, g.w662836 x y E → w433119 s E Z w →
  ∃ ψ : g.R →+* PowerSeries ℂ, (∀ r, (ψ r).constantCoeff = x r) ∧ (∀ a, ψ (g.o a) = .C (x (g.o a))) ∧ w897359 s g.t g.A ψ Z ∧
    ∀ j, w169058 (fun z => w810138.F.v343061 (C.θ 3) g.i (w z) j) (ψ (g.f j))
def w651126 : Prop := w225957 fun {p} e _ => ∀ (R : Type) [CommRing R] (a : w151962 e.s.N e.s.m R) (x : R →+* e.w.V) (Z : w295602 e.s.N e.w.V),
  a.v364617 p e.H e.μ ⊤ → ad e.H.L _ Z ^ 3 = 0 → ∃ ψ : R →+* PowerSeries e.w.V, PowerSeries.constantCoeff.comp ψ = x ∧
    (∀ c, (∀ i, a.d i c = 0) → ψ c = .C (x c)) ∧ w897359 e.tow681938 a.t a.A ψ ((p : e.w.V) • Z) ∧
    ∀ ev : PowerSeries e.w.V →ₐ[e.w.V] e.w.V, ∃ Y, w568236 e.H a (Ideal.span {(p : e.w.V)}) x (ev.toRingHom.comp ψ) Y ∧
      w925180 e.H e.μ (Y * ex e.H ((ev .X * p) • Z))
def w108165 : Prop := ∀ p (e : Loc p) (m : ℕ), (∀ τ : Fin m → e.w.V, (∀ i, e.v.ν (τ i).1 < 1) →
    ∃! ev : MvPowerSeries (Fin m) e.w.V →ₐ[e.w.V] e.w.V, ∀ i, ev (.X i) = τ i) ∧
  (∀ w123069 : MvPowerSeries (Fin m) e.W →+* e.w.V, (∀ x, w123069 (.C x) = e.ι x) →
    ∃ ev : MvPowerSeries (Fin m) e.w.V →ₐ[e.w.V] e.w.V, ev.toRingHom.comp (MvPowerSeries.map e.ι) = w123069) ∧
  ∀ (G : MvPowerSeries (Fin m) e.w.V) (ev w521630 : MvPowerSeries (Fin m) e.w.V →ₐ[e.w.V] e.w.V) (A ρ : ℝ) (B : ℕ), 0 < B →
    (p : ℝ)⁻¹ ^ B ≤ ρ → ρ < 1 → (∀ i, e.v.ν (w521630 (.X i) - ev (.X i)).1 ≤ ρ) → (∀ w992071 : _ →ₐ[e.w.V] e.w.V,
      (∀ i, e.v.ν (w992071 (.X i) - ev (.X i)).1 ≤ (p : ℝ)⁻¹ ^ B) → e.v.ν (w992071 G).1 ≤ p ^ (-A)) → e.v.ν (w521630 G).1 ≤ ρ ^ (A / B)

variable [Fact p.Prime] {e : w579524 D C p}
def w765278 (M : ℕ) (k : w427199 D.n (w119390 p)) (P : w300491 e) (y : w295602 D.n ℝ) (E : w387038 e) : Prop :=
  k ∈ w784683 D p 3 ∧ ∃ a ∈ w784683 D p M, w380013.Eq P ⟨y, a * k, E⟩
def w925012 (P : w300491 e) (h : w427199 e.s.N ℂ) : Prop := IsUnit h ∧ ∃ c x, ∃ k : w427199 e.s.N e.w.V, Lie.v298013 e.H.L k ∧ w925180 e.H e.μ k ∧
  w588642 P c x (h * k.map e.w.V.subtype)
def v010796 (P : w300491 e) (h : w427199 e.s.N ℂ) (Z : w295602 e.s.N ℂ) (Q : w300491 e) : Prop := w625294 P Q ∧ v071449 e.tow681938 (h⁻¹ * Q.E) Z Q.y
variable (e) in
def w943200 (B : ℕ) (Z : w295602 e.s.N ℂ) : Prop := ad e.H.L ℂ Z ^ 3 = 0 ∧ ∀ i, e.v.ν (Z i) ≤ (p : ℝ)⁻¹ ^ B
def w184742 : Prop := w632955 fun {D _ p _} e _ => (∀ P : w300491 e, P.v364617 → ∃ k y E, ∀ M, w765278 M k P y E) ∧
  (∀ M k (P : w300491 e) y E, v080436 p M → w765278 M k P y E →
    (∀ y' E', w765278 M k P y' E' ↔ ∃ γ ∈ D.w499190 M, y' = v089970 γ y ∧ E' * w933418.v083616 (w430843 γ) = E) ∧
    (∀ Q, v035323 P Q → Q.v364617 → ∃ y' E', w765278 M k Q y' E') ∧ ∀ j Q k' y' E', w737117 (p ^ j) P Q → w765278 M k' Q y' E' →
      ∃ α ∈ w357067 D j M (k' * k⁻¹), y' = w933418.v159054 α y ∧ E' * w933418.v083616 α = E) ∧
  ∀ (P : w300491 e) h, w925012 P h → (∀ M k y E, w765278 M k P y E → v071449 e.tow681938 (h⁻¹ * E) 0 y) ∧ ∀ Z, w943200 e 1 Z →
    (∃ Q, v010796 P h Z Q) ∧ ∀ Q, v010796 P h Z Q → w925012 Q (h * ex e.H Z) ∧ ∀ Q', v010796 P h Z Q' → w380013.Eq Q Q'
def w967127 : Prop := w632955 fun {_ C p _} e _ => ∀ M k (P : w300491 e) c h (σ : Type) [Finite σ] (F : c.R →+* MvPowerSeries σ e.w.V), v080436 p M →
  w588642 P c (MvPowerSeries.constantCoeff.comp F) h → ∀ i f₀, w933418.v209447 c i f₀ → ∀ κ f, w042895 C e.v M κ f →
    ∃ G : MvPowerSeries σ e.w.V, ∀ (ev : MvPowerSeries σ e.w.V →ₐ[e.w.V] e.w.V) Q h' y E, v035323 P Q →
      w588642 Q c (ev.toRingHom.comp F) h' → w765278 M k Q y E → w933418.w151962 e.w C i y ∧ f y / C.θ 3 y i ^ κ = (ev G).1
def w193504 : Prop := w632955 fun {_ C p _} e _ => ∀ M k (P : w300491 e) h y E Z w, v080436 p M → w925012 P h → w765278 M k P y E → w943200 e 1 Z →
  w433119 e.tow681938 (h⁻¹ * E) Z w → ∃ i, w933418.w151962 e.w C i y ∧ ∀ κ f, w042895 C e.v M κ f → ∃ S : PowerSeries e.w.V,
    w169058 (fun z => f (w z) / C.θ 3 (w z) i ^ κ) (S.map e.w.V.subtype) ∧ ∀ (ev : PowerSeries e.w.V →ₐ[e.w.V] e.w.V) Q y' E',
      v010796 P h ((ev .X).1 • Z) Q → w765278 M k Q y' E' → w933418.w151962 e.w C i y' ∧ f y' / C.θ 3 y' i ^ κ = (ev S).1
def w683553 : Prop := w380013.w883958 → w049651 → w183076 → w314186 → w195365 → w007593 → w940771 → w605767 → w651126 → w108165 → w184742 → w967127 → w193504
def w604659 : Prop := w632955 fun {_ _ p _} e _ => ∀ Λ (P : w300491 e) (Δ : v930162 Λ P), (w925012 P (e.C Δ.h) → ∃ ev, Δ.w662836 0 P ev (e.C Δ.h)) ∧
  ∀ ρ U ev g, Δ.w662836 ρ U ev g → w925012 U g ∧ ((p : ℝ)⁻¹ ≤ ρ → (∀ Z Q, w943200 e 1 Z → v010796 U g Z Q → Z ∈ w778375 e.tow681938 Λ →
    ∃ w521630 g', Δ.w662836 ρ Q w521630 g') ∧ ∀ (B : ℕ) (w521630 : _ →+* e.w.V), 0 < B → (∀ x, w521630 (.C x) = e.ι x) →
      (∀ i, e.v.ν (w521630 (.X i) - ev (.X i)).1 ≤ (p : ℝ)⁻¹ ^ B) → ∃ Z Q g', w135607 e.H e.μ Λ Z ∧ w943200 e B Z ∧ v010796 U g Z Q ∧ Δ.w662836 ρ Q w521630 g')
def w899552 : Prop := w632955 fun {D C p _} e _ => ∀ M k Λ (P : w300491 e) (Δ : v930162 Λ P) ρ U ev g y E U' w521630 g' y' E', v080436 p M → (p : ℝ)⁻¹ ≤ ρ →
  Δ.w662836 ρ U ev g → w765278 M k U y E → Δ.w662836 ρ U' w521630 g' → w765278 M k U' y' E' →
  (∀ S, w234091.w056596 D M S → w141995 e.tow681938 Λ (g⁻¹ * E) S → w141995 e.tow681938 Λ (g'⁻¹ * E') S) ∧ ∀ κ f, w042895 C e.v M κ f →
    (∀ m, v166931 D f y m → v115716 C e.v κ f y' ≤ ρ ^ m) ∧ ∀ (A : ℝ) (B : ℕ), 0 < B → (∀ Z Q x F, w135607 e.H e.μ Λ Z → w943200 e B Z →
      v010796 U g Z Q → w765278 M k Q x F → v115716 C e.v κ f x ≤ p ^ (-A)) → v115716 C e.v κ f y' ≤ ρ ^ (A / B)
def w291528 : Prop := w380013.w883958 → w314186 → w195365 → w108165 → w184742 → w967127 → w193504 → w604659 → w899552
def w236596 : Prop := w632955 fun {D _ p _} e _ => ∀ M k k' (U U' Q Q' : w300491 e) h h' y E y' E' d α Z x F x' F', v080436 p M → w925012 U h → w925012 U' h' →
  w765278 M k U y E → w765278 M k' U' y' E' → w933418.w940399 D D d α → y' = w933418.v159054 α y → E' * w933418.v083616 α = E → w943200 e 2 Z → w943200 e 2 ((h'⁻¹ * h) *ᵥ Z) →
  v010796 U h Z Q → v010796 U' h' ((h'⁻¹ * h) *ᵥ Z) Q' → w765278 M k Q x F → w765278 M k' Q' x' F' →
    ∃ γ ∈ D.w499190 M, ∃ γ' ∈ D.w499190 M, x' = v089970 γ' (w933418.v159054 α (v089970 γ x))
def w856973 : Prop := w314186 → w195365 → w108165 → w184742 → w193504 → w236596
def w896057 : Prop := w632955 fun {D C p _} e c => ∀ M k k' Λ (P P' : w300491 e) (Δ : v930162 Λ P) (Δ' : v930162 Λ P') (r j a : ℕ) A U U' A' w793167 w868515 w402747
  w217255 g₁ g₂ g₃ g₄ y E y' E', v080436 p M → 0 < r → w448691 C e.v j a → Δ.w662836 (p ^ (-1 / r : ℝ)) A w793167 g₁ → Δ.w662836 (p ^ (-1 / r : ℝ)) U w868515 g₂ →
  Δ'.w662836 (p ^ (-1 / r : ℝ)) U' w402747 g₃ → Δ'.w662836 (p ^ (-1 / r : ℝ)) A' w217255 g₄ → w737117 (p ^ j) U' U →
  (∀ i i', e.v.ν ((g₂⁻¹ * g₃) i i') ≤ p ^ j) → w765278 M k A y E → w765278 M k' A' y' E' → ∀ κ f m, w042895 C e.v M κ f → v166931 D f y m →
    ∃ β ∈ w357067 D j M (k * k'⁻¹), v115716 C e.v κ f (w933418.v159054 β y') ≤ p ^ (((a + 1) * κ : ℝ) - m / (r ^ 2 * p ^ (c * (j + 1))))
def w638078 : Prop := w380013.w883958 → w314186 → w956105 → w184742 → w604659 → w899552 → w236596 → w896057
def w694080 : Prop := ∀ (D : w063846) (p : ℕ) [Fact p.Prime] U t y j z, ∀ k ∈ w784683 D p 3, 3 < p → v893965 D U t y →
  (∀ M, v080436 p M → ∃ x ∈ D.v460018 U y, ∃ β ∈ w357067 D j M k, z = w933418.v159054 β x) →
  ∃ x ∈ D.v460018 U y, ∃ (w : ℕ → w473129 D.n), ∃ β₀ ∈ w357067 D j 3 k, z = w933418.v159054 β₀ x ∧ w977758 (fun M => (w M).1) (k⁻¹ * w342685 p β₀) ∧
    ∀ M, v080436 p M → (w M ∈ D.w499190 3 ∧ (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, w277309 (w M).1 *ᵥ a ∈ U) ∧
      ∃ β ∈ w357067 D j M k, z = w933418.v159054 β (v089970 (w M) x)
def w357193 : Prop := w380013.w883958 → w771909 → w049651 → w314186 → w972990 → w472668 → w988332 → w956105 → w184742 → w604659 → w899552 → w896057 → w694080 → w453838

end w581521.w438664
