import P.M94191

set_option autoImplicit false
noncomputable section
namespace w581521.w704916
open Matrix MvPolynomial Filter Topology Complex
open w397618 (w534253 w057085 Is w340002)
open w933418 (v088177 Frame v083616)
open w240050 (w151962 w608761)

structure w018474 {D : w063846} (K : w151962 D) where
  M : Type
  [w397363 : Field M]
  [alg : Algebra ℂ M]
  O : w295602 D.n ℝ → Subalgebra ℂ M
  val : w295602 D.n ℝ → M → ℂ
  ξ : w295602 D.n ℂ →ₗ[ℂ] Derivation ℂ M M
  v : Fin K.N → M
  w059037 : ∀ x z a, ξ x (ξ z a) - ξ z (ξ x a) = -ξ (ad D.L ℂ x *ᵥ z) a
  ch : ∀ x a, ξ x a = ∑ p, ξ x (v p) * ξ (K.Bᵀ p) a
  w139685 : ∀ x, let Z := ad D.L M (K.B.map (algebraMap ℂ M) *ᵥ v)
    (fun p => ξ x (v p)) = K.A.map (algebraMap ℂ M) *ᵥ ((1 - Z + (2 : M)⁻¹ • Z ^ 2) *ᵥ (algebraMap ℂ M ∘ x))
  hom : ∀ y ∈ D.X, (∃ ε : O y →ₐ[ℂ] ℂ, ∀ a, ε a = val y a) ∧ (∀ p, v p ∈ O y ∧ val y (v p) = K.cd y p) ∧
    (∀ a, ∃ b ∈ O y, b ≠ 0 ∧ b * a ∈ O y) ∧ ∀ a ∈ O y, (val y a ≠ 0 → a⁻¹ ∈ O y) ∧ (∀ x, ξ x a ∈ O y) ∧
      (∀ᶠ x in 𝓝[D.X] y, a ∈ O x) ∧ w608761 D (val · a) y ∧ ((val · a) =ᶠ[𝓝[D.X] y] 0 → a = 0) ∧
      ∀ w, fderiv ℂ (fun u => val (K.pt u) a) (K.cd y) w = val y (ξ (K.B *ᵥ w) a)
  pull : ∀ g, w964983.w379299 D g → ∃ π : M ≃ₐ[ℂ] M, ∀ a, (∀ x, ξ x (π a) = π (ξ (g.map ofReal *ᵥ x) a)) ∧
    ∀ y ∈ D.X, (π a ∈ O y ↔ a ∈ O (g *ᵥ y)) ∧ (π a ∈ O y → val y (π a) = val (g *ᵥ y) a)
  w972899 : ∀ f ∈ D.w414667, ∀ g ∈ D.w414667, ∃ a, ∀ y ∈ D.X, g y ≠ 0 → a ∈ O y ∧ val y a * g y = f y
  w676138 : ∀ N k, 0 < N → 3 ∣ N → 0 < k → ∀ y ∈ D.X, ∀ a ∈ O y,
    (∀ γ ∈ D.w499190 N, ∀ x ∈ D.X, a ∈ O x → a ∈ O (v089970 γ x) → val (v089970 γ x) a = val x a) → ∃ j f g, D.w387038 N (k * j) f ∧
      D.w387038 N (k * j) g ∧ g y ≠ 0 ∧ ∀ x ∈ D.X, a ∈ O x → val x a * g x = f x
attribute [instance] w018474.w397363 w018474.alg
def w176945 (D : w063846) (x : w295602 D.n ℂ) : Prop := ∀ y ∈ D.X, D.w046811 y *ᵥ x = 0
section
variable {D : w063846} {K : w151962 D} (μ : w018474 K) {n N : ℕ}
def w018474.w209100 (g : w427199 D.n ℚ) (π : μ.M ≃ₐ[ℂ] μ.M) : Prop := ∀ a, (∀ x, μ.ξ x (π a) = π (μ.ξ (v083616 g *ᵥ x) a)) ∧
  ∀ y ∈ D.X, (π a ∈ μ.O y ↔ a ∈ μ.O (w343542 g *ᵥ y)) ∧ (π a ∈ μ.O y → μ.val y (π a) = μ.val (w343542 g *ᵥ y) a)
variable (n) in
structure v405338 where
  t : Fin n → μ.M
  δ : Fin n → Derivation ℂ μ.M μ.M
  dt : ∀ i j, δ i (t j) = if i = j then 1 else 0
  ch : ∀ x a, μ.ξ x a = ∑ b, μ.ξ x (t b) * δ b a
  sp : ∀ b a, δ b a = ∑ p, δ b (μ.v p) * μ.ξ (K.Bᵀ p) a
variable {μ} (c : v405338 μ n)
def v405338.w799124 (y : w295602 D.n ℝ) : Prop := y ∈ D.X ∧ ∀ b, c.t b ∈ μ.O y ∧ ∀ a ∈ μ.O y, c.δ b a ∈ μ.O y
def v405338.row (w : List (Fin n)) (b : Fin n) : w295602 D.n μ.M := fun k => w.foldr (c.δ · ·) (μ.ξ (Pi.single k 1) (c.t b))
def v405338.w933120 (y : w295602 D.n ℝ) (k : ℕ) (x : w295602 D.n ℂ) : Prop := ∀ w b, w.length ≤ k → (μ.val y ∘ c.row w b) ⬝ᵥ x = 0
structure Real {A : Type} [CommRing A] (P : w544874 A N n) (φ : A →+* μ.M) (𝓔 : Matrix (Fin N) (Fin D.n) μ.M) : Prop where
  co : ∀ b, φ (P.t b) = c.t b ∧ (∀ a, φ (P.d b a) = c.δ b (φ a)) ∧ (φ ∘ P.l b) ᵥ* 𝓔 = c.row [] b ∧
    𝓔.map (c.δ b) = (P.Γ b).map φ * 𝓔
  lie : 𝓔.rank = N ∧ ∀ x, 𝓔 * ad D.L μ.M x = P.ad φ (𝓔 *ᵥ x) * 𝓔
def w257410 {A : Type} [CommRing A] (τ : MvPolynomial (Fin N) ℤ → MvPolynomial (Fin N) A) (φ : A →+* μ.M)
    (𝓔 : Matrix (Fin N) (Fin D.n) μ.M) (𝒬 : Finset (MvPolynomial (Fin N) ℤ)) (E₀ : Matrix (Fin N) (Fin D.n) ℂ) : Prop :=
  ∀ Q ∈ 𝒬, w582664 φ 𝓔 (τ Q) = w582664 (Int.castRingHom μ.M) (E₀.map (algebraMap ℂ μ.M)) Q
variable (μ) {T : w534253} (o : w057085 T D) (m : T.w558391)
structure w758121 (ψ : T.F →+* μ.M) : Prop where
  val : ∀ x a z, Val ⊥ x a z ↔ ψ a ∈ μ.O (o.pr x) ∧ μ.val (o.pr x) (ψ a) = z
  w231040 : ∀ (ι : Type) [Fintype ι] (z : ι → ℂ) (a : ι → T.F), LinearIndependent w340002 z → ∑ i, z i • ψ (a i) = 0 → a = 0
  pull : ∀ g π, w497977 g π → ∃ π', μ.w209100 (o.mat g) π' ∧ ∀ a, ψ (π a) = π' (ψ a)
  inv : ∀ x, ∀ a ∈ μ.O (o.pr x), (∀ γ ∈ m.Γ, ∀ π, μ.w209100 (o.mat γ) π → π a = a) →
    let S := Submodule.span ℂ (ψ '' {f | ∃ z, Val m.Γ x f z}); ∃ g ∈ S, μ.val (o.pr x) g ≠ 0 ∧ a * g ∈ S
  co : ∀ n (a : w688233 m n), ∃ c : v405338 μ n, (∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f)) ∧ ∀ x, a.w231743 x → c.w799124 (o.pr x)
  cm : ∀ x, D.w296332 (o.pr x) → w851393 x
  w499190 : ∀ γ ∈ m.Γ, ∃ β ∈ D.w499190 3, o.mat γ = w430843 β
end
def w439279 (D : w063846) (s : v088177) (E₀ : Matrix (Fin s.N) (Fin D.n) ℂ) : Prop :=
  s.m = w293545 D.L D.y₀ ∧ Frame s D.y₀ E₀ ∧ E₀ * (-I • D.w046811 D.y₀) = w454723 s ℂ * E₀
def w944105 (Q : ∀ {D : w063846} {K : w151962 D} (μ : w018474 K) {n : ℕ}, v405338 μ n → Prop) : Prop := ∀ D K μ n c, @Q D K μ n c
def w095298 (Q : ∀ {T : w534253} {D : w063846} (_ : w057085 T D) (m : T.w558391) {K : w151962 D} (μ : w018474 K) (_ : T.F →+* μ.M) {n : ℕ} (_ : w688233 m n),
    v405338 μ n → T.X → Subring T.F → Prop) : Prop := ∀ T D o m K μ ψ n (a : w688233 m n) (c : v405338 μ n) x L, w758121 μ o m ψ →
  (∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f)) → (∀ x, a.w231743 x → c.w799124 (o.pr x)) → a.w231743 x →
    (∀ f, f ∈ L ↔ ∃ z, Val m.Γ x f z) → @Q T D o m K μ ψ n a c x L

def w156622 : Prop := ∀ (D : w063846) (K : w151962 D), Nonempty (w018474 K)
def w510712 : Prop := w817750 fun {_ D} o m => ∀ (K : w151962 D) (μ : w018474 K), ∃ ψ, w758121 μ o m ψ
def w864606 : Prop := ∀ (D : w063846) x, (∀ y ∈ D.X, D.pm y *ᵥ x = 0) ∨ (∀ y ∈ D.X, D.v132842 y *ᵥ x = 0) → w176945 D x
def w108477 : Prop := w944105 fun {_ _} μ {n} c => (∀ i j a, c.δ i (c.δ j a) = c.δ j (c.δ i a)) ∧ ∀ n' (c' : v405338 μ n') (B : Subring μ.M),
  (∀ i, (∀ a ∈ B, c.δ i a ∈ B) ∧ ∀ j, c.δ i (c'.t j) ∈ B ∧ c'.δ j (c.t i) ∈ B) → ∀ k (w : Fin k → Fin n') b,
    c'.row (List.ofFn w) b - ∑ u : Fin k → Fin n, ∑ a, ((∏ j, c'.δ (w j) (c.t (u j))) * c.δ a (c'.t b)) • c.row (List.ofFn u) a ∈
      Submodule.span B {r | ∃ u a, u.length < k ∧ r = c.row u a}
def w078078 : Prop := w944105 fun {D _} μ {_} c => (∀ x, w176945 D x → ∀ w b, c.row w b ⬝ᵥ (algebraMap ℂ μ.M ∘ x) = 0) ∧ ∀ y, c.w799124 y →
  (∀ x, (c.w933120 y 0 x ↔ D.pm y *ᵥ x = 0) ∧ (c.w933120 y 1 x ↔ w176945 D (x - D.v132842 y *ᵥ x)) ∧ (c.w933120 y 2 x ↔ w176945 D x)) ∧
    ∀ i b, (μ.val y ∘ c.row [i] b) ⬝ᵥ v337716 y = if i = b then -I else 0
def w634307 : Prop := w944105 fun {D _} μ {n} c => ∀ y (B : Subring μ.M), D.w296332 y → c.w799124 y →
  (∀ a ∈ B, a ∈ μ.O y ∧ IsAlgebraic ℚ (μ.val y a) ∧ (μ.val y a ≠ 0 → a⁻¹ ∈ B) ∧ ∀ i, c.δ i a ∈ B) →
  (∀ α, D.v463352 D α → w343542 α *ᵥ y = y → ∃ π, μ.w209100 α π ∧ ∀ b, π (c.t b) ∈ B) → ∃ (Ξ : Matrix (Fin D.n) (Fin n) ℂ)
    (G : Matrix (Fin n) (Fin D.n) ℂ), Ξ * G = D.pm y ∧ ∀ w b a, IsAlgebraic ℚ (((μ.val y ∘ c.row w b) ᵥ* Ξ) a)
def w221513 : Prop := ∀ (D : w063846) (K : w151962 D) (μ : w018474 K) (r : w295602 D.n μ.M), (∀ x, w176945 D x → r ⬝ᵥ (algebraMap ℂ μ.M ∘ x) = 0) →
  ∀ y ∈ D.X, (∀ k, r k ∈ μ.O y) → (∀ᶠ x in 𝓝[D.X] y, D.w296332 x → (μ.val x ∘ r) ᵥ* D.pm x = 0) → r = 0
def w275580 : Prop := w095298 fun {_ _} _ _ {_} _ ψ {n} _ c _ L => ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (z : ι → ℂ) (f : ι → κ → L)
  (w : κ → List (Fin n)) (b : κ → Fin n), LinearIndependent w340002 z → ∑ i, z i • ∑ j, ψ (f i j) • c.row (w j) (b j) = 0 →
    ∀ i, ∑ j, ψ (f i j) • c.row (w j) (b j) = 0
def w228005 : Prop := w095298 fun {_ D} o _ {_} μ ψ {n} _ c x L => ∀ s E₀, w439279 D s E₀ → ∃ (w : Fin s.N → List (Fin n)) (b : Fin s.N → Fin n)
  (r : List (Fin n) → Fin n → w295602 s.N L), ((of fun i => c.row (w i) (b i)).map (μ.val (o.pr x))).rank = s.N ∧ ∀ u a,
    c.row u a = (fun i => ψ (r u a i)) ᵥ* (of fun i => c.row (w i) (b i)) ∧ ∀ i, u.length < (w i).length → r u a i = 0
def w802107 : Prop := w095298 fun {_ D} _ _ {_} _ ψ {n} a c _ L => ∀ s E₀, w439279 D s E₀ → ∃ (P : w544874 L s.N n), ∃ 𝓔,
  P.v364617 ∧ a.v753664 P ∧ Real c P (ψ.comp L.subtype) 𝓔
def w462100 : Prop := ∀ D : w063846, ∃ (s : v088177) (l : ℕ) (H : w692049.w555103 s.N l), ∃ ν 𝒬 E₀, w681938 s H ν 𝒬 ∧ w439279 D s E₀
def w159674 (Q : ∀ (D : w063846) (s : v088177) {l : ℕ}, w692049.w555103 s.N l → Finset (MvPolynomial (Fin s.N) ℤ) → Matrix (Fin s.N) (Fin D.n) ℂ → Prop) :
    Prop := ∀ D s l H ν 𝒬 E₀, w681938 s H ν 𝒬 → w439279 D s E₀ → @Q D s l H 𝒬 E₀
def w260610 : Prop := w159674 fun D _ {_} _ 𝒬 E₀ => ∀ γ ∈ D.w499190 3, ∀ Q ∈ 𝒬,
  w582664 (Int.castRingHom ℂ) (E₀ * w964983.v930430 D γ) Q = w582664 (Int.castRingHom ℂ) E₀ Q
def w640954 : Prop := w159674 fun D s {_} H 𝒬 E₀ => ∀ (K : w151962 D) (μ : w018474 K) (c : v405338 μ s.m) (A : Type) [CommRing A] (P : w544874 A s.N s.m) φ 𝓔 y
  (ε : A →+* ℂ), P.v364617 → Real c P φ 𝓔 → c.w799124 y → (∀ a, φ a ∈ μ.O y ∧ μ.val y (φ a) = ε a) → (∀ i k, 𝓔 i k ∈ μ.O y) ∧
    (∃ g, ∃ k ∈ w476069.G H ⊤ (⊤ : Subring ℂ), w452882 P ε g ∧ g * 𝓔.map (μ.val y) = k * E₀) ∧ ∀ g, w452882 P ε g →
      Frame s y (g * 𝓔.map (μ.val y)) ∧ (w257410 P.τ φ 𝓔 𝒬 E₀ →
        (v463352 P 𝒬 ε g ↔ ∃ k ∈ w476069.G H ⊤ (⊤ : Subring ℂ), g * 𝓔.map (μ.val y) = k * E₀))
def w589770 : Prop := w159674 fun D s {_} _ 𝒬 E₀ => ∀ T (o : w057085 T D) m (K : w151962 D) (μ : w018474 K) ψ (a : w688233 m s.m) (c : v405338 μ s.m) x
  (L : Subring T.F) (P : w544874 L s.N s.m) 𝓔, w758121 μ o m ψ → (∀ x, a.w231743 x → c.w799124 (o.pr x)) → a.w231743 x →
    (∀ f, f ∈ L ↔ ∃ z, Val m.Γ x f z) → P.v364617 → Real c P (ψ.comp L.subtype) 𝓔 → ∃ τ, w257410 τ (ψ.comp L.subtype) 𝓔 𝒬 E₀
def w804156 : Prop := ∀ T D (o : w057085 T D) m (K : w151962 D) (μ : w018474 K) ψ N n (a a' : w688233 m n) (c c' : v405338 μ n) (A A' : Subring T.F)
  (P : w544874 A N n) (P' : w544874 A' N n) 𝓔 w680863 g π π', w758121 μ o m ψ → P.v364617 → P'.v364617 → a.v753664 P → a'.v753664 P' →
    (∀ b f, ψ (a.d b f) = c.δ b (ψ f) ∧ ψ (a'.d b f) = c'.δ b (ψ f)) → Real c P (ψ.comp A.subtype) 𝓔 →
    Real c' P' (ψ.comp A'.subtype) w680863 → w497977 g π → μ.w209100 (o.mat g) π' → (∀ f, ψ (π f) = π' (ψ f)) → ∃ e,
      P.v838904 A.subtype P' (π.comp A'.subtype) a.d e ∧ w680863.map π' * (v083616 (o.mat g)).map (algebraMap ℂ μ.M) = e.map ψ * 𝓔
def w803361 : Prop := w240050.w599659 → w234091.w538196 → w299484 → w370804 → w061410 → w026662 → w879531 → w188430 → w156622 → w510712 → w802107 → w462100 → w640954 → w589770 → w804156 → w151294

end w581521.w704916
