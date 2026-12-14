import P.M30652
import P.M99124
import P.M54230

set_option autoImplicit false
noncomputable section
namespace w581521.w704916
open Matrix MvPolynomial Filter Topology
open w397618 (w534253 w057085 Is w340002)
open w933418 (v088177 Frame w661946 w925180 v083616)

section
variable {A A' B : Type} [CommRing A] [CommRing A'] [CommRing B] {N N' n : ℕ}
def v654344 (c : Fin N → w427199 N A) (x : w295602 N A) : w427199 N A := ∑ i, x i • c i
def Lie (c : Fin N → w427199 N A) : Prop := (∀ i j k, c i k j = -c j k i) ∧ ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k
def w582664 (φ : A →+* B) (g : Matrix (Fin N) (Fin N') B) (Q : MvPolynomial (Fin N) A) : MvPolynomial (Fin N') B :=
  eval₂ (C.comp φ) (g.map C *ᵥ X) Q
variable (A N n) in
structure w544874 where
  t : Fin n → A
  d : Fin n → Derivation ℤ A A
  c : Fin N → w427199 N A
  h : w295602 N A
  Γ : Fin n → w427199 N A
  l : Matrix (Fin n) (Fin N) A
  τ : MvPolynomial (Fin N) ℤ → MvPolynomial (Fin N) A
namespace w544874
variable (P : w544874 A N n) (φ : A →+* B)
def ad (x : w295602 N B) : w427199 N B := v654344 (fun i => (P.c i).map φ) x
def w324956 (w : List (Fin n)) (b : Fin n) : w295602 N A := w.foldr (fun i r => P.d i ∘ r + r ᵥ* P.Γ i) (P.l b)
def v748064 (d : Derivation ℤ B B) : w427199 N B := ∑ j, d (φ (P.t j)) • (P.Γ j).map φ
def w686899 (d : Derivation ℤ B B) : Prop := ∀ a, d (φ a) = ∑ j, d (φ (P.t j)) * φ (P.d j a)
structure v364617 : Prop where
  dt : ∀ i j, P.d i (P.t j) = (if i = j then 1 else 0) ∧ ∀ a, P.d i (P.d j a) = P.d j (P.d i a)
  lie : Lie P.c
  w779923 : v654344 P.c P.h ^ 3 = v654344 P.c P.h ∧ P.l * v654344 P.c P.h = -P.l
  w107538 : ∀ i j, P.Γ i * P.c j - P.c j * P.Γ i = (P.c j).map (P.d i) + v654344 P.c ((P.Γ i)ᵀ j)
  w642268 : ∀ i j, (P.Γ j).map (P.d i) - (P.Γ i).map (P.d j) = P.Γ i * P.Γ j - P.Γ j * P.Γ i
  w076561 : ∀ i b, P.w324956 [i] b ⬝ᵥ P.h = if i = b then -1 else 0
  gen : Submodule.span A {r | ∃ w b, r = P.w324956 w b} = ⊤
structure v838904 (P' : w544874 A' N n) (φ' : A' →+* B) (D : Fin n → Derivation ℤ B B) (c : w427199 N B) : Prop where
  ext : ∀ i, (∀ a, D i (φ a) = φ (P.d i a)) ∧ P'.w686899 φ' (D i)
  lie : IsUnit c ∧ ∀ x, c * P.ad φ x = P'.ad φ' (c *ᵥ x) * c
  w392085 : P'.ad φ' (φ' ∘ P'.h) *ᵥ (c *ᵥ (φ ∘ P.h) - φ' ∘ P'.h) = c *ᵥ (φ ∘ P.h) - φ' ∘ P'.h
  flat : ∀ i, c.map (D i) + c * (P.Γ i).map φ = P'.v748064 φ' (D i) * c
  jac : P'.l.map φ' * c = (of fun b i => D i (φ' (P'.t b))) * P.l.map φ
def w938593 (𝒬 : Finset (MvPolynomial (Fin N) ℤ)) (P' : w544874 B N n) : Prop := P'.h = φ ∘ P.h ∧ P'.l = P.l.map φ ∧
  (∀ i, P'.c i = (P.c i).map φ) ∧ (∀ Q ∈ 𝒬, P'.τ Q = MvPolynomial.map φ (P.τ Q)) ∧
    ∀ i, P'.t i = φ (P.t i) ∧ P'.Γ i = (P.Γ i).map φ ∧ ∀ a, P'.d i (φ a) = φ (P.d i a)
end w544874
def w454723 (s : v088177) (B : Type) [CommRing B] : w427199 s.N B := diagonal fun a => ((s.w a : ℕ) : B) - 1
variable {s : v088177} (P : w544874 A s.N n) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) (φ : A →+* B) (g : w427199 s.N B)
def w452882 : Prop := IsUnit g ∧ (∀ x, g * P.ad φ x = ad s.L B (g *ᵥ x) * g) ∧ g * P.ad φ (φ ∘ P.h) = w454723 s B * g
def v463352 : Prop := w452882 P φ g ∧ ∀ Q ∈ 𝒬, w582664 (Int.castRingHom B) g Q = MvPolynomial.map φ (P.τ Q)
def w915899 (d : Derivation ℤ B B) (a : w295602 s.N B) : Prop := P.w686899 φ d ∧ g.map d + g * P.v748064 φ d = ad s.L B a * g
def w954829 : Prop := ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ p e : ℕ, p.Prime → ¬ p ∣ N₀ → 0 < e → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
  (x : A →+* k), (∀ a, x a ^ p ^ e = x a) → ∃ (R : Type) (_ : CommRing R) (ι : A →+* R) (g : w427199 s.N R) (y : R →+* k),
    ι.Etale ∧ v463352 P 𝒬 ι g ∧ y.comp ι = x ∧ ∀ r, y r ^ p ^ e = y r
end
def w265173 (s : v088177) (B : Type) [CommRing B] : Prop := IsUnit (2 : B) ∧ IsUnit (w825663 s.L B).det
def w335149 (Q : ∀ (s : v088177) {A B : Type} [CommRing A] [CommRing B], w544874 A s.N s.m → (A →+* B) → Prop) : Prop :=
  ∀ (s : v088177) (A B : Type) [CommRing A] [CommRing B] (P : w544874 A s.N s.m) (φ : A →+* B), P.v364617 → w265173 s B → Q s P φ
def w317263 : Prop := w335149 fun s {_ B} _ _ P φ => ∀ (I : Ideal B) (g : w427199 s.N B), I * I = ⊥ →
  w452882 P ((Ideal.Quotient.mk I).comp φ) (g.map (Ideal.Quotient.mk I)) → ∃ g', w452882 P φ g' ∧ ∀ i j, (g' - g) i j ∈ I
def w911734 : Prop := w335149 fun s {_ B} _ _ P φ => ∀ g, w452882 P φ g → (∀ d, P.w686899 φ d → ∃! a, w915899 P φ g d a) ∧
  (∀ d d' a a', w915899 P φ g d a → w915899 P φ g d' a' → (∀ b, d (d' b) = d' (d b)) → d ∘ a' - d' ∘ a = ad s.L B a *ᵥ a') ∧
  ∀ (d : Fin s.m → Derivation ℤ B B) (a : Fin s.m → w295602 s.N B), (∀ i, w915899 P φ g (d i) (a i)) →
    IsUnit (of fun i j => d i (φ (P.t j))).det → IsUnit (of fun i j => a i (s.low j).1).det
def w870865 : Prop := ∀ (s : v088177) (A A' B R : Type) [CommRing A] [CommRing A'] [CommRing B] [CommRing R] (P : w544874 A s.N s.m)
  (P' : w544874 A' s.N s.m) φ φ' D (c : w427199 s.N B) (β : B →+* R) g g', w265173 s R → P.v838904 φ P' φ' D c → w452882 P (β.comp φ) g →
    w452882 P' (β.comp φ') g' → w925180 (g' * c.map β * g⁻¹) ∧ w661946 s 1 (g' * c.map β * g⁻¹) ∧ ∀ d a a', w915899 P (β.comp φ) g d a →
      w915899 P' (β.comp φ') g' d a' → (∀ b, d (β b) = ∑ j, d (β (φ (P.t j))) * β (D j b)) →
        (g' * c.map β * g⁻¹).map d + g' * c.map β * g⁻¹ * ad s.L R a = ad s.L R a' * (g' * c.map β * g⁻¹)
def w299484 : Prop := ∀ (N n : ℕ) (A A' B : Type) [CommRing A] [CommRing A'] [CommRing B] (P : w544874 A N n) (P' : w544874 A' N n) φ φ' D
  (c : w427199 N B) (J : w427199 n B), P.v364617 → P'.v364617 → P.v838904 φ P' φ' D c → (of fun b i => D i (φ' (P'.t b))) * J = 1 →
    (∀ c', P.v838904 φ P' φ' D c' → c' = c) ∧ ∀ S : Subring B, φ.range ≤ S → φ'.range ≤ S → (∀ i, ∀ a ∈ S, D i a ∈ S) →
      (∀ i j, J i j ∈ S) → ∀ i j, c i j ∈ S ∧ c⁻¹ i j ∈ S
def w370804 : Prop := ∀ (N n : ℕ) (B : Type) [CommRing B] (P' : w544874 B N n) 𝒬, P'.v364617 → ∃ S : Finset B, ∀ (A : Type) [CommRing A]
  (φ : A →+* B), Function.Injective φ → (∀ a ∈ S, a ∈ φ.range) → (∀ i a, P'.d i (φ a) ∈ φ.range) → ∃ P : w544874 A N n, P.v364617 ∧ P.w938593 φ 𝒬 P'
def v601406 {N l : ℕ} (H : w692049.w555103 N l) (𝒬 : Finset (MvPolynomial (Fin N) ℤ)) : Prop := (∃ c, ∀ (k : Type) [Field k] [IsAlgClosed k],
    w476069.v364617 c (⊤ : Subring k) → ∀ g : w427199 N k, (g ∈ w476069.G H ⊤ ⊤ ↔ Lie.v298013 H.L g ∧
      ∀ Q ∈ 𝒬, w582664 (Int.castRingHom k) g Q = MvPolynomial.map (Int.castRingHom k) Q) ∧ ∀ μ, g ∈ w476069.G H (w476069.w095070 ⊤ μ) ⊤ ↔
        g ∈ w476069.G H ⊤ ⊤ ∧ ∀ i j, g i j ≠ 0 → H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ) ∧
  (∃ S : Finset (w427199 N ℚ), ∀ g, Lie.v298013 H.L g → ∃ δ ∈ S, ∃ k ∈ w476069.G H ⊤ ⊤, g = k * v083616 δ) ∧
  ∀ Z, ad H.L ℂ Z ^ 3 = 0 → Lie.w100606 H.L Z ∈ w476069.G H ⊤ ⊤
def w979363 : Prop := ∀ N l (H : w692049.w555103 N l), w476069.Std H → ∃ 𝒬, v601406 H 𝒬
structure w681938 (s : v088177) {l : ℕ} (H : w692049.w555103 s.N l) (μ : Fin l → ℤ) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) : Prop where
  w739279 : s.L = H.L ∧ w476069.Std H ∧ ∀ i, ((s.w i : ℕ) : ℤ) = 1 - H.wt i ⬝ᵥ μ
  inv : v601406 H 𝒬
def w558999 (Q : ∀ (s : v088177) {A : Type} [CommRing A], w544874 A s.N s.m → Finset (MvPolynomial (Fin s.N) ℤ) → Prop) : Prop :=
  ∀ (s : v088177) l (H : w692049.w555103 s.N l) μ 𝒬 (A : Type) [CommRing A] [IsDomain A] [CharZero A] [Algebra.FiniteType ℤ A]
    (P : w544874 A s.N s.m), w681938 s H μ 𝒬 → P.v364617 → (∀ ε : A →+* ℂ, ∃ g, v463352 P 𝒬 ε g) → Q s P 𝒬
def w931662 : Prop := ∀ (A R : Type) [CommRing A] [IsDomain A] [CommRing R] [Algebra A R], Algebra.Smooth A R → IsReduced R
def w804198 : Prop := w558999 fun s {A} _ P 𝒬 => ∃ (N₀ : ℕ) (R : Type) (_ : CommRing R) (ι : A →+* R) (g₀ : w427199 s.N R), 0 < N₀ ∧ ι.Smooth ∧
  v463352 P 𝒬 ι g₀ ∧ ∀ (k : Type) [Field k] (x : A →+* k), (N₀ : k) ≠ 0 → (IsAlgClosed k → ∃ g, v463352 P 𝒬 x g) ∧
    ∀ g, v463352 P 𝒬 x g → ∃! y : R →+* k, y.comp ι = x ∧ g₀.map y = g
def w504234 : Prop := ∀ (A R k : Type) [CommRing A] [CommRing R] [Field k] (ι : A →+* R) (y : R →+* k) (p e : ℕ) [CharP k p], p.Prime →
  0 < e → ι.Smooth → (∀ r, y r ^ p ^ e = y r) → ∃ (R' : Type) (_ : CommRing R') (ψ : R →+* R') (y' : R' →+* k),
    (ψ.comp ι).Etale ∧ y'.comp ψ = y ∧ ∀ r, y' r ^ p ^ e = y' r
def w061410 : Prop := w558999 fun _ {_} _ P 𝒬 => w954829 P 𝒬
def w336298 : Prop := w476069.w275654 → w804198 → w504234 → w061410
def w722134 : Prop := ∀ N (c : Fin N → w427199 N ℂ) h, Lie c → (of fun i j => (c i * c j).trace).det ≠ 0 → v654344 c h ^ 3 = v654344 c h →
  (∀ z, v654344 c z * v654344 c h = 0 → z = 0) → ∃ (l : ℕ) (H : w692049.w555103 N l) (μ : Fin l → ℤ) (g : w427199 N ℂ), w476069.Std H ∧ IsUnit g ∧
    (∀ x, g * v654344 c x = ad H.L ℂ (g *ᵥ x) * g) ∧ g * v654344 c h = (diagonal fun i => ((-(H.wt i ⬝ᵥ μ) : ℤ) : ℂ)) * g
def w316072 : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [StarAddMonoid E] [StarModule ℂ E] (n : ℕ)
  (ρ Q : E → Fin n → ℂ) v, AnalyticAt ℂ ρ v → Differentiable ℂ Q → (∀ᶠ u in 𝓝 v, ρ u ⬝ᵥ Q (star u) = 0) → ∀ u, ρ v ⬝ᵥ Q u = 0

section
variable {T : w534253} (m : T.w558391)
def Val (A : Subgroup T.G) (x : T.X) (a : T.F) (c : ℂ) : Prop := ∃ j, ∃ f ∈ T.v062926 A, ∃ g ∈ T.v062926 A, T.v593690 j f ∧ T.v593690 j g ∧
  T.ev x g ≠ 0 ∧ T.φ a * T.ι g = T.ι f ∧ c * T.ev x g = T.ev x f
def w497977 (g : T.G) (π : T.F →+* T.F) : Prop := ∀ a, T.φ (π a) = T.ext (T.ρ g⁻¹).toRingEquiv (T.φ a)
def w851393 (x : T.X) : Prop := ∀ a c, Val ⊥ x a c → IsAlgebraic ℚ c
structure w688233 (n : ℕ) where
  I : Fin (T.n + 1) → m.κ
  hn : n = T.n
  t : Fin n → T.F
  d : Fin n → Derivation ℤ T.F T.F
  ht : ∀ b, T.φ (t b) = T.ι (m.z (I (b.cast hn).succ)) / T.ι (m.z (I 0)) ∧ ∀ i, d i (t b) = if i = b then 1 else 0
structure v204123 (n : ℕ) extends w688233 m n where
  e : ℕ
  u : T.R
  cs : Finset w340002
  A : Subring T.F
  hu : T.v593690 e u ∧ ∃ c ∈ m.χ, ∃ u', u = m.z (I 0) * m.J I * m.v454453 c * u' ∧
    {u', m.J I} ⊆ (Subring.closure (algebraMap w340002 T.R '' cs ∪ Set.range m.z) : Set T.R)
  hA : A.map T.φ = .closure (insert (T.ι (m.z (I 0)) ^ e / T.ι u)
    ((fun q => T.ι (algebraMap w340002 T.R q)) '' cs ∪ Set.range fun i => T.ι (m.z i) / T.ι (m.z (I 0))))
  st : ∀ i, ∀ a ∈ A, d i a ∈ A
variable {m} {n : ℕ}
def w688233.w231743 (c : w688233 m n) (x : T.X) : Prop := T.ev x (m.z (c.I 0) * m.J c.I) ≠ 0
def w688233.v753664 (c : w688233 m n) {A : Subring T.F} {N : ℕ} (P : w544874 A N n) : Prop := ∀ b, P.t b = c.t b ∧ ∀ a, P.d b a = c.d b a
def v204123.w588642 (a : v204123 m n) (x : T.X) (ε : a.A →+* ℂ) : Prop := T.ev x a.u ≠ 0 ∧ ∀ f : a.A, Val m.Γ x f (ε f)
end
def w026662 : Prop := ∀ T : w534253, (∀ A x, ∃ (L : Subring T.F) (ε : L →+* ℂ), (∀ a c, Val A x a c ↔ ∃ h : a ∈ L, ε ⟨a, h⟩ = c) ∧
    ∀ a : L, ε a ≠ 0 → a.1⁻¹ ∈ L) ∧ (∀ g : T.G, ∃ π, w497977 g π ∧ ∀ x a c, Val ⊥ x (π a) c ↔ Val ⊥ (g • x) a c) ∧ ∀ (m : T.w558391) n,
  (n = T.n → ∀ x, ∃ c : w688233 m n, c.w231743 x) ∧ ∀ c : w688233 m n, (∀ (d : Derivation ℤ T.F T.F) a, d a = ∑ j, d (c.t j) * c.d j a) ∧
    ∀ x, c.w231743 x → ∀ i a z, Val m.Γ x a z → ∃ z', Val m.Γ x (c.d i a) z'
def w879531 : Prop := ∀ (T : w534253) (m : T.w558391) n (c : w688233 m n) x (S : Finset T.F), c.w231743 x → (∀ a ∈ S, ∃ z, Val m.Γ x a z) →
  ∃ a : v204123 m n, a.tow688233 = c ∧ T.ev x a.u ≠ 0 ∧ ∀ f ∈ S, f ∈ a.A
def w188430 : Prop := ∀ (T : w534253) (m : T.w558391) n, (∀ a : v204123 m n, Algebra.FiniteType ℤ a.A ∧ (∀ x, T.ev x a.u ≠ 0 → ∃ ε, a.w588642 x ε) ∧
    (a.u ≠ 0 → ∀ ε : a.A →+* ℂ, ∃ (σ : ℂ ≃+* ℂ) (x : T.X), a.w588642 x (σ.toRingHom.comp ε))) ∧
  ∀ u : T.X → T.R, (∀ x, u x ∈ T.v062926 m.Γ ∧ T.ev x (u x) ≠ 0) → ∃ (r : ℕ) (x : Fin r → T.X), ∀ c ∈ m.χ,
    ∃ (k : ℕ) (b : Fin r → T.R), (∀ j, b j ∈ T.v062926 m.Γ) ∧ m.v454453 c ^ k = ∑ j, b j * u (x j)

section
variable {T : w534253} {D : w063846} (o : w057085 T D) (m : T.w558391) {s : v088177} {l : ℕ} (H : w692049.w555103 s.N l)
  (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) (E₀ : Matrix (Fin s.N) (Fin D.n) ℂ)
structure v930451 extends v204123 m s.m where
  P : w544874 A s.N s.m
  ok : P.v364617 ∧ tow688233.v753664 P ∧ w954829 P 𝒬
  E : w295602 D.n ℝ → Matrix (Fin s.N) (Fin D.n) ℂ
  fr : ∀ x ε, tov204123.w588642 x ε → (∃ g, v463352 P 𝒬 ε g) ∧ (∀ g, w452882 P ε g → Frame s (o.pr x) (g * E (o.pr x)) ∧
      (v463352 P 𝒬 ε g → ∃ k ∈ w476069.G H ⊤ (⊤ : Subring ℂ), g * E (o.pr x) = k * E₀)) ∧
    (∀ γ ∈ m.Γ, E (o.pr (γ • x)) * v083616 (o.mat γ) = E (o.pr x)) ∧
    (w851393 x → ∀ a, w234091.w776185 D (o.pr x) a → ∀ i, IsAlgebraic ℚ ((E (o.pr x) *ᵥ v337716 (w729349 a)) i))
  w754461 : ∀ x w, T.ev x u ≠ 0 → D.w676963 w → w 0 = o.pr x → ∃ ε : ℂ → A →+* ℂ, ∀ᶠ z in 𝓝 (0 : ℂ), tov204123.w588642 (o.sec (w z)) (ε z) ∧
    (∀ a, HasDerivAt (ε · a) (∑ j, deriv (ε · (P.t j)) z * ε z (P.d j a)) z) ∧ ∀ i k, HasDerivAt (fun z => E (w z) i k)
      (((∑ j, deriv (ε · (P.t j)) z • (P.Γ j).map (ε z)) * E (w z)) i k) z
variable {o m H 𝒬 E₀}
def w940399 (a b : v930451 o m H 𝒬 E₀) : Prop := ∀ g π, w497977 g π → ∃ c, a.P.v838904 a.A.subtype b.P (π.comp b.A.subtype) a.d c ∧
  ∀ x, T.ev x a.u ≠ 0 → T.ev (g • x) b.u ≠ 0 → ∃ c₀ : w427199 s.N ℂ, (∀ i j, Val ⊥ x (c i j) (c₀ i j)) ∧
    b.E (o.pr (g • x)) * v083616 (o.mat g) = c₀ * a.E (o.pr x)
end
def w817750 (Q : ∀ {T : w534253} {D : w063846}, w057085 T D → T.w558391 → Prop) : Prop :=
  ∀ (T : w534253) (D : w063846) (o : w057085 T D) (C : D.v410370) m, Is o 1 C 3 m → Q o m
def w151294 : Prop := w817750 fun {T D} o m => ∃ (s : v088177) (l : ℕ) (H : w692049.w555103 s.N l), ∃ μ 𝒬 E₀, ∃ (r : ℕ) (a : Fin r → v930451 o m H 𝒬 E₀),
  w681938 s H μ 𝒬 ∧ (∀ x, D.w296332 (o.pr x) → w851393 x) ∧ (∀ i j, w940399 (a i) (a j)) ∧ ∀ c ∈ m.χ,
    ∃ (k : ℕ) (b : Fin r → T.R), (∀ j, b j ∈ T.v062926 m.Γ) ∧ m.v454453 c ^ k = ∑ j, b j * (a j).u

end w581521.w704916
