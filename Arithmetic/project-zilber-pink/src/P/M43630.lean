import P.M55511
import P.M73067

set_option autoImplicit false
noncomputable section
namespace w581521.w608183
open Matrix NumberField
open L (w954675 w178655)
open w692049 (w962158)
open E (w870640 w767836)
open w209888 (w914793 w997872 w107230 v261831 v033979 w420888 v657442 w525304 w599269 w346320 v208099 w570455 w816164 v523025 w934757 w397177 w460300 w271790)
open w926680 (w871141 w770535 v782114)
open W (v699051 w748115 w039537 v200799 w093127)

abbrev w682678 := Nat.Primes
abbrev w476069 (n : ℕ) := GL (Fin n) ℚ
section
variable {n : ℕ}
def w733344 (l : ℕ) [Fact l.Prime] : w476069 n →* w872068 n l := GeneralLinearGroup.map (Rat.castHom ℚ_[l])
def w858857 : w473129 n →* w476069 n := GeneralLinearGroup.map (Int.castRingHom ℚ)
def w320304 {l : ℕ} [Fact l.Prime] (v : v921748 l) : w872068 n l →* GL (Fin n) ℂ := GeneralLinearGroup.map v.κ
def w622489 {a b : Type} (R : Type) [CommRing R] (A : Matrix a b ℤ) : Matrix a b R := A.map Int.cast
def v405338 (L : w148367 n) (a : w295602 n ℂ) (u : ℂ) (g : w427199 n ℂ) : Prop := ∀ i, ∀ y ∈ wt L a i, g *ᵥ y = u ^ i • y
end
def Q (D : w063846) : Subgroup (w476069 D.n) := G D.L ℚ ⊓ .closure {g | D.Hom D g.1}
def w078328 : Prop := ∀ D : w063846, (∀ g ∈ G D.L ℚ, (∀ l : w682678, w733344 l g ∈ G D.L ℚ_[l]) ∧ (g ∈ Q D ↔ D.v463352 D g.1) ∧
    ((∃ x ∈ D.X, w039537 g.1 x ∈ D.X) → g ∈ Q D)) ∧
  (∀ (M : ℕ) g, 0 < M → ((∀ l : w682678, w488775 (w972854 l) ‖(M : ℚ_[l])‖⁻¹ (w733344 l g)) ↔ w962158 M g.1) ∧ (3 ∣ M →
    (g ∈ (D.w499190 M).map w858857 ↔ g ∈ Q D ∧ ∀ l : w682678, w733344 l g ∈ w943703 D.L (w972854 l) ‖(M : ℚ_[l])‖))) ∧
  ∀ (q : ℕ) α, D.Hom D α → q.Coprime 3 → w692049.Eqv q 3 α 1 → ∃ g ∈ Q D, g.1 = α
def w394847 : Prop := ∀ D, v699051 D → ∀ (T : Finset w682678) (g : ∀ l : w682678, w872068 D.n l) (M : ℕ), 0 < M → (∀ l ∈ T, g l ∈ w896646 D.L ℚ_[l]) →
  (∀ l ∉ T, g l = 1) → ∃ q ∈ Q D, ∀ l : w682678, (g l)⁻¹ * w733344 l q ∈ w943703 D.L (w972854 l) ‖(M : ℚ_[l])‖

structure w837581 (D : w063846) (M : ℕ) (δ w : w476069 D.n) where
  (K' P : ∀ l : w682678, Subgroup (w872068 D.n l))
  t : ∀ l : w682678, w872068 D.n l
  e : ∀ l : w682678, w427199 D.n ℚ_[l]
  (I J : w682678 → ℕ)
  T : Finset w682678
  pos : v699051 D ∧ 0 < M ∧ 3 ∣ M ∧ ∀ l, l ∈ T ↔ l.1 ∣ M
  lo : ∀ l, w856118 D.L (K' l) (P l) (w733344 l δ) (w733344 l w) (t l) (e l) (M.factorization l) (I l) (J l)
  q0 : ∃ q ∈ Q D, ∀ l, (t l)⁻¹ * w733344 l q ∈ K' l
section
variable {D : w063846} {M : ℕ} {δ w : w476069 D.n} (g : w837581 D M δ w)
def w837581.Γ : Subgroup (w473129 D.n) := D.w499190 3 ⊓ ⨅ l, (g.K' l).comap ((w733344 l).comp w858857)
def w837581.w421579 : Set (w476069 D.n) := {q | q ∈ Q D ∧ ∀ l, ∃ k ∈ g.P l, (k * g.t l)⁻¹ * w733344 l q ∈ g.K' l}
def w837581.v405171 (R : Finset (w476069 D.n)) : Prop := ↑R ⊆ g.w421579 ∧ ∀ q ∈ R, ∀ q' ∈ R, (∀ l ∈ g.T, ∃ d ∈ G D.L ℚ_[l], d.1 * g.e l = g.e l ∧
  (w733344 l q')⁻¹ * d * w733344 l q ∈ w513889 D.L l) → q = q'
end
def w486235 : Prop := ∀ (D : w063846) M δ w (g : w837581 D M δ w), w816164 D g.Γ M ∧ (∀ q ∈ g.w421579, w962158 M q.1) ∧ ∃ R R' : Finset (w476069 D.n),
  R' ⊆ R ∧ ↑R ⊆ g.w421579 ∧ R.card ≤ 2 * M ^ (3 * D.n ^ 2) ∧ (∀ q ∈ g.w421579, ∃ q' ∈ R, q'⁻¹ * q ∈ g.Γ.map w858857) ∧ g.v405171 R' ∧
    R'.card = ∏ l ∈ g.T, g.J l
def w307487 : Prop := ∀ n, ∃ c : ℕ, ∀ (D : w063846) k r (z : _ → Fin r → ℂ) (Δ N M I : ℕ) Γ (𝒢 : w476069 D.n × w476069 D.n → Set (w476069 D.n)), D.n ≤ n →
  v200799 D 3 k z Δ → w816164 D Γ M → (∀ δ, (∀ g ∈ 𝒢 δ, g ∈ Q D ∧ δ.1 ≠ 1 ∧ (∀ a ∈ [δ.1, δ.2], a ∈ Q D ∧ w962158 N a.1) ∧
          ∀ γ ∈ (D.w499190 3).map w858857, γ * g ∈ 𝒢 (γ * δ.1 * γ⁻¹, γ * δ.2 * γ⁻¹)) ∧
    ∃ s : Finset (w476069 D.n), s.card ≤ I ∧ ∀ g ∈ 𝒢 δ, ∃ a ∈ s, a⁻¹ * g ∈ Γ.map w858857) →
  v523025 D Γ {y | ∃ δ, ∃ g ∈ 𝒢 δ, ∃ x ∈ D.X, w039537 δ.1.1 x = x ∧ w039537 δ.2.1 x = x ∧ y = w039537 g⁻¹.1 x} (I * (Δ + N + 2) ^ c)
def w790667 : Prop := ∀ n, ∃ c : ℕ, ∀ (D : w063846) k r (z : _ → Fin r → ℂ) (Δ N M : ℕ) δ w (g : w837581 D M δ w), D.n ≤ n → v200799 D 3 k z Δ →
  δ ≠ 1 → ∀ x ∈ D.X, (∀ a ∈ [δ, w], a ∈ Q D ∧ w962158 N a.1 ∧ w039537 a.1 x = x) →
  v523025 D g.Γ {y | ∃ q ∈ g.w421579, y = w039537 q⁻¹.1 x} ((∏ l ∈ g.T, g.I l) * (Δ + N + 2) ^ c)

structure w708367 (D D₁ : w063846) (F : w870640) (ε : w427199 D.n ℂ) (q : ℕ) where
  ι : Matrix (Fin D₁.n) (Fin D.n) ℤ
  J : Matrix (Fin D₁.n) (Fin D.n) ℂ
  J' : Matrix (Fin D.n) (Fin D₁.n) ℂ
  m : ℕ
  O : Fin m → w427199 D₁.n ℤ
  X : Fin m → Matrix (Fin D.n) (Fin D₁.n) ℤ
  s : Finset (ℂ ≃+* ℂ)
  w910061 : v699051 D₁ ∧ 0 < q ∧ w748115 D D₁ (w622489 ℚ ι) 1 q ∧ (w825663 D₁.L ℤ).det ∣ q ∧ ∀ ω ∈ W.w137743 D, ∃ ω' ∈ W.w137743 D₁, w622489 ℚ ι * ω = ω' * w622489 ℚ ι
  one : ∑ i, O i * ι * X i = 1 ∧ ∀ i, E.w137743 D₁ ⊤ (O i)
  w403562 : J' * J = ε ∧ J * ε = J ∧ ε * J' = J' ∧ J * J' * w622489 ℂ ι = J ∧ J * J' ∈ w481399 D₁.L ℂ ∧ (∀ ω ∈ w481399 D₁.L ℂ, ∃ z : ℂ, ω * J = z • J) ∧
    ∀ a, ad D₁.L ℂ (J *ᵥ a) = J * ad D.L ℂ a * J'
  rat : w650035 F J ∧ w650035 F J' ∧ w789840 q J ∧ w789840 q J' ∧ (∀ σ : ℂ ≃+* ℂ, (¬ w822690 F σ (.refl ℂ) → J' * J.map σ = 0) ∧ ∃! τ, τ ∈ s ∧ w822690 F σ τ) ∧
    ∑ σ ∈ s, (J * J').map σ = 1
def w062698 (F : w870640) : Prop := FiniteDimensional ℚ F ∧ ∀ z ∈ F, ∀ σ : ℂ ≃+* ℂ, σ z ∈ F ∧ star z = z
def w339430 : Prop := ∀ D, v699051 D → ∀ f, ∃ c : ℕ, ∀ (F : w870640) [NumberField F] (ε : w427199 D.n ℂ), w062698 F → Module.finrank ℚ F ≤ f → w650035 F ε →
  ε * ε = ε → ε ≠ 0 → ε ∈ w481399 D.L ℂ → (∀ ω ∈ w481399 D.L ℂ, ∃ z : ℂ, ε * ω = z • ε) → ∃ (D₁ : w063846) (q : ℕ), D₁.n ≤ c ∧
    q ≤ ((discr F).natAbs + 2) ^ c ∧ Nonempty (w708367 D D₁ F ε q)
section
variable {D D₁ : w063846} {F : w870640} {ε : w427199 D.n ℂ} {q : ℕ} (b : w708367 D D₁ F ε q)
def w708367.ext (R : Type) [CommRing R] (k : w427199 D.n R) : w427199 D₁.n R := ∑ i, w622489 R (b.O i * b.ι) * k * w622489 R (b.X i)
def w708367.w938593 (A : w476069 D₁.n) (A₀ : w427199 D.n ℂ) : Prop := A ∈ G D₁.L ℚ ∧ b.J' * w871141 A.1 = A₀ * b.J'
def w708367.v159054 (R : Finset (w476069 D₁.n)) : Finset (w271790 D D₁) := R.image fun a => a⁻¹.1 * w622489 ℚ b.ι
structure w708367.w528174 {l : ℕ} [Fact l.Prime] (v : v921748 l) (L : w870640) (e₀ : w427199 D.n ℂ) (h₀ x₀ : w295602 D.n ℂ) (e₁ e : w427199 D₁.n ℚ_[l])
    (h h' x : w295602 D₁.n ℚ_[l]) : Prop where
  on : b.J' * e₁.map v.κ = b.J' ∧ b.J' * e.map v.κ = e₀ * b.J' ∧ b.J' *ᵥ (v.κ ∘ h) = h₀ ∧ b.J' *ᵥ (v.κ ∘ x) = x₀
  off : ∀ σ : ℂ ≃+* ℂ, (¬ ∃ ρ, v.v821721 ρ ∧ w822690 F σ ρ) → b.J'.map σ * e₁.map v.κ = 0 ∧
    (w822690 L σ (.refl ℂ) → b.J'.map σ *ᵥ (v.κ ∘ h') = h₀) ∧ (b.J'.map σ *ᵥ (v.κ ∘ h') = 0 ∨
      ∃ ρ, v.v821721 ρ ∧ w822690 (L ⊓ F) σ ρ ∧ b.J'.map σ *ᵥ (v.κ ∘ h') = ρ ∘ h₀)
end
def w671555 (P : ∀ {D D₁ : w063846} {F : w870640} {ε : w427199 D.n ℂ} {q : ℕ}, w708367 D D₁ F ε q → Prop) : Prop :=
  ∀ D D₁ F ε q (b : w708367 D D₁ F ε q), ε ∈ w481399 D.L ℂ → P b
def w745613 : Prop := w671555 fun {D D₁ F ε _} b => (∀ (K : Type) [Field K] (κ : K →+* ℂ), ∃ Φ : G D.L K →* G D₁.L K, ∀ k,
    (Φ k).1.1 = b.ext K k.1.1 ∧ (Φ k).1.1 * w622489 K b.ι = w622489 K b.ι * k.1.1 ∧
      ∀ σ : ℂ ≃+* ℂ, b.J'.map σ * (Φ k).1.1.map κ = k.1.1.map κ * b.J'.map σ) ∧
  (∀ A₀ ∈ G D.L ℂ, w650035 F A₀.1 → ∃ A, b.w938593 A A₀.1) ∧ ∀ (σ : ℂ ≃+* ℂ), ∀ k ∈ G D₁.L ℂ, ∃ k₀ ∈ G D.L ℂ,
    b.J'.map σ * k.1 = k₀.1 * b.J'.map σ ∧ k₀.1 * (1 - ε.map σ) = 1 - ε.map σ

structure w231743 (D D' : w063846) where
  (y x x' : w295602 D.n ℝ)
  (U 𝔱 w123008 : w508236 D.n)
  t : w295602 D.n ℤ
  U' : w508236 D'.n
  β : w271790 D D'
  e : w427199 D.n ℂ
  e' : w427199 D'.n ℂ
  ψ : Matrix (Fin D'.n) (Fin D.n) ℂ
  (p p' N : ℕ)
  F : w870640
structure w329807 {D D' : w063846} (i : w231743 D D') (c q : ℕ) where
  (δ δ' : w427199 D.n ℚ)
  R : w288919 D.L (v015092 i.𝔱)
  R' : w288919 D.L (v015092 i.w123008)
  (L L' : w870640)
  ε : w427199 D.n ℂ
  μ : w295602 D.n ℂ
  w : GL (Fin D.n) ℂ
  u : ℂ
  hy : v699051 D ∧ D.v970510 i.U i.y ∧ v033979 i.ψ i.U i.U' i.β i.e i.e' ∧ i.p.Prime ∧ i.p'.Prime ∧ (i.p * i.p').Coprime 3 ∧
    i.p * i.p' ∣ q ∧ w346320 D i.F i.e i.w123008 ∧ IsLeast {N | w599269 i.ψ (i.p * i.p') N} i.N
  w022064 : w816339 i.x δ R L q ∧ w816339 i.x' δ' R' L' q ∧ Module.finrank ℚ ↥(L ⊔ L') ≤ c
  w451517 : w227138 D i.U i.𝔱 i.t i.e ε μ w q ∧ w525304 D i.U i.t ≤ i.w123008 ∧ v071449 D.L D'.L i.e i.e' i.ψ ∧ R.w812906 i.e ∧ R'.w812906 i.e ∧ w789840 q i.e
  pd : ∀ v : Val ℂ, v.ν (i.p * i.p') = 1 → w544874 D'.L R v R' c (v.ν q)⁻¹ i.e i.e' i.ψ
  fl : w062698 i.F ∧ (∀ z ∈ L, star z = z → z ∈ i.F) ∧ w650035 (L ⊓ i.F) i.e ∧ w650035 (L ⊓ i.F) ε ∧ w650035 (L ⊓ i.F) i.ψ ∧
    (∀ (l : w682678) (v : v921748 l), ∃ s : Finset (ℂ ≃+* ℂ), s.card ≤ c ∧ ∀ σ, v.v821721 σ → ∃ τ ∈ s, w822690 i.F σ τ) ∧
    ∃ (_ : NumberField i.F) (_ : NumberField ↥(L ⊔ i.F)), (discr i.F).natAbs + (discr ↥(L ⊔ i.F)).natAbs ≤ q
  un : u ∈ L ∧ u * star u = 1 ∧ IsIntegral ℤ (q * u) ∧ ∀ k, 0 < k → k ≤ 2 * c → u ^ k ≠ 1
def w950166 : Prop := ∀ D D' : w063846, v699051 D → ∃ c₀, ∀ c, c₀ ≤ c → ∀ f, ∃ n C : ℕ, ∀ P : Polynomial ℚ, ∃ (K : w870640) (_ : NumberField K),
  Module.finrank ℚ K ≤ n ∧ f ≤ Module.finrank ℚ K ∧ ∀ y U t (E : ℕ) x 𝔱 δ, minpoly ℚ δ = P → v261831 D y U t E x 𝔱 δ →
    (discr K).natAbs ≤ (E + 2) ^ C ∧ ∀ y' U' (B : ℕ) β e e' ψ p p' x' w123008 δ' N, w997872 D y U t B → w767836 D' U' y' →
      (∃ N ≤ B, D'.v699124 (v657442 D' U') N) → v033979 ψ U U' β e e' → p.Prime → p'.Prime → (p * p').Coprime 3 → w420888 ψ p E δ →
      v261831 D y U t E x' w123008 δ' → w420888 ψ p' E δ' → w346320 D K e w123008 → IsLeast {N | w599269 ψ (p * p') N} N →
      ∃ q ≤ (B + E + p + p' + 2) ^ C, Nonempty (w329807 ⟨y, x, x', U, 𝔱, w123008, t, U', β, e, e', ψ, p, p', N, K⟩ c q)
section
variable {D D' : w063846} {i : w231743 D D'} {c q : ℕ}
structure w445784 (s : w329807 i c q) where
  (h x E F hw : w295602 D.n ℂ)
  B : Prop
  𝓛 : Finset w682678
  a : w682678 → ℕ
  v : ∀ l : w682678, v921748 l
  r : w682678 → ℝ
  w504903 : w418446 s.R (v015092 i.w123008) c i.e s.μ h x E F hw B
  pl : ∀ l ∈ 𝓛, ¬ l.1 ∣ i.p * i.p' ∧ 0 < a l ∧ l.1 ^ a l ∣ i.N ∧ 0 < r l ∧ r l * l.1 ^ (2 * a l - 2) < 1 ∧
    r l ^ c ^ 3 * l.1 ^ a l ≤ 1 ∧ w588642 D.L (v l).toVal (v015092 i.𝔱) c i.e i.ψ h hw (r l)
def w445784.N {s : w329807 i c q} (τ : w445784 s) : ℕ := ∏ l ∈ τ.𝓛, l.1 ^ τ.a l
structure w886229 {s : w329807 i c q} (τ : w445784 s) (c₁ C C' q₁ : ℕ) where
  D₁ : w063846
  b : w708367 D D₁ i.F s.ε q₁
  M : ℕ
  (δ w : w476069 D₁.n)
  g : w837581 D₁ M δ w
  d : ∀ l ∈ τ.𝓛, w449706 D₁.L l c₁ (τ.a l) (q₁.factorization l) τ.B (w733344 l δ) (w733344 l w) (g.t l)
  num : q ∣ q₁ ∧ D₁.n + c ≤ c₁ ∧ Module.finrank ℚ i.F ≤ c₁ ∧ M.Coprime (i.p * i.p') ∧ M ∣ q₁ ^ C' * τ.N ^ 2
  w080424 : δ ≠ 1 ∧ b.w938593 w s.w.1 ∧ ∀ a ∈ [δ, w], a ∈ Q D₁ ∧ w962158 q₁ a.1 ∧ w039537 a.1 (w039537 (w622489 ℚ b.ι) i.x) = w039537 (w622489 ℚ b.ι) i.x
  on : ∀ l (m : l ∈ τ.𝓛), l ∈ g.T ∧ g.K' l = (d l m).K' ∧ g.P l = (d l m).P C ∧ g.e l = (d l m).e ∧
    g.I l * l.1 ^ τ.a l ≤ l.1 ^ (C' * q₁.factorization l) * g.J l ∧ τ.r l * l.1 ^ (τ.a l + 2 * C * q₁.factorization l) < l.1 ∧
    b.w528174 (τ.v l) s.L i.e τ.h τ.x (d l m).e₁ (d l m).e (d l m).h (d l m).h' (d l m).x
  off : ∀ l ∉ τ.𝓛, g.K' l = w513889 D₁.L l ∧ g.P l = w943703 D₁.L (w972854 l) (l.1 ^ (3 * M.factorization l))⁻¹ ∧ g.e l = 0 ∧ g.I l = 1 ∧ g.J l = 1
end
def w159674 (P : ℕ → ∀ {D D' : w063846} {i : w231743 D D'} {c q : ℕ}, w329807 i c q → Prop) : Prop := ∀ D D' : w063846, ∃ c₀, ∀ c, c₀ ≤ c → ∃ C,
  ∀ (i : w231743 D D') q (s : w329807 i c q), P C s
def w034446 : Prop := w159674 fun C _ _ i _ q s => i.N ≤ q ^ C ∨ ∃ τ : w445784 s, i.N ≤ (q * τ.N) ^ C
def w868753 : Prop := ∀ c₁, ∃ C, ∀ (D D' D₁ : w063846) (i : w231743 D D') c q q₁ (s : w329807 i c q) (τ : w445784 s) (b : w708367 D D₁ i.F s.ε q₁) δ w δ₀,
  q * (2 * c₁).factorial * (w825663 D₁.L ℤ).det.natAbs ∣ q₁ → D₁.n + c ≤ c₁ → b.w938593 w s.w.1 → b.w938593 δ δ₀ → v405338 D.L τ.h s.u δ₀ →
  ∀ l ∈ τ.𝓛, ∀ β, C * q₁.factorization l ≤ β → (∀ ρ, (τ.v l).v821721 ρ → w822690 i.F ρ (.refl ℂ) → w822690 s.L ρ (.refl ℂ)) ∧
    ∃ (t₀ : _) (d : w449706 D₁.L l c₁ (τ.a l) β τ.B (w733344 l δ) (w733344 l w) t₀), d.t₀ = t₀ ∧ b.w528174 (τ.v l) s.L i.e τ.h τ.x d.e₁ d.e d.h d.h' d.x
def w794137 : Prop := ∀ c₁, ∃ C, ∀ (D D' D₁ : w063846) (i : w231743 D D') c q q₁ (s : w329807 i c q) (τ : w445784 s) (b : w708367 D D₁ i.F s.ε q₁), q ∣ q₁ →
  D₁.n + c ≤ c₁ → Module.finrank ℚ i.F ≤ c₁ → (∀ l ∈ τ.𝓛, ∀ ρ, (τ.v l).v821721 ρ → w822690 i.F ρ (.refl ℂ) → w822690 s.L ρ (.refl ℂ)) →
  ∃ (δ w t : w476069 D₁.n) (δ₀ : _) (m : ℕ), δ ≠ 1 ∧ b.w938593 w s.w.1 ∧ b.w938593 δ δ₀ ∧ v405338 D.L τ.h s.u δ₀ ∧ 0 < m ∧ m ≤ (q₁ + 2) ^ C ∧
    (∀ a ∈ [δ, w], a ∈ Q D₁ ∧ w962158 (q₁ ^ C) a.1 ∧ w039537 a.1 (w039537 (w622489 ℚ b.ι) i.x) = w039537 (w622489 ℚ b.ι) i.x) ∧ t ∈ Q D₁ ⊓ v888293 {δ.1, w.1} ∧
    ∀ l : w682678, (l.1 ∣ i.p * i.p' → w488775 (w972854 l) 1 (w733344 l t)) ∧ (l ∉ τ.𝓛 → w488775 (w972854 l) ‖((q₁ * m : ℕ) : ℚ_[l]) ^ C‖⁻¹ (w733344 l t)) ∧ (l ∈ τ.𝓛 →
      w488775 (w972854 l) (‖((q₁ * m : ℕ) : ℚ_[l]) ^ C‖⁻¹ * l.1 ^ (2 * τ.a l)) (w733344 l t) ∧ ∀ β t₀ (d : w449706 D₁.L l c₁ (τ.a l) β τ.B (w733344 l δ) (w733344 l w) t₀),
        b.w528174 (τ.v l) s.L i.e τ.h τ.x d.e₁ d.e d.h d.h' d.x → w488775 (w972854 l) ‖((q₁ * m : ℕ) : ℚ_[l]) ^ C‖⁻¹ (d.t₀⁻¹ * w733344 l t))
def w541794 : Prop := ∀ D D' : w063846, ∀ c f, ∃ c₁ C₀, ∀ C, C₀ ≤ C → ∃ C', ∀ (i : w231743 D D') q (s : w329807 i c q) (τ : w445784 s),
  Module.finrank ℚ i.F ≤ f → ∃ (τ' : w445784 s) (q₁ : ℕ), q₁ ≤ (q + 2) ^ C' ∧ τ.N ≤ q₁ ^ C' * τ'.N ∧ Nonempty (w886229 τ' c₁ C C' q₁)
def w189009 (P : ℕ → ∀ {D D' : w063846} {i : w231743 D D'} {c q : ℕ} {s : w329807 i c q} {τ : w445784 s} {c₁ C C' q₁ : ℕ}, w886229 τ c₁ C C' q₁ → Prop) : Prop :=
  ∀ c c₁, ∃ C₀, ∀ C C', C₀ ≤ C → ∃ k, ∀ (D D' : w063846) (i : w231743 D D') q (s : w329807 i c q) (τ : w445784 s) q₁ (κ : w886229 τ c₁ C C' q₁), P k κ
end w581521.w608183
