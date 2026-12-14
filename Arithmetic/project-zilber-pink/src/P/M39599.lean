import P.M53575
import P.M55511
import P.M17741

set_option autoImplicit false
noncomputable section
namespace w581521.w248003
open Matrix NumberField Module
open L (w954675)
open w692049 (w793557 w277309 w962158 v080436 v155653)
open E (w870640 w767836 v734540 w202300 w722121)
open w209888 hiding v921748 v893965 w565168
open w608183 (Val w779333 v921748 w943200 v071449 w288919)
open w926680 (w871141 v782114)
open w581521.Top (w976102 w488272)
variable (S : w911996)

abbrev w509195 := RingAut ℂ
abbrev w239167 (k : w870640) : Subgroup w509195 := fixingSubgroup w509195 (k : Set ℂ)
def w956790 (N : Subgroup w509195) : Prop := ∃ k : w870640, FiniteDimensional ℚ k ∧ w239167 k ≤ N
def w581013 (r : ℕ) (N : Subgroup w509195) : Prop := ∀ (q : ℕ) (O : ValuationSubring ℂ) σ, q.Prime → ¬ q ∣ r → O.valuation (q : ℂ) < 1 →
  w810138.w527224.w521768 O σ → σ ∈ N
def w108477 : Prop := ∃ c : ℕ, ∀ (N : Subgroup w509195) (τ : w509195) (r : ℕ) (𝓑 : Finset ℕ), w956790 N → (∀ σ ∈ N, τ * σ * τ⁻¹ ∈ N) → 0 < r → w581013 r N →
  ∃ (p : ℕ) (v : w793557 p), w293723.w686899 v ∧ ¬ p ∣ r ∧ p ∉ 𝓑 ∧ τ⁻¹ * v.σ ∈ N ∧ (p : ℝ) ≤ (N.index + Real.log r + 𝓑.card + 2) ^ c
def w621504 : Prop := ∀ (k : w870640) [NumberField k], (w239167 k).index = finrank ℚ k ∧ w581013 (discr k).natAbs (w239167 k)
def w978735 : Prop := ∀ (l : ℕ) [Fact l.Prime] (w : w793557 l) (F : w870640) [NumberField F], ∃ v : v921748 l, (∃ τ, v.v821721 τ ∧ w608183.w822690 F τ w.σ) ∧
  (w.σ ∈ w239167 F → ¬ (l : ℤ) ∣ discr F → (∀ z ∈ F, z ∈ v.κ.range) ∧ ∀ (m : ℕ) (u : ℂ), ∀ ζ ∈ F, 0 < m → u ^ m = l → ζ ^ m = 1 →
    ∃ τ, v.v821721 τ ∧ τ u = ζ * u)
def w026662 : Prop := ∀ (p : ℕ) (z : ℂ), p.Prime → IsAlgebraic ℚ z → (∀ (l : ℕ) [Fact l.Prime] (v : v921748 l), l ≠ p → v.ν z ≤ 1) →
  ∃ j : ℕ, IsIntegral ℤ ((p : ℂ) ^ j * z)
def w447817 {n : ℕ} (g : w427199 n ℂ) : Prop := ∀ z ∈ Subgroup.closure {u : ℂˣ | u.1 ∈ spectrum ℂ g}, IsOfFinOrder z → z = 1
def v512523 : Prop := ∀ n, (∀ (l : ℕ) [Fact l.Prime] (i : ℚ_[l] →+* ℂ) (g : w427199 n ℚ_[l]), w732326 (‖(l : ℚ_[l])‖ ^ 2) (g - 1) → w447817 (g.map i)) ∧
  (∀ (l : ℕ) [Fact l.Prime] (v : v921748 l) (g : w427199 n ℂ), w779333 v.toVal (v.ν l ^ 2) (g - 1) → w447817 g) ∧
  ∀ (g : w427199 n ℂ) (m : ℕ), IsUnit g → w447817 g → 0 < m → g ∈ Algebra.adjoin ℂ {g ^ m}
def w090718 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (l : ℕ) [Fact l.Prime] (d s : ℕ), ∃ c : ℕ, ∀ (G : Type) [Group G]
  (ϱ : G →* Matrix κ κ ℚ_[l]) (i : ℚ_[l] →+* ℂ) (Q : Fin s → MvPolynomial (κ × κ) ℂ) (G₂ : Subgroup G) (g₀ : G),
  (∀ g a b, ‖(ϱ g - 1) a b‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) → G₂.Normal → G₂.index ≠ 0 →
  (∀ j, (Q j).totalDegree ≤ d ∧ ∃ g, MvPolynomial.eval (fun a => i (ϱ g a.1 a.2)) (Q j) ≠ 0) →
  ∃ g₁ ∈ G₂, ∃ (N : Subgroup G) (ε : ℝ), N.Normal ∧ N ≤ G₂ ∧ N.relIndex G₂ ≠ 0 ∧ N.relIndex G₂ ≤ c ∧ 0 < ε ∧
    (∀ g ∈ G₂, (∀ a b, ‖(ϱ g - 1) a b‖ < ε) → g ∈ N) ∧ ∀ g ∈ N, ∀ j, MvPolynomial.eval (fun a => i (ϱ (g₀ * g₁ * g) a.1 a.2)) (Q j) ≠ 0

structure w878481 {D : w063846} (C : D.v410370) (k : w870640) (y : w295602 D.n ℝ) where
  ϱ : ∀ (l : ℕ) [Fact l.Prime], w239167 k →* w427199 D.n ℚ_[l]
  ex : ∀ σ : w239167 k, ∃ u, C.w180751 σ.1 y y u
  lim : ∀ (σ : w239167 k) u, C.w180751 σ.1 y y u → ∀ (l : ℕ) [Fact l.Prime], w490593 D.L (ϱ l σ) ∧ ∀ N : ℕ, 0 < N →
    w732326 ‖(N : ℚ_[l])‖ (ϱ l σ - v734540 (w277309 (u N)))
  w955998 : ∀ N : ℕ, 0 < N → ∃ k' : w870640, FiniteDimensional ℚ k' ∧ ∀ σ ∈ w239167 k', ∃ u, C.w180751 σ y y u ∧ w217210 N (u N) 1
def w109693 : Prop := ∀ (D : w063846) (C : D.v410370) k y, C.w231743 k y → Nonempty (w878481 C k y)
def w733006 {n l : ℕ} [Fact l.Prime] (i : ℚ_[l] →+* ℂ) (ε : w427199 n ℂ) (g : w427199 n ℚ_[l]) : ℕ := w214344 (ε * g.map i + (1 - ε))
def v784864 (D : w063846) (s : w427199 D.n ℂ) : Subalgebra ℂ (w427199 D.n ℂ) := Algebra.adjoin ℂ (insert s (w871141 '' W.w137743 D))
def w682062 (D : w063846) (V : w508236 D.n) (a : w295602 D.n ℂ) : Prop := a ∈ w831843 D.L (v015092 V) ∧ (minpoly ℂ (ad D.L ℂ a)).Separable ∧
  ∀ b ∈ v015092 V, ad D.L ℂ a *ᵥ b = 0 → ad D.L ℂ b ∈ v784864 D (ad D.L ℂ a)
def w617460 {n : ℕ} (v : Val ℂ) (d : ℕ) (𝒜 : Subalgebra ℂ (w427199 n ℂ)) : Prop := ∀ π ∈ 𝒜, π * π = π → w779333 v 1 ((d : ℂ) • π)
section
variable {D : w063846} {C : D.v410370} {k : w870640} {y : w295602 D.n ℝ} (R : w878481 C k y)
def w878481.w915899 (N : ℕ) (σ τ : w239167 k) : Prop := ∀ (l : ℕ) [Fact l.Prime], w732326 ‖(N : ℚ_[l])‖ (R.ϱ l σ - R.ϱ l τ)
def w878481.Top (i : ℚ_[3] →+* ℂ) (σ : w239167 k) : Prop := R.w915899 9 σ 1 ∧ ∀ ε, v785893 D ε → ∀ τ, R.w915899 9 τ 1 → w733006 i ε (R.ϱ 3 τ) ≤ w733006 i ε (R.ϱ 3 σ)
def w878481.w759782 (σ : w239167 k) (p d : ℕ) : Prop := 0 < d ∧ ∀ (l : ℕ) [Fact l.Prime] (v : v921748 l) a, l ≠ p → w435135 D.L (R.ϱ l σ) a →
  w617460 v.toVal d (v784864 D (ad D.L ℂ (v.κ ∘ a))) ∧ ∀ U, w767836 D U y → w682062 D (v657442 D U) (v.κ ∘ a)
end
def w210422 : Prop := ∀ D D', w976102 D → w976102 D' → ∃ c : ℕ, ∀ y y' k η (R : w878481 (S.C D) k y) (R' : w878481 (S.C D') k y') i (N r : ℕ) (s : w239167 k),
  (S.C D).w231743 k y → (S.C D).v489348 k y η → (S.C D').w231743 k y' → (S.C D').v489348 k y' η → 0 < N → 0 < r → w581013 r (w239167 k) →
  R.w915899 9 s 1 → R'.w915899 9 s 1 → ∃ (p : ℕ) (v : w793557 p) (σ : w239167 k), w293723.w686899 v ∧ v.σ = σ ∧ ¬ p ∣ r ∧ R.Top i σ ∧ R'.Top i σ ∧
    R.w915899 N σ s ∧ R'.w915899 N σ s ∧ (p : ℝ) ≤ (finrank ℚ k + η + N + Real.log r + 2) ^ c

def w119390 {n l : ℕ} [Fact l.Prime] (p : ℕ) (w : ℕ → w473129 n) (W : w427199 n ℚ_[l]) : Prop := ∀ M, v080436 p M → w732326 ‖(M : ℚ_[l])‖ (W - v734540 (w277309 (w M).1))
def w413910 : Prop := ∀ (D : w063846) (C : D.v410370) k y (R : w878481 C k y) (σ : w239167 k) p (v : w793557 p) r₀ γ c E e x w 𝔱 δ₀ δ, 3 < p →
  C.w180751 σ.1 y y γ → w306800.w528174 C v r₀ y γ c E e x w 𝔱 δ₀ δ → ∀ (l : ℕ) [Fact l.Prime], l ≠ p → ∃ W, w119390 p w W ∧ w490593 D.L W ∧ w900565 D W ∧
    W * v734540 δ ^ e = R.ϱ l σ ^ (c * e) * W ∧ ∀ a ∈ 𝔱, R.ϱ l σ *ᵥ W *ᵥ w827376 a = W *ᵥ w827376 a
def w739779 : Prop := ∀ D : w063846, ∃ c : ℕ, ∀ x ∈ D.X, ∀ (η : w427199 D.n ℚ) (N N' q : ℕ), w954675 D.L η → w343542 η * ad D.L ℝ x = ad D.L ℝ x * w343542 η →
  (∀ ω ∈ W.w137743 D, η * ω = ω * η) → w962158 (N * q) η → 0 < N' → IsIntegral ℤ ((N' : ℚ) • η) → (minpoly ℚ η).Separable ∧ ∃ d, 0 < d ∧ d ≤ (N + N' + 2) ^ c ∧
    ∀ v : Val ℂ, v.ν q = 1 → w617460 v d (v784864 D (w871141 η))
def w813492 : Prop := ∀ D : w063846, (∀ 𝔱 δ, D.w481399 𝔱 = 𝔱 → Lie.v298013 D.L δ → (∀ a ∈ 𝔱, δ *ᵥ a = a) → ∀ ω ∈ W.w137743 D, δ * ω = ω * δ) ∧
  ∃ s : Finset (w427199 D.n ℂ), (∀ ε, ε ∈ s ↔ v785893 D ε) ∧ ∑ ε ∈ s, ε = 1 ∧ Submodule.span ℂ s = Submodule.span ℂ (w871141 '' W.w137743 D) ∧
    ∀ ε ∈ s, (∀ i j, IsAlgebraic ℚ (ε i j)) ∧ ∀ ε' ∈ s, ε ≠ ε' → ε * ε' = 0
def w064591 : Prop := ∀ n (L : w148367 n) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (T : w579530 n K), (w715738 L).Nonempty →
  (∀ s ∈ T, ∀ s' ∈ T, ad L K s *ᵥ s' = 0) → w831843 L T ≤ T → Nonempty (w288919 L T)
def w463601 : Prop := ∀ (D : w063846) U y a, D.v970510 (v657442 D U) y → a ∈ w831843 D.L (v015092 (v657442 D U)) → (minpoly ℂ (ad D.L ℂ a)).Separable →
  (∀ ε, v785893 D ε → ∀ b ∈ v015092 (v657442 D U), w214344 (ε * ad D.L ℂ (a + b)) ≤ w214344 (ε * ad D.L ℂ a)) → w682062 D (v657442 D U) a
def w775030 : Prop := ∀ (D : w063846) U y, D.v970510 U y → D.v970510 (v657442 D U) y ∧ D.w481399 (v657442 D U) = D.w481399 U ∧ ∀ e, w107230 D U e → w943200 D.L e ∧
  (∀ i j, IsAlgebraic ℚ (e i j)) ∧ (∀ a ∈ w831843 D.L (v015092 (v657442 D U)), ad D.L ℂ a * e = e * ad D.L ℂ a) ∧
  (∀ ω ∈ W.w137743 D, ∃ z : ℂ, e * w871141 ω = z • e) ∧ (v015092 U).map e.mulVecLin = LinearMap.range e.mulVecLin ∧
  ∀ γ ∈ D.w499190 3, (∀ a ∈ v657442 D U, w277309 γ.1 *ᵥ a ∈ v657442 D U) → w871141 (w277309 γ.1) * e = e * w871141 (w277309 γ.1)
def w784099 : Prop := ∀ D U₀, w488272 D U₀ → ∀ y ∈ w398963 U₀, ∀ k η (R : w878481 (S.C D) k y) i σ, (S.C D).w231743 k y → (S.C D).v489348 k y η → R.Top i σ →
  ∀ (l : ℕ) [Fact l.Prime] (v : v921748 l) ε τ, v785893 D ε → R.w915899 (l ^ 2) τ 1 → w733006 v.κ ε (R.ϱ l τ) ≤ w733006 i ε (R.ϱ 3 σ)
def w022171 : Prop := ∀ D U₀, w488272 D U₀ → ∃ (c N₀ : ℕ) (ζ : ℂ), 0 < N₀ ∧ IsAlgebraic ℚ ζ ∧ ∀ y ∈ w398963 U₀, ∀ k η (R : w878481 (S.C D) k y),
  (S.C D).w231743 k y → (S.C D).v489348 k y η → ζ ∈ k → ∃ r : ℕ, 0 < r ∧ Real.log r ≤ (finrank ℚ k + η + 2) ^ c ∧
    ∀ p (v : w793557 p) (σ : w239167 k) i, w293723.w686899 v → v.σ = σ → ¬ p ∣ r → R.w915899 N₀ σ 1 → R.Top i σ → ∃ d ≤ p ^ c, R.w759782 σ p d
def w387882 : Prop := ∀ (D : w063846) U y a, D.v970510 (v657442 D U) y → w202300 D (v657442 D U) → w682062 D (v657442 D U) a →
  let 𝔰 := v015092 (v657442 D U) ⊓ LinearMap.ker (ad D.L ℂ a).mulVecLin
  (∀ b, ad D.L ℂ a *ᵥ b = 0 → ∀ s ∈ 𝔰, ad D.L ℂ s *ᵥ b = 0) ∧ ∀ b, (∀ s ∈ 𝔰, ad D.L ℂ s *ᵥ b = 0) → b ∈ 𝔰 ⊔ v015092 (D.w481399 (v657442 D U))
def w191386 : Prop := ∀ D : w063846, ∃ c : ℕ, 0 < c ∧ ∀ U y a (v : Val ℂ) (d N : ℕ) P, D.v970510 (v657442 D U) y → w202300 D (v657442 D U) → w682062 D (v657442 D U) a →
  w617460 v d (v784864 D (ad D.L ℂ a)) → D.v547096 (v657442 D U) N P → w779333 v (v.ν N) (((c * d ^ 2 : ℕ) : ℂ) • P.map (Int.cast : ℤ → ℂ))

def w761101 : Prop := ∀ (D : w063846) (l : ℕ) [Fact l.Prime] (g : w427199 D.n ℚ_[l]) γ (t : w295602 D.n ℤ), (∀ j : ℕ, w732326 (‖(l : ℚ_[l])‖ ^ j) (g - v734540 (w277309 (γ (l ^ j))))) →
  (∀ a b, g *ᵥ a = a → g *ᵥ b = b → ad D.L ℚ_[l] (w827376 (w684624 t)) *ᵥ a = 0 → ad D.L ℚ_[l] (w827376 (w684624 t)) *ᵥ b = 0 → ad D.L ℚ_[l] a *ᵥ b = 0) →
  w306800.w799124 l γ t
def w802107 : Prop := ∀ D : w063846, ∃ c : ℕ, ∀ y U t B, w997872 D y U t B → w202300 D (v657442 D U) → w380013.v893965 D (v657442 D U ⊔ w525304 D U t) t y ∧
  (∃ N ≤ (B + 2) ^ c, D.v699124 (v657442 D U ⊔ w525304 D U t) N) ∧ D.w107538 (v657442 D U ⊔ w525304 D U t) = v657442 D U ∧
  ∀ x, D.w668408 (v657442 D U ⊔ w525304 D U t) x → x ∈ D.v460018 (v657442 D U) y
def w346609 {D : w063846} (C : D.v410370) (y : w295602 D.n ℝ) (U : w508236 D.n) (t : w295602 D.n ℤ) {p : ℕ} (v : w793557 p) (E : ℕ) (x : w295602 D.n ℝ) (w : ℕ → w473129 D.n)
    (𝔱 : w508236 D.n) (δ₀ : w427199 D.n ℚ) : Prop := 3 < p ∧ ∃ r₀ γ c e δ, C.w180751 v.σ y y γ ∧ w306800.w528174 C v r₀ y γ c E e x w 𝔱 δ₀ δ ∧
  w692049.Sub p E (v657442 D U ⊔ w525304 D U t) t y x γ w 𝔱
def w510712 : Prop := ∀ D U₀, w488272 D U₀ → v782114 D → ∃ c N₀ : ℕ, 0 < N₀ ∧ ∀ y ∈ w398963 U₀, ∀ k η U t (B : ℕ), (S.C D).w231743 k y → (S.C D).v489348 k y η →
  w997872 D y U t B → let X : ℝ := finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : w870640), 0 < r ∧ Real.log r ≤ X ^ c ∧ FiniteDimensional ℚ k₁ ∧ finrank ℚ ↥(k ⊔ k₁) ≤ c * finrank ℚ k ∧ w581013 r (w239167 k₁) ∧
    ∀ k' (R : w878481 (S.C D) k' y) p (v : w793557 p) (σ : w239167 k') d, k₁ ≤ k' → w293723.w686899 v → v.σ = σ → ¬ p ∣ r → R.w915899 N₀ σ 1 → R.w759782 σ p d →
      ∃ E x w 𝔱 δ₀, w346609 (S.C D) y U t v E x w 𝔱 δ₀ ∧ (E : ℝ) ≤ (X + p) ^ c
def w829697 : Prop := ∀ n n' (L : w148367 n) (L' : w148367 n') T (_ : w288919 L T) (e : w427199 n ℂ) e' ψ δ (𝒜 : Subalgebra ℂ (w427199 n' ℂ)),
  (w825663 L ℂ).det ≠ 0 → v071449 L L' e e' ψ → (∀ s ∈ T, ad L ℂ s * e = e * ad L ℂ s ∧ δ *ᵥ s = s ∧ ad L' ℂ (ψ *ᵥ s) ∈ 𝒜) → w954675 L δ →
  ∀ π ∈ Algebra.adjoin ℂ {δ}, π * π = π → ∃ π' ∈ 𝒜, π' * π' = π' ∧ ψ * π = π' * ψ

section
variable {n : ℕ} (L : w148367 n) (e : w427199 n ℂ)
def w939421 (g : w427199 n ℂ) : Prop := IsUnit g ∧ g * e = e * g ∧ ∀ x, g * ad L ℂ (e *ᵥ x) * e = ad L ℂ (g *ᵥ e *ᵥ x) * g * e
def w300119 : Submonoid (w427199 n ℂ) := .closure {g | w939421 L e g ∧ w447817 g}
variable (𝔰 w231979 : w579530 n ℂ)
def w661643 : Prop := (∀ b, b ∈ 𝔰 ↔ e *ᵥ b = b ∧ ∀ s ∈ 𝔰, ad L ℂ s *ᵥ b = 0) ∧ ∀ s ∈ 𝔰, (minpoly ℂ (ad L ℂ s * e)).Separable
def v728589 : Set (w295602 n ℂ) := {ν ∈ 𝔰 | ∀ z ∈ spectrum ℂ (ad L ℂ ν * e), ∃ q : ℚ, z = q}
def w247045 : Set (w427199 n ℂ) := {g ∈ w300119 L e | 𝔰.map g.mulVecLin = 𝔰}
def w880135 (τ : w509195) (ω g : w427199 n ℂ) : Prop := 𝔰.map g.mulVecLin = w231979 ∧ ∀ ν ∈ v728589 L e 𝔰, τ ∘ (g *ᵥ ν) = g *ᵥ ω *ᵥ ν
def w890150 (K : w870640) : Prop := ∀ ω ∈ w247045 L e 𝔰, ∃ τ ∈ w239167 K, w880135 L e 𝔰 𝔰 τ ω 1
end
def w301972 (P : ℕ → ∀ {n : ℕ}, w148367 n → w427199 n ℂ → w579530 n ℂ → Prop) : Prop := ∀ n, ∃ c, ∀ (L : w148367 n) e 𝔰, (w825663 L ℂ).det ≠ 0 → w943200 L e →
  w661643 L e 𝔰 → P c L e 𝔰
def v855993 : Prop := w301972 fun c _ L e 𝔰 => (∃ s : Finset _, s.card ≤ c ∧ ↑s ⊆ w247045 L e 𝔰 ∧ ∀ ω ∈ w247045 L e 𝔰, ∃ ω' ∈ s, ∀ b ∈ 𝔰, ω *ᵥ b = ω' *ᵥ b) ∧
  (∀ ν ∈ 𝔰, ν ≠ 0 → 𝔰 ≤ Submodule.span ℂ ((· *ᵥ ν) '' w247045 L e 𝔰)) ∧ 𝔰 ≤ Submodule.span ℂ (v728589 L e 𝔰)
def w970650 : Prop := w301972 fun _ _ L e 𝔰 => ∀ w231979 K a a', w939421 L e a → w939421 L e a' →
  (∀ ω ∈ w247045 L e 𝔰, ∃ τ ∈ w239167 K, ∃ g ∈ w300119 L e, w880135 L e 𝔰 w231979 τ ω (a' * g * a)) → w890150 L e w231979 K
def w059462 : Prop := w301972 fun _ _ L e 𝔰 => ∀ ω ∈ w247045 L e 𝔰, ∃ (m : ℕ) (ζ : ℂ) (h : _), 0 < m ∧ ζ ^ m = 1 ∧ e *ᵥ h = h ∧ (∀ b, e *ᵥ b ∈ v817048 L h) ∧
  ∀ g : w427199 _ ℂ, (∀ k, ∀ b ∈ wt L h k, e *ᵥ b = b → g *ᵥ b = ζ ^ k • b) → ∀ b ∈ 𝔰, g *ᵥ b = ω *ᵥ b
def w140276 : Prop := w301972 fun _ n L e 𝔰 => ∀ ω ∈ w247045 L e 𝔰, ∀ (K : w870640) (r : ℕ), FiniteDimensional ℚ K → 0 < r → (∀ i j, e i j ∈ K) →
  (∀ ν ∈ v728589 L e 𝔰, ∀ i, ν i ∈ K) → ∃ (l : ℕ) (_ : Fact l.Prime) (v : v921748 l) (τ : w509195) (a : w295602 n ℚ_[l]) (w231979 : _), ¬ l ∣ r ∧
    (∀ z ∈ K, z ∈ v.κ.range) ∧ v.v821721 τ ∧ v.κ ∘ a ∈ w231979 ∧ (∀ b, e *ᵥ b = b → ad L ℂ (v.κ ∘ a) *ᵥ b = 0 → b ∈ w231979) ∧
    ∃ g ∈ w300119 L e, w880135 L e 𝔰 w231979 τ ω g

section
variable {n l : ℕ} [Fact l.Prime] (L : w148367 n)
def w595371 (a : w295602 n ℚ_[l]) : w579530 n ℚ_[l] := LinearMap.ker (ad L ℚ_[l] a).mulVecLin
def w403459 (V : w579530 n ℚ_[l]) (v : w427199 n ℚ_[l]) : Prop := w954675 L v ∧ w732326 (‖(l : ℚ_[l])‖ ^ 2) (v - 1) ∧
  v - 1 ∈ NonUnitalAlgebra.adjoin ℚ_[l] (ad L ℚ_[l] '' V)
def w514675 (a : w295602 n ℚ_[l]) : Prop := ‖a‖ ≤ 1 ∧ (∀ b ∈ w595371 L a, ad L ℚ_[l] b ∈ Algebra.adjoin ℚ_[l] {ad L ℚ_[l] a}) ∧ ∃ f : Polynomial ℤ,
  f.Monic ∧ Polynomial.aeval (ad L ℚ_[l] a) f = 0 ∧ (f.map (Int.castRingHom (ZMod l))).Separable
def w071842 (π : w427199 n ℚ_[l]) (V : w579530 n ℚ_[l]) : Prop := w732326 1 π ∧ π * π = π ∧ πᵀ * w825663 L ℚ_[l] = w825663 L ℚ_[l] * π ∧
  LinearMap.range π.mulVecLin = V ∧ Lie.Sub L V
def w287700 (c : ℕ) (V T : w579530 n ℚ_[l]) (g : w427199 n ℚ_[l]) : Prop := ∀ x ∈ V, ∃ x₀ ∈ V ⊓ T, ‖x - x₀‖ ≤ (l : ℝ) ^ c * ‖g *ᵥ x - x‖
def w076561 (l : ℕ) [Fact l.Prime] (U : w508236 n) : w579530 n ℚ_[l] := Submodule.span ℚ_[l] (w827376 '' (U : Set (w295602 n ℚ)))
end
def w309057 (P : ∀ {n : ℕ} (_ : w148367 n) (l : ℕ) [Fact l.Prime], Prop) : Prop := ∀ n (L : w148367 n) (l : ℕ) [Fact l.Prime],
  (w715738 L).Nonempty → P L l
def w637285 : Prop := w309057 fun L l _ => ∀ (V : w579530 _ ℚ_[l]) (b : ℝ), ∀ a ∈ V, ∀ a' ∈ V, Lie.Sub L V → 1 ≤ b → ‖a‖ ≤ 1 →
  (∀ x ∈ V ⊓ w595371 L a, V ⊓ w595371 L a ≤ w595371 L x) →
  (∀ x ∈ V, ∃ z ∈ V, ‖z‖ ≤ b * ‖x‖ ∧ x - ad L ℚ_[l] a *ᵥ z ∈ w595371 L a) → b ^ 4 * ‖a' - a‖ ≤ ‖(l : ℚ_[l])‖ ^ 3 →
  ∃ v, w403459 L V v ∧ (V ⊓ w595371 L a).map v.mulVecLin = V ⊓ w595371 L a'
def w394847 : Prop := w309057 fun L l _ => ∀ (G : Type) [Group G] (ϱ : G →* w427199 _ ℚ_[l]) (G₀ : Subgroup G), (∀ g, w490593 L (ϱ g)) → G₀.index ≠ 0 →
  ∀ x ∈ Submodule.span ℚ_[l] {a | ∃ g, w435135 L (ϱ g) a}, ∀ ε > 0, ∃ g₀ ∈ G₀, ∃ δ > 0, ∀ g, w490593 L g → w732326 δ (g - ϱ g₀) →
    ∃ (a : _) (c : ℚ_[l]), w435135 L g (c • a) ∧ c ≠ 0 ∧ ‖a - x‖ < ε
def w334611 : Prop := w309057 fun L l _ => ∀ (a : w295602 _ ℚ_[l]) π V T' g g' (c : ℕ), w514675 L a → w071842 L π V → a ∈ w831843 L V → w287700 c V (w595371 L a) g →
  w732326 (‖(l : ℚ_[l])‖ ^ (c + 3)) (g - g') → T' ≤ V → (∀ x ∈ T', g' *ᵥ x = x ∧ T' ≤ w595371 L x) →
  finrank ℚ_[l] ↥(V ⊓ w595371 L a) ≤ finrank ℚ_[l] T' → ∃ v, w403459 L V v ∧ (V ⊓ w595371 L a).map v.mulVecLin = T'
def w883683 : Prop := w309057 fun {n} L l _ => n < l → ‖(w825663 L ℚ_[l]).det‖ = 1 → ∀ π (V : w579530 _ ℚ_[l]), w071842 L π V → (∃ x ∈ V, ¬ V ≤ w595371 L x) →
  ∃ x ∈ V, ∃ z ∈ V, ad L ℚ_[l] x *ᵥ z ≠ 0 ∧ IsNilpotent (ad L ℚ_[l] (ad L ℚ_[l] x *ᵥ z))
def w430145 : Prop := w309057 fun {n} L l _ => 2 * n < l → ‖(w825663 L ℚ_[l]).det‖ = 1 → ∀ (a : w295602 _ ℚ_[l]) π V g s, w514675 L a → w071842 L π V →
  a ∈ w831843 L V → w490593 L g → w490593 L s → (∀ x ∈ w595371 L a, g *ᵥ x = x ∧ s *ᵥ x = x) → w287700 0 ⊤ (w595371 L a) s → ¬ w287700 (2 * n) V (w595371 L a) g →
  ∃ Z ∈ V, IsNilpotent (ad L ℚ_[l] Z) ∧ let u := IsNilpotent.exp (ad L ℚ_[l] Z)
    w732326 (l ^ n) u ∧ w732326 (l ^ n) u⁻¹ ∧ w732326 1 (u⁻¹ * g * u) ∧ ¬ w732326 1 (u⁻¹ * s * u)

structure w255866 (D : w063846) (𝔱 : w508236 D.n) (B : ℕ) (a : w295602 D.n ℤ) (f : Polynomial ℤ) (d : ℕ) : Prop where
  ker : ∀ b, (b ∈ 𝔱 ↔ ad D.L ℚ (w684624 a) *ᵥ b = 0) ∧ (b ∈ 𝔱 → ad D.L ℚ b ∈ Algebra.adjoin ℚ {ad D.L ℚ (w684624 a)})
  w455305 : f.Monic ∧ f.natDegree ≤ D.n + 1 ∧ f.eval 0 = 0 ∧ Polynomial.aeval (ad D.L ℤ a) f = 0 ∧ ∀ z ∈ f.rootSet ℂ, ‖z‖ ≤ B
  w566004 : 0 < d ∧ d ≤ B ∧ (d : Polynomial ℤ) ∈ Ideal.span {f, f.derivative}
def w878625 : Prop := ∀ D : w063846, ∃ c : ℕ, ∀ 𝔱 x δ N, D.w668408 𝔱 x → D.w481399 𝔱 = 𝔱 → D.Hom D δ → w962158 N δ → (∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a) →
  ∃ a f d, w255866 D 𝔱 ((N + 2) ^ c) a f d
def w705103 : Prop := ∀ (D : w063846) 𝔱 B a f d w123008 B' a' f' d', w255866 D 𝔱 B a f d → w255866 D w123008 B' a' f' d' → finrank ℚ 𝔱 = finrank ℚ w123008
def w368920 {n : ℕ} (e : w427199 n ℂ) (𝔱 : w508236 n) : w579530 n ℂ := (v015092 𝔱).map e.mulVecLin
def w792789 : Prop := ∀ (D : w063846) U y e 𝔱 B a f d, D.v970510 U y → w107230 D U e → w255866 D 𝔱 B a f d → 𝔱 ≤ v657442 D U ⊔ D.w481399 U →
  Nonempty (w288919 D.L (v015092 𝔱)) ∧ w661643 D.L e (w368920 e 𝔱) ∧ w368920 e 𝔱 ≤ v015092 𝔱 ∧ w368920 e 𝔱 = w368920 e (𝔱 ⊓ v657442 D U) ∧
    let F := IntermediateField.adjoin ℚ (f.rootSet ℂ); (∀ i j, e i j ∈ F) ∧ ∀ ν ∈ v728589 D.L e (w368920 e 𝔱), ∀ i, ν i ∈ F
def w794137 : Prop := ∀ D : w063846, ∃ c : ℕ, ∀ 𝔱 x B a f d, D.w668408 𝔱 x → w255866 D 𝔱 B a f d → ∃ d', 0 < d' ∧ d' ≤ (B + 2) ^ c ∧
  ∀ (l : ℕ) [Fact l.Prime] (N : ℕ), ¬ l ∣ d' → 0 < N → N.Coprime l → ∃ (s : w427199 D.n ℚ) (q : ℕ) (A : w427199 D.n ℤ), D.Hom D s ∧
    (∀ b ∈ 𝔱, s *ᵥ b = b) ∧ q.Coprime (l * N) ∧ w962158 q s ∧ (q : ℚ) • (s - 1) = (N : ℚ) • w277309 A ∧ w287700 0 ⊤ (w076561 l 𝔱) (v734540 s)
def w046856 (Q : ℕ → ∀ {D : w063846} {C : D.v410370} {k y}, w878481 C k y → w508236 D.n → w295602 D.n ℤ → ℕ → Prop) : Prop := ∀ D : w063846, ∃ c : ℕ,
  ∀ k y (R : w878481 (S.C D) k y) U t B, (S.C D).w231743 k y → w997872 D y U t B → Q c R U t B
def w943397 : Prop := w046856 S fun c D C k y R U t B => ∀ p (v : w793557 p) (σ : w239167 k) E x w 𝔱 δ₀, v.σ = σ → w346609 C y U t v E x w 𝔱 δ₀ →
  ∃ (d : ℕ) (𝓑 : Finset ℕ), 0 < d ∧ d ≤ (B + E + 2) ^ c ∧ 2 ^ 𝓑.card ≤ E ∧ ∀ (l : ℕ) [Fact l.Prime] W, ¬ l ∣ d * p → l ∉ 𝓑 →
    w119390 p w W → w287700 c (w076561 l (v657442 D U)) ((w076561 l 𝔱).map W.mulVecLin) (R.ϱ l σ)
def w263970 {D : w063846} {C : D.v410370} {k y} (R : w878481 C k y) (U : w508236 D.n) (t : w295602 D.n ℤ) (e : w427199 D.n ℂ) (K : w870640) (N : ℕ) (s : w239167 k) : Prop :=
  0 < N ∧ ∀ p (v : w793557 p) (σ : w239167 k) E x w 𝔱 δ₀, v.σ = σ → ¬ p ∣ N → R.w915899 N σ s → w346609 C y U t v E x w 𝔱 δ₀ → w890150 D.L e (w368920 e 𝔱) K
def w920300 : Prop := w046856 S fun _ D _ k _ R U t _ => ∀ e (K : w870640) (G₀ : Subgroup (w239167 k)), w107230 D U e → FiniteDimensional ℚ K → G₀.index ≠ 0 →
  ∃ N, ∃ s ∈ G₀, w263970 R U t e K N s
def w164138 : Prop := ∀ f : ℕ, w046856 S fun c D C k y R U t B => ∀ e (K : w870640) [NumberField K] p (v : w793557 p) (σ : w239167 k) (E : ℕ) x w 𝔱 δ₀, w107230 D U e →
  finrank ℚ K ≤ f → v.σ = σ → w346609 C y U t v E x w 𝔱 δ₀ → w890150 D.L e (w368920 e 𝔱) K →
  ∃ N, w263970 R U t e K N σ ∧ (N : ℝ) ≤ (B + Real.log (p + E) + Real.log |(discr K : ℝ)| + 2) ^ c
def w894110 : Prop := ∀ D' : w063846, w046856 S fun c D C k y R U t _ => ∀ y' (R' : w878481 (S.C D') k y') U' β e e' ψ (K : w870640) p (v : w793557 p) (σ : w239167 k)
  (E d m : ℕ) x w 𝔱 δ₀, w767836 D' U' y' → v033979 ψ U U' β e e' → v.σ = σ → w346609 C y U t v E x w 𝔱 δ₀ → w890150 D.L e (w368920 e 𝔱) K → R'.w759782 σ p d →
  0 < m → (∀ (l : ℕ) [Fact l.Prime] (j : ℕ), ∀ a ∈ U, R'.ϱ l σ ^ (m * j) *ᵥ w827376 (β *ᵥ a) = w693447 β *ᵥ R.ϱ l σ ^ (m * j) *ᵥ w827376 a) →
  ∀ M, v080436 p M → ∃ x' w123008 δ, minpoly ℚ δ = minpoly ℚ δ₀ ∧ v261831 D y U t ((E + d) ^ c) x' w123008 δ ∧ w420888 ψ p ((E + d) ^ c) δ ∧ w346320 D K e w123008 ∧
    v155653 C v ((E + d) ^ c) M x' y ∧ v155653 C v ((E + d) ^ c) M y x'

def w049696 : Prop := Ext S → w210422 S
def w191393 : Prop := Ext S → w275183 S → w022171 S
def w105489 : Prop := Ext S → w101737 → w510712 S
def w164586 : Prop := w361079 → w101737 → w943397 S
def w951947 : Prop := w722121 → w275183 S → w101737 → w920300 S
def w002631 : Prop := w722121 → w101737 → w943397 S → w164138 S
def w901768 : Prop := w306800.w804866 S → w101737 → w894110 S
def w350914 : Prop := w101737 → w210422 S → w022171 S → w588463 S
def w422882 : Prop := w210422 S → w022171 S → w510712 S → w920300 S → w164138 S → w894110 S → w262011 S
theorem v769418 (a : w049696 S) (b : w191393 S) (c : w105489 S) (d : w164586 S) (e : w951947 S) (f : w002631 S) (g : w901768 S) (h : w350914 S)
    (i : w422882 S) (x : Ext S) (r : w275183 S) (t : w101737) : w588463 S ∧ w262011 S :=
  ⟨h t (a x) (b x r), i (a x) (b x r) (c x t) (e x.ar.2.1 r t) (f x.ar.2.1 t (d x.ar.2.2.2.2.2.2.2 t)) (g x.w265582.2.2.2.2.1 t)⟩
end w581521.w248003
