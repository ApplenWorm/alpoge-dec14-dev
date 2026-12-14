import P.M63424
import P.M46653

set_option autoImplicit false
noncomputable section
namespace w447820.w488775
open Filter Topology Metric MvPolynomial w955610
open Function (Injective Surjective Bijective)
open w265859.w056596 (E w022348 w912355)

def w142202 {ι : Type} (I : Ideal (MvPolynomial ι ℂ)) : Set (ι → ℂ) := {x | I ≤ w001567 ℂ x}
structure w664428 {ι κ : Type} [Fintype ι] [Fintype κ] (I : Ideal (MvPolynomial ι ℂ)) (J : Ideal (MvPolynomial κ ℂ)) (f : (ι → ℂ) → κ → ℂ)
    (N : ℕ) (w : MvPolynomial κ ℂ) : Prop where
  ne : w ∉ J
  maps : Continuous f ∧ Set.MapsTo f (w142202 I) (w142202 J)
  card : ∀ x ∈ w142202 J, eval x w ≠ 0 → {y ∈ w142202 I | f y = x}.Finite ∧ {y ∈ w142202 I | f y = x}.ncard = N
  lift : ∀ n a r (s : E n → κ → ℂ), w964983 s a r → (∀ z ∈ ball a r, s z ∈ w142202 J ∧ eval (s z) w ≠ 0) → ∃ σ : Fin N → E n → ι → ℂ,
    (∀ j, w964983 (σ j) a r) ∧ ∀ z ∈ ball a r, Injective (σ · z) ∧ Set.range (σ · z) = {y ∈ w142202 I | f y = s z}
  w225675 : ∀ P, ∃ Q, (P ∉ I → Q ∉ J) ∧ (∀ y ∈ w142202 I, eval y P = 0 → eval (f y) Q = 0) ∧
    ∀ x ∈ w142202 J, eval x w ≠ 0 → eval x Q = ∏ᶠ y ∈ {y ∈ w142202 I | f y = x}, eval y P
def w811979 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (I : Ideal (MvPolynomial ι ℂ)) (J : Ideal (MvPolynomial κ ℂ))
  (f : κ → MvPolynomial ι ℂ), I.IsPrime → IsIntegrallyClosed (MvPolynomial κ ℂ ⧸ J) → (∀ P, P ∈ J ↔ bind₁ f P ∈ I) →
  (∀ i, ∃ χ : Polynomial (MvPolynomial κ ℂ), χ.Monic ∧ χ.eval₂ (bind₁ f).toRingHom (X i) ∈ I) →
    ∃ N w, 0 < N ∧ w664428 I J (fun y k => eval y (f k)) N w
def w720146 : Prop := (∀ (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] I J (K : Ideal (MvPolynomial μ ℂ)) (f : (ι → ℂ) → κ → ℂ) g N N' w w',
    K.IsPrime → w664428 I J f N w → w664428 J K g N' w' → ∃ w'', w664428 I K (g ∘ f) (N' * N) w'') ∧
  ∀ (ι : Type) [Fintype ι] n I (f : (ι → ℂ) → E n) N w (s : E n → ι → ℂ) z, w664428 I ⊥ f N w → eval z w ≠ 0 → ContinuousAt s z →
    (∀ᶠ u in 𝓝 z, s u ∈ w142202 I ∧ f (s u) = u) → map s (𝓝 z) = 𝓝[w142202 I] s z
variable (S : w911996 ℂ)
abbrev t (x : S.ι → ℂ) : E S.n := x ∘ Sum.inl
structure w775528 (N e : ℕ) : Prop where
  le : S.d ≤ N ∧ 0 < e
  F : ∀ i, ∃ w, w664428 S.I S.I S.v987712^[i] (N ^ i) w
  T : ∀ i, ∃ w, w664428 S.I ⊥ (t S ∘ S.v987712^[i]) (e * N ^ i) w
  w972652 : ∃ C ≥ (1 : ℝ), ∀ i, ∀ y ∈ w142202 S.I, ‖y‖ ^ S.d ^ i ≤ C ^ S.d ^ i * ‖t S (S.v987712^[i] y)‖
def w696546 : Prop := ∀ S : w911996 ℂ, ∃ N e, w775528 S N e
def w189009 (P : w911996 ℂ → ℕ → Prop) : Prop := ∀ S N e, w775528 S N e → P S N
def w931005 (i : ℕ) (a : E S.n) (r : ℝ) {J : Type} (σ : J → E S.n → S.ι → ℂ) : Prop := (∀ j, w964983 (σ j) a r) ∧
  ∀ z ∈ ball a r, Injective (σ · z) ∧ ∀ j, σ j z ∈ w142202 S.I ∧ t S (S.v987712^[i] (σ j z)) = z
def w151962 (a : E S.n) (r : ℝ) (s : E S.n → S.ι → ℂ) : Prop := 0 < r ∧ w964983 s a r ∧ ∀ z ∈ ball a r, s z ∈ w142202 S.I ∧ t S (s z) = z
def w933413 : Prop := w189009 fun S N => ∀ P ∉ S.I, ∃ C : ℝ, ∀ i a (r δ : ℝ) (J : Type) [Fintype J] σ, 0 < δ → δ ≤ r → w931005 S i a r σ →
  (∀ j : J, ∃ z ∈ ball a (r - δ), eval (σ j z) P = 0) → (Fintype.card J : ℝ) ≤ C * (N / S.d) ^ i * (r / δ) ^ (2 * S.n)
def w459012 : Prop := w189009 fun S N => ∀ P ∉ S.I, ∃ W ∉ S.I, ∀ a r s, w151962 S a r s → (∀ z ∈ ball a r, eval (s z) W ≠ 0) → ∀ ε > (0 : ℝ), ∀ᶠ i in atTop,
  ∃ (m : ℕ) (σ : Fin m → E S.n → S.ι → ℂ), 3 * N ^ i ≤ 4 * m ∧ w931005 S i a (r / 32) σ ∧ ∀ j, ∀ z ∈ ball a (r / 32),
    S.v987712^[i] (σ j z) = s z ∧ ‖σ j z - σ j a‖ ≤ ε ∧ ∀ k ≤ i, eval (S.v987712^[k] (σ j z)) P ≠ 0
def w486039 (Q : S.R) (D : ℝ) : Prop := 1 ≤ D ∧ ∃ K : ℝ, ∃ w ∉ S.I, ∀ x ∈ w142202 S.I, eval x w ≠ 0 → ‖eval x Q‖ ≤ K * (1 + ‖x‖) ^ D
def w628812 : Prop := w189009 fun S _ => ∀ (a : E S.n) (ρ R : ℝ), 0 < ρ → ∃ C > (0 : ℝ), ∀ Q D (M : ℝ), w486039 S Q D →
  (∀ y ∈ w142202 S.I, t S y ∈ ball a ρ → ‖eval y Q‖ ≤ M) → ∀ y₀ ∈ w142202 S.I, ‖y₀‖ ≤ R → ‖eval y₀ Q‖ ≤ M * Real.exp (C * D)
def w176990 : Prop := w189009 fun S _ => ∃ Δ ∉ S.I, ∀ x ∈ w142202 S.I, eval x Δ ≠ 0 → ∀ V ∈ 𝓝[w142202 S.I] x, ∀ R : ℝ, ∃ C > (0 : ℝ), ∀ Q D, w486039 S Q D →
  ∀ y₀ ∈ w142202 S.I, ‖y₀‖ ≤ R → ∃ y ∈ V, y ∈ w142202 S.I ∧ ‖eval y₀ Q‖ ≤ ‖eval y Q‖ * Real.exp (C * D)
def w710748 : Prop := w189009 fun S N => ∀ w, w664428 S.I S.I S.v987712 N w → ∀ᶠ R : ℝ in atTop, ∃ C > (0 : ℝ), ∀ Q Q' D, w486039 S Q D →
  (∀ x ∈ w142202 S.I, eval x w ≠ 0 → eval x Q' = ∏ᶠ y ∈ {y ∈ w142202 S.I | S.v987712 y = x}, eval y Q) → w486039 S Q' (D * (N / S.d)) ∧
    ∀ y₀ ∈ w142202 S.I, ‖y₀‖ ≤ R → ∃ y₁ ∈ w142202 S.I, ‖y₁‖ ≤ R ∧ (‖eval y₀ Q‖ * Real.exp (-(C * D))) ^ N ≤ ‖eval y₁ Q'‖
def w499237 : Prop := w189009 fun S N => ∀ᶠ R : ℝ in atTop, ∃ C : ℝ, ∀ P : S.R, ∀ y₀ ∈ w142202 S.I, ‖y₀‖ ≤ R → ∀ a r s, w151962 S a r s → ∀ᶠ i in atTop, ∃ z ∈ ball a r,
  {y ∈ w142202 S.I | S.v987712^[i] y = s z}.Finite ∧ (∀ y ∈ w142202 S.I, S.v987712^[i] y = s z → ‖y‖ ≤ R) ∧ ∀ T > (0 : ℝ),
    ({y ∈ w142202 S.I | S.v987712^[i] y = s z ∧ ‖eval y P‖ < ‖eval y₀ P‖ * Real.exp (-(T * (P.totalDegree + 1)))}.ncard : ℝ) * T ≤ C * N ^ i
def v904517 (h : S.R) (i : ℕ) (a : E S.n) (r : ℝ) (s : E S.n → S.ι → ℂ) (a' : E S.n) (r' : ℝ) (s' : E S.n → S.ι → ℂ) (g : E S.n → E S.n) : Prop :=
  w964983 g a r ∧ ∀ z ∈ ball a r, g z ∈ ball a' (r' / 8) ∧ S.v987712^[i] (s' (g z)) = s z ∧ ∀ k ≤ i, eval (S.v987712^[k] (s' (g z))) h ≠ 0
def v667774 (N : ℕ) (h : S.R) (a : E S.n) (r : ℝ) (s : E S.n → S.ι → ℂ) (a' : E S.n) (r' : ℝ) (s' : E S.n → S.ι → ℂ) : Prop :=
  ∀ π > 0, ∃ c : ℕ, ∃ᶠ i in atTop, π ∣ i ∧ ∃ (m : ℕ) (g : Fin m → E S.n → E S.n), N ^ i ≤ c * m ∧ (∀ j, v904517 S h i a r s a' r' s' (g j)) ∧
    ∀ z ∈ ball a r, Injective (g · z)
def w446486 : Prop := w189009 fun S N => ∀ h ∉ S.I, ∃ a r s, w151962 S a r s ∧ (∀ z ∈ ball a r, s z ≠ 0 ∧ map s (𝓝 z) = 𝓝[w142202 S.I] s z) ∧ v667774 S N h a r s a r s
def w631695 : Prop := ∀ n (a : E n) (r : ℝ) (g : E n → E n), 0 < r → w964983 g a r → Set.MapsTo g (ball a r) (ball a (r / 8)) →
  (∀ z ∈ ball a (r / 4), ‖fderiv ℂ g z‖ ≤ 1 / 2 ∧ ∀ z' ∈ ball a (r / 4), ‖g z - g z'‖ ≤ ‖z - z'‖ / 2) ∧ ∃ p ∈ ball a (r / 8), g p = p
def w277387 : Prop := w189009 fun S N => ∀ h a r s π g₀ p, w151962 S a r s → v667774 S N h a r s a r s → 0 < π → v904517 S h π a r s a r s g₀ → p ∈ ball a r → g₀ p = p →
  ∀ q : E S.n → ℂ, AnalyticAt ℂ q p → (∀ᶠ x in 𝓝 p, (∃ i g, v904517 S h (π * i) a r s a r s g ∧ g p = x) → q x = 0) → q =ᶠ[𝓝 p] 0
def w424917 : Prop := w696546 → w446486 → w631695 → w600981 → w277387 → w912355

end w447820.w488775
