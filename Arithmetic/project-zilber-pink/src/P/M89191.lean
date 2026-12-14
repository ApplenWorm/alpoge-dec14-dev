import P.M26497
import P.M24435
import P.M57200

set_option autoImplicit false
noncomputable section
namespace w399838.w909238
open w581521 w581521.w063846 MvPolynomial Filter Topology Metric
open w810138 (w478944)
open w810138.F (w357546)
open w299695 (w981314 w042895)

def w915899 {B μ : Type} (X : Set B) (p : B → μ → ℂ) : Set (μ → ℂ) := {x | ∃ y ∈ X, ∃ s : ℂ, s ≠ 0 ∧ x = s • p y}
def v644959 {κ μ : Type} (a : μ → MvPolynomial κ ℂ) (x : κ → ℂ) : μ → ℂ := fun m => eval x (a m)
section
variable {B κ μ : Type} (X : Set B) (θ : B → κ → ℂ)
def v601406 (p : B → μ → ℂ) : Prop := ∀ x ∈ X, p x ≠ 0 ∧ ∃ (t : κ) (e : ℕ) (P : κ → MvPolynomial μ ℂ), (∀ i, (P i).IsHomogeneous e) ∧
  eval (p x) (P t) ≠ 0 ∧ ∀ y ∈ X, (∀ i, θ y i * eval (p y) (P t) = θ y t * eval (p y) (P i)) ∧ (eval (p y) (P t) ≠ 0 → θ y t ≠ 0)
def w153461 (K : Set ℂ) (w ω : ℕ) (W : Set B) : Prop := ∀ c : Fin (w + 2) → κ, ∃ Q, Q ≠ 0 ∧ w042895 K ω Q ∧ ∀ y ∈ W, eval (θ y ∘ c) Q = 0
end
structure w767388 {κ μ : Type} [Fintype κ] (Y : Set (κ → ℂ)) (Y' : Set (μ → ℂ)) (k : ℕ) (a : μ → MvPolynomial κ ℂ) : Prop where
  hom : ∀ m, (a m).IsHomogeneous k
  im : v644959 a '' Y = Y'
  inj : ∀ x ∈ Y, ∀ x' ∈ Y, w478944 (v644959 a x) (v644959 a x') → w478944 x x'
  w729444 : ∀ x ∈ Y, ∀ w : κ → ℂ, (∀ G ∈ vanishingIdeal ℂ Y, ∑ i, eval x (pderiv i G) * w i = 0) →
    (∀ m, ∑ i, eval x (pderiv i (a m)) * w i = 0) → w = 0
section
variable {N : ℕ} {μ : Type} [Fintype μ] (Ω : Set (Fin N → ℂ)) (p : (Fin N → ℂ) → μ → ℂ)
def w141077 : Prop := ∀ v ∈ Ω, ∀ q₀, w478944 (p v) q₀ → ∃ Ψ : (μ → ℂ) → Fin N → ℂ, AnalyticAt ℂ Ψ q₀ ∧
  (∀ᶠ q in 𝓝 q₀, q ∈ w915899 Ω p → w478944 (p (Ψ q)) q) ∧ ∀ᶠ z in 𝓝 (v, q₀), w478944 (p z.1) z.2 → Ψ z.2 = z.1
def v111648 : Prop := ∀ v ∈ Ω, ∀ v' ∈ Ω, w478944 (p v) (p v') → ∃ g, AnalyticOnNhd ℂ g Ω ∧ g v = v' ∧ ∀ w ∈ Ω, g w ∈ Ω ∧ w478944 (p w) (p (g w))
def w835845 : Prop := ∀ u : ℂ → μ → ℂ, DifferentiableOn ℂ u (ball 0 1) → (∀ t ∈ ball (0 : ℂ) 1, u t ∈ w915899 Ω p) → ∀ v ∈ Ω,
  w478944 (p v) (u 0) → ∃ y : ℂ → Fin N → ℂ, y 0 = v ∧ DifferentiableOn ℂ y (ball 0 1) ∧ ∀ t ∈ ball (0 : ℂ) 1, y t ∈ Ω ∧ w478944 (p (y t)) (u t)
end
def w558999 (P : ∀ (D : w063846) (_ : ℕ) (κ μ : Type) [Fintype κ] [Fintype μ], (w295602 D.n ℝ → κ → ℂ) → ℕ → (μ → MvPolynomial κ ℂ) → Prop) : Prop :=
  w911354 fun D M κ _ θ => ∀ (μ : Type) [Fintype μ] k (a₀ : μ → MvPolynomial κ ℂ), 0 < k → (∀ m, (a₀ m).IsHomogeneous k) →
    v601406 D.X θ (fun y => v644959 a₀ (θ y)) → P D M κ μ θ k a₀

def w995890 : Prop := w911354 fun D _ _ _ θ => ∀ c : v783488.w122178 D, AnalyticOnNhd ℂ (fun v => θ (c.pt v)) c.Ω ∧ w141077 c.Ω (fun v => θ (c.pt v)) ∧
  v111648 c.Ω fun v => θ (c.pt v)
def w534564 : Prop := ∀ N (κ μ : Type) [Fintype κ] [Fintype μ] (Ω : Set (Fin N → ℂ)) (θ : (Fin N → ℂ) → κ → ℂ) k
  (a₀ : μ → MvPolynomial κ ℂ), IsOpen Ω → AnalyticOnNhd ℂ θ Ω → w141077 Ω θ → 0 < k → (∀ m, (a₀ m).IsHomogeneous k) →
  v601406 Ω θ (fun v => v644959 a₀ (θ v)) → w767388 (w915899 Ω θ) (w915899 Ω fun v => v644959 a₀ (θ v)) k a₀ ∧
    ∀ a, w767388 (w915899 Ω θ) (w915899 Ω fun v => v644959 a₀ (θ v)) k a → w141077 Ω fun v => v644959 a (θ v)
def w646023 : Prop := ∀ N (μ : Type) [Fintype μ] (Ω : Set (Fin N → ℂ)) (p : (Fin N → ℂ) → μ → ℂ), IsOpen Ω → w141077 Ω p → v111648 Ω p → w835845 Ω p
def w854589 : Prop := ∀ N (μ : Type) [Fintype μ] (Ω : Set (Fin N → ℂ)) (f : ℂ × (Fin N → ℂ) → μ → ℂ), IsOpen Ω → Bornology.IsBounded Ω →
  DifferentiableOn ℂ f (ball 0 1 ×ˢ Ω) → w835845 Ω (fun v => f (0, v)) →
  (∀ v ∈ Ω, f (0, v) ≠ 0 ∧ ∀ t ∈ ball (0 : ℂ) 1, f (t, v) ∈ w915899 Ω fun v => f (0, v)) →
    ∀ v ∈ Ω, ∃ c : ℂ, deriv (fun t => f (t, v)) 0 = c • f (0, v)
def w513712 : Prop := ∀ (σ : Type) [Fintype σ] R (S : (σ → ℂ) → Prop) b (P Q : MvPolynomial σ ℂ), w671894 R S → S b →
  (∀ m, IsAlgebraic ℚ (P.coeff m) ∧ IsAlgebraic ℚ (Q.coeff m)) → Transcendental ℚ (eval b P / eval b Q) →
  ∃ c : ℂ → σ → ℂ, c 0 = b ∧ DifferentiableOn ℂ c (ball 0 1) ∧ (∀ t ∈ ball (0 : ℂ) 1, S (c t)) ∧
    deriv (fun t => eval (c t) P / eval (c t) Q) 0 ≠ 0
def w176990 : Prop := ∀ (σ : Type) [Fintype σ] R (S : (σ → ℂ) → Prop) (P : MvPolynomial σ ℂ), w524132 R → Fintype.card σ ≤ R → w671894 R S →
  P.totalDegree ≤ R → (∀ x, S x → w436018 ℂ (A 9 R) x → eval x P = 0) → ∀ x, S x → eval x P = 0
def w933428 : Prop := w558999 fun D _ κ μ _ _ θ k a₀ => ∀ R, w524132 R → Fintype.card κ ≤ R → Fintype.card μ ≤ R → k ≤ R →
  w671894 R (· ∈ w915899 D.X θ) → w671894 R (· ∈ w915899 D.X fun y => v644959 a₀ (θ y)) → ∃ a : μ → MvPolynomial κ ℂ,
    (∀ m, (a m).IsHomogeneous k ∧ v071449 (A 90 R) (a m)) ∧ ∀ y ∈ D.X, w478944 (v644959 a₀ (θ y)) (v644959 a (θ y))
structure w122178 (D : w063846) {κ : Type} {r : ℕ} (θ : w295602 D.n ℝ → κ → ℂ) (θ' : Fin r → w196953 D.L D.y₀ → ℂ) (Θ : w295602 D.n ℝ → Fin r → ℂ) (k l : ℕ)
    (a : Fin r × Fin r → MvPolynomial κ ℂ) : Prop where
  cone : ∀ y ∈ D.X, v439092 D.L D.y₀ θ' {y} = w915899 {y} Θ
  hom : 0 < k ∧ ∀ m, (a m).IsHomogeneous k
  par : ∀ y ∈ D.X, w478944 (fun m : Fin r × Fin r => Θ y m.1 * Θ y m.2 ^ l) (v644959 a (θ y))
  inv : v601406 D.X θ Θ
def w763814 : Prop := ∀ (D : w063846) M k₀ n (θ : w295602 D.n ℝ → Fin n → ℂ) r θ' R ζ, 0 < M → 3 ∣ M → w240050.w053045 M k₀ θ → w524132 R → k₀ ≤ R →
  v827334 D.L D.y₀ (r := r) θ' M R ζ → ∃ Θ k a, k ≤ R ∧ w122178 D θ θ' Θ k (k₀ - 1) a ∧ v601406 D.X θ (fun y => v644959 a (θ y)) ∧
    w671894 (A 9 R) (· ∈ w915899 D.X fun y => v644959 a (θ y))
def w446624 : Prop := ∀ (B κ ν : Type) [Fintype κ] [Fintype ν] (θ : B → κ → ℂ) (K K' : IntermediateField ℚ ℂ) (w ω k b : ℕ) (W : Set B)
  (g : ν → Fin (w + 2) → MvPolynomial κ ℂ), K ≤ K' → K.relrank K' ≤ b → Fintype.card κ ≤ b → Fintype.card ν ≤ b → w ≤ b → k ≤ b →
  16 ≤ b → w153461 θ K' w ω W → (∀ j i, (g j i).IsHomogeneous k ∧ ∀ m, (g j i).coeff m ∈ K') →
    ∃ P, P ≠ 0 ∧ w042895 K (w731930 2 b * (ω + 1) ^ b) P ∧ ∀ y ∈ W, ∀ j, eval (v644959 (g j) (θ y)) P = 0
def w711017 : Prop := ∀ (D : w063846) (κ : Type) [Fintype κ] r θ θ' Θ k l a, w122178 D (κ := κ) (r := r) θ θ' Θ k l a → ∀ Y w ω,
  w810138.F.w989219 D.X (w357546 θ) Y → w153461 Θ Set.univ w ω Y → ∃ ω', w153461 θ Set.univ w ω' Y
def w028134 (D : w063846) (M : ℕ) {κ : Type} [Fintype κ] (θ : w295602 D.n ℝ → κ → ℂ) (ζ : ℂ) (C : ℕ → ℕ → ℕ) (k : ℕ) : Prop :=
  ∀ Γ, D.w499190 M ≤ Γ → Γ ≤ D.w499190 1 → ∀ V, v556251 D.L D.y₀ Γ V → (∃ δ, w981314 D.X θ Set.univ δ V) ∧
  ∀ (δ d e : ℕ) (K : IntermediateField ℚ ℂ), 0 < e → v715206 d K → ζ ∈ K → w981314 D.X θ K δ V →
    {W | w061664 D.L D.y₀ Γ V W}.Finite ∧ ∃ ω : ℕ, (ω : ℝ) ≤ C δ e * (d : ℝ) ^ (1 / (e : ℝ)) ∧
      {W | w061664 D.L D.y₀ Γ V W}.ncard ≤ ω ∧ ∀ W, w061664 D.L D.y₀ Γ V W →
        (∃ w ≤ Fintype.card κ, W ⊆ D.X ∧ w153461 θ K w ω W ∧ ∀ Z, W ⊆ Z →
          (∀ Y ⊆ Z, w810138.F.w989219 D.X (w357546 θ) Y → ∃ ω', w153461 θ Set.univ w ω' Y) → v005280 D.L D.y₀ Γ W Z) ∧
        ∃ S, IsLeast {S | w733592 D.L D.y₀ Γ S ∧ W ⊆ S} S ∧ w571007 D.L D.y₀ Γ ((C δ 1 * d : ℝ) ^ k) S
def w441581 : Prop := w911354 fun D M κ _ θ => ∀ ζ b C, IsAlgebraic ℚ ζ → w810138.F.Spec D.X θ (F.w979849 D M) (F.w862013 D M) (F.w707236 D M) ζ →
  F.w704127 D M θ b C → F.w260641 D M θ b → 16 ≤ b → Fintype.card κ ≤ b →
    w028134 D M θ ζ (fun δ e => (w731930 3 b * (C (δ + 1) (16 * b * e) + 1)) ^ 8) (8 * b)
def w868753 : Prop := ∀ (D : w063846) M (κ : Type) [Fintype κ] r θ θ' Θ k l a (ζ ζ' : ℂ) b C C' w568087, w122178 D (κ := κ) (r := r) θ θ' Θ k l a →
  16 ≤ b → Fintype.card κ ≤ b → r ≤ b → k ≤ b → w123946 b ζ → IsAlgebraic ℚ ζ' → (∀ m i, (a m).coeff i ∈ IntermediateField.adjoin ℚ {ζ}) →
  w028134 D M θ ζ C w568087 → (∀ δ e, w731930 3 b * (C (k * δ) (b * e) + C (k * δ) 1 + 1) ^ b ≤ C' δ e) → v475981 D.L D.y₀ θ' M ζ' C' w568087
def w431694 : Prop := ∀ n (L : w148367 n), ∀ J ∈ w715738 L, ∀ J' ∈ v202846 L J, ∀ M R r (θ : Fin r → w196953 L J → ℂ) ζ, v827334 L J θ M R ζ →
  ∃ θ' : Fin r → w196953 L J' → ℂ, v827334 L J' θ' M R ζ ∧ ∀ c k, v475981 L J' θ' M ζ c k → v475981 L J θ M ζ c k
def w424917 : Prop := F.w007567 → K.w663842 → K.w879633 → w441581 → w431694 → w763814 → w933428 → w868753 → ∀ F, w290201 F → v274497

end w399838.w909238
