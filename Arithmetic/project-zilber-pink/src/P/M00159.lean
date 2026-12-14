import P.M95060
import P.M24506
import P.M05918
import P.M33457
import P.M02216
import P.M94563
import P.M34023
import P.M70019
import P.M19929

set_option autoImplicit false
noncomputable section
namespace w399838.B
open Matrix w581521 MvPolynomial
open w174642 (v748001)
open w810138 (w300491 v460876 Lie w529675 w499241 w814753 w006465 w217070 w478944 v354052 w816164 w668408 w102747)
open w299695 (w524132 E w042895 w350593)
open w299695.U (Sub w348806 v080436 w999641)
open w926680 (w775528 w385834 w801339)

section
variable {D : w063846} {g m : ℕ} (c : v748001 D.L D.y₀ g m) (τ : w295602 D.n ℝ → w300491 g)
def w623087 (D : w063846) (R : ℕ) : Prop := w524132 R ∧ v721114 D.L R ∧ ∃ y ∈ D.X, ∀ i, |y i| ≤ R
def w925012 : Prop := ∀ x ∈ D.X, c.w878349 (τ x) x
def w830890 (q : ℕ) : Prop := ∀ y ∈ D.X, ∀ v ∈ D.pp y, (c.w687699 ℝ v ^ 2).trace = q * (v ⬝ᵥ w825663 D.L ℝ *ᵥ v)
def v261831 (D : w063846) (y : w295602 D.n ℝ) (u : Fin D.n → w295602 D.n ℚ) : Prop := y ∈ D.X ∧ (∀ k l, ad D.L ℚ (u k) *ᵥ u l = 0) ∧
  y ∈ Submodule.span ℝ (Set.range fun k => w729349 (u k))
def w594461 (γ : w473129 D.n) (δ : w810138.w467740 g) : Prop := γ ∈ D.w499190 3 ∧ ∀ x ∈ D.X, τ (v089970 γ x) = w810138.v089970 δ.1 (τ x)
def w156585 (M : ℕ) (Λ : Subgroup (w473129 D.n)) : Prop := (∀ γ, γ ∈ Λ ↔ ∃ δ ∈ w006465 g M, w594461 τ γ δ) ∧
  ∀ δ ∈ w006465 g M, ∀ x ∈ D.X, ∀ x' ∈ D.X, τ x' = w810138.v089970 δ.1 (τ x) → ∃ γ, w594461 τ γ δ
def w283547 (D : w063846) (f : w196953 D.L D.y₀ → ℂ) : Set (w295602 D.n ℝ) := {x ∈ D.X | ∀ B, w012146 D.L D.y₀ x B → f B = 0}
def w434890 (g R : ℕ) : Prop := ∃ c : ℝ, 0 < c ∧ c⁻¹ ≤ R ∧ ∀ σ ∈ w499241 g, ∃ γ : w810138.w467740 g, v354052 c (w810138.v089970 γ.1 σ)
def v996760 {A κ : Type} (X : Set A) (θ : A → κ → ℂ) (Δ : ℕ) : Prop := ∀ (U : Submodule ℂ (κ → ℂ)) (F P : Finset A),
  (∀ x ∈ X, θ x ∈ U → ∃ y ∈ F, y ∈ X ∧ w478944 (θ y) (θ x)) →
  (∀ x ∈ P, x ∈ X ∧ θ x ∈ U ∧ ∀ x' ∈ P, w478944 (θ x) (θ x') → x = x') → P.card ≤ Δ
def w932892 (M a : ℕ) (S V : Set (w300491 g)) : Prop := w810138.v556251 (w810138.w500648 M) V ∧ ∀ Y, Sub M Y → Y ⊆ S → ¬ Y ⊆ V →
  ∃ Θ, w042895 Set.univ a Θ ∧ (∃ σ ∈ Y, eval (w814753 M σ) Θ ≠ 0) ∧ ∀ σ ∈ Y ∩ V, eval (w814753 M σ) Θ = 0
def w923175 (M ω : ℕ) (V : Set (w300491 g)) : Prop := {W | w348806 M V W}.Finite ∧ {W | w348806 M V W}.ncard ≤ ω ∧
  ∀ W, w348806 M V W → w350593 Set.univ M ω W
end
def w189009 (P : ∀ (D : w063846) {g m : ℕ}, v748001 D.L D.y₀ g m → ℕ → Prop) : Prop :=
  ∀ (D : w063846) g m (c : v748001 D.L D.y₀ g m) R, w623087 D R → w781627 c R → P D c R

def w013658 : Prop := ∀ (a b : Type) [Fintype a] [Fintype b] R (A : Matrix a b ℚ), w524132 R → Fintype.card a ≤ R → Fintype.card b ≤ R →
  (∀ i j, w384056 R (A i j)) → ∃ G : Matrix b a ℚ, A * G * A = A ∧ ∀ i j, w384056 (E 1 R) (G i j)
def w775030 : Prop := ∀ D R, w623087 D R → ∃ y u, v261831 D y u ∧ ∀ k i, w384056 (E 5 R) (u k i)
def w431272 : Prop := w013658 → w775030
def w294052 : Prop := w189009 fun D _ _ _ R => ∃ g m, ∃ (c : v748001 D.L D.y₀ g m) (q : ℕ), 0 < q ∧ q ≤ E 8 R ∧ w781627 c (E 8 R) ∧ w830890 c q
def w541304 : Prop := w013658 → w775030 → w294052
def w962713 : Prop := w189009 fun D _ _ c R => ∀ q τ, 0 < q → w830890 c q → w925012 c τ → ∃ B ≤ E 3 R, w775528 D 1 c.ρ τ B q
def w359537 : Prop := w013658 → w962713
def w277387 : Prop := w189009 fun _ g _ c R => ∃ N ≤ E 16 R, w810138.v699124 (c.v674267 : Set (v460876 g ℚ)) N
def w973852 : Prop := w189009 fun D g _ c R => w434890 g R → ∀ τ, w925012 c τ → ∃ N, 0 < N ∧ N ≤ E 20 R ∧ ∀ δ : w810138.w467740 g, w217070 N δ.1 1 →
  ∀ x ∈ D.X, ∀ x' ∈ D.X, τ x' = w810138.v089970 δ.1 (τ x) → ∃ γ, w594461 τ γ δ
def w264408 : Prop := w013658 → w277387 → w299695.w568835 → w973852
def w660895 : Prop := ∀ D g r τ (B q N R : ℕ) Λ, w623087 D R → w775528 (g := g) D 1 r τ B q → w434890 g R → g ≤ R → B ≤ R → q ≤ R → 0 < N → N ≤ R →
  (∀ γ ∈ Λ, w323984 D.L D.y₀ γ) → (∀ γ δ, w217070 N δ.1 1 → w594461 τ γ δ → γ ∈ Λ) → v185394 D.L D.y₀ Λ (E 12 R)

def w510500 : Prop := ∀ D g r τ (B q : ℕ) y u, w775528 (g := g) D 1 r τ B q → v261831 D y u → ∃ 𝒥, w385834 D 1 τ (2 * q) 1 𝒥
def w512818 : Prop := ∀ g M 𝒯, w816164 g M 𝒯 → w801339 g M (8 * M ^ 2 * (Fintype.card (w529675 g M)).factorial) ∧
  ∀ δ : w810138.w467740 g, w217070 (2 * M ^ 2) δ.1 1 → δ ∈ w006465 g M
def w262357 : Prop := ∀ D : w063846, ∀ Γ ≤ D.w499190 1, ∀ k Z, (∃ f, w232148 D.L D.y₀ Γ k f ∧ Z = w283547 D f) ↔
  ∃ f, D.w750543 f ∧ v568754.w403676 D Γ k f ∧ w964983.w488775 D k f ∧ Z = {x ∈ D.X | f x = 0}
def w558847 (P : ∀ (D : w063846) {g m : ℕ}, v748001 D.L D.y₀ g m → (w295602 D.n ℝ → w300491 g) → ℕ → Subgroup (w473129 D.n) → ℕ → ℕ → Prop) : Prop :=
  ∀ (D : w063846) g m (c : v748001 D.L D.y₀ g m) τ M 𝒯 Λ p b 𝒥, w925012 c τ → w816164 g M 𝒯 → 3 ∣ M → w156585 τ M Λ → 0 < p → 0 < b → Even b →
    w801339 g M b → w385834 D 1 τ p 1 𝒥 → P D c τ M Λ p b
def w557881 : Prop := w558847 fun D g _ _ τ M Λ p b => ∀ ω W, w350593 Set.univ M ω W → v468098 D.L D.y₀ Λ (p * b * (ω + 4 ^ g)) {x ∈ D.X | τ x ∈ W}
def w105756 : Prop := w262357 → w557881
def w857263 : Prop := w558847 fun D _ _ c τ M Λ _ b => ∀ k f, w232148 D.L D.y₀ Λ k f →
  ∃ u, v805736.w011028 (w810138.v232593 c.v674267) M (2 * b * k) u ∧ ∀ x ∈ D.X, u (τ x) = 0 ↔ x ∈ w283547 D f
def w408680 : Prop := w262357 → w857263

def w811979 : Prop := ∀ g M b₀ b₁ b N (𝔥 : Lie g) σ, w299695.w767388 g M b₀ → w299695.w337895 g M b₁ → b₀ ≤ b → b₁ ≤ b →
  w299695.w509102 g (1 / w810138.N.v040221 g) b → w668408 𝔥 σ → w810138.v699124 (𝔥 : Set (v460876 g ℚ)) N → N ≤ b → v996760 (w810138.v232593 𝔥) (w814753 M) (E 2 b)
def w713486 : Prop := w299695.w844193 → w510821.w549130 → w811979
def w655437 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) (h : MvPolynomial κ ℂ) Δ, (∃ x ∈ X, eval (θ x) h ≠ 0) →
  v996760 X θ Δ → let G := fun b (u : A → ℂ) => v568754.v990159 (Sum.elim (fun _ => 1) fun _ : Unit => b) (fun x => Sum.elim (θ x) fun _ => u x) X
  let Ok := fun b (u : A → ℂ) => (∀ x ∈ X, ∀ x' ∈ X, ∀ s : ℂ, θ x' = s • θ x → u x' = s ^ b * u x) ∧
    (∃ C : ℝ, ∀ x ∈ X, ‖u x‖ ≤ C * ‖θ x‖ ^ b) ∧ (vanishingIdeal ℂ (G b u)).IsPrime ∧
    ∀ z ∈ zeroLocus ℂ (vanishingIdeal ℂ (G b u)), eval (z ∘ Sum.inl) h ≠ 0 → z ∈ G b u
  ∃ (d : ℕ) (S : Matrix (Fin d) κ ℂ), (∀ k (P : MvPolynomial (Fin d) ℂ), P.IsHomogeneous k → (∀ x ∈ X, eval (S *ᵥ θ x) P = 0) → P = 0) ∧
    ∀ b u, Ok b u → ∃ Q : Polynomial (MvPolynomial (Fin d) ℂ), Q.Monic ∧ Q.natDegree ≤ Δ ∧
      (∀ j, (Q.coeff j).IsHomogeneous ((Q.natDegree - j) * b)) ∧ ∀ x ∈ X, Q.eval₂ (eval (S *ᵥ θ x)) (u x) = 0
def w062083 : Prop := Z.w063370 → w655437
def w902187 : Prop := ∀ g M (𝔥 : Lie g) σ Δ, v080436 g M → w668408 𝔥 σ → v996760 (w810138.v232593 𝔥) (w814753 M) Δ →
  let S := w810138.w059429 (w006465 g M) (w810138.v232593 𝔥)
  (∃ Z, w350593 Set.univ M Δ Z ∧ w348806 M Z S) ∧ ∀ b u, v805736.w011028 (w810138.v232593 𝔥) M b u →
    w932892 M (Δ * b) S (w810138.w059429 (w006465 g M) {σ ∈ w810138.v232593 𝔥 | u σ = 0})
def w931355 : Prop := w655437 → w902187
def w155607 : Prop := ∀ g M, 0 < M → w299695.w499190 g ∣ M → v080436 g M ∧ w299695.w337895 g M (E 23 M) ∧
  ∀ δ (V : Set (w300491 g)), w350593 Set.univ M δ V → w923175 M (ack 8 (δ + M + 3)) V
def w980537 : Prop := ∀ g M a (C : ℕ → ℕ) (S V : Set (w300491 g)), v080436 g M → Monotone C → (∀ x, x ≤ C x) →
  (∀ δ (V : Set (w300491 g)), w350593 Set.univ M δ V → w923175 M (C δ) V) → Sub M S → w350593 Set.univ M a S → V ⊆ S → w932892 M a S V →
    w923175 M (C^[g ^ 2 + 2] a ^ (g ^ 2 + 2)) V

def w868753 : Prop := ∀ (D : w063846) g m (c : v748001 D.L D.y₀ g m) τ M Λ (a w F : ℕ → ℕ), w925012 c τ → v080436 g M → w156585 τ M Λ → Monotone a →
  (∀ x, x ≤ w x) → (∀ ω W, w350593 Set.univ M ω W → v468098 D.L D.y₀ Λ (w ω) {x ∈ D.X | τ x ∈ W}) →
  (∀ k f, w232148 D.L D.y₀ Λ k f → w932892 M (a k) (w810138.w059429 (w006465 g M) (w810138.v232593 c.v674267)) (w810138.w059429 (w006465 g M) (τ '' w283547 D f))) →
  (∀ δ, ∀ V ⊆ w810138.w059429 (w006465 g M) (w810138.v232593 c.v674267), w932892 M (a δ) (w810138.w059429 (w006465 g M) (w810138.v232593 c.v674267)) V → w923175 M (F δ) V) →
    w931419 D.L D.y₀ Λ fun δ => w (F δ)
def w645653 : Prop := ∀ (D : w063846) Γ, v724242 D.L D.y₀ Γ → w810138.F.w937705 D.X (v568754.w296653 D Γ) ∧ v006856 D.L D.y₀ Γ
def w564513 : Prop := ∀ (D : w063846) (Γ₀ Λ : Subgroup (w473129 D.n)) i δ V, v185394 D.L D.y₀ Γ₀ i → Γ₀ ≤ Λ → Λ ≤ D.w499190 1 →
  (∀ γ ∈ Λ, ∀ β ∈ Γ₀, γ * β * γ⁻¹ ∈ Γ₀) → v468098 D.L D.y₀ Γ₀ δ V →
    (∀ γ ∈ Λ, v468098 D.L D.y₀ Γ₀ δ (v089970 γ '' V)) ∧ v468098 D.L D.y₀ Λ (i ^ 2 * δ) (w059429 Λ V)
def w950072 : Prop := ∀ (D : w063846) Λ Γ R (C : ℕ → ℕ), w524132 R → v185394 D.L D.y₀ Λ R → v185394 D.L D.y₀ Γ R → Monotone C →
  w931419 D.L D.y₀ Λ C → w931419 D.L D.y₀ Γ fun δ => E 1 (C (E 1 (δ + R)) + R)
def w447028 : Prop := w645653 → w564513 → w950072
def w424917 : Prop := w775030 → w294052 → w962713 → w277387 → w973852 → w660895 → w510500 → w512818 → w557881 → w857263 → w811979 → w902187 → w155607 → w980537 → w868753 → w950072 →
  w299695.w101002 → w299695.w568835 → w434534

end w399838.B
