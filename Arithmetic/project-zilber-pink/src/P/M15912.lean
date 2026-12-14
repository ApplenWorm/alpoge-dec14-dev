import P.M96394
import P.M20087

set_option autoImplicit false
noncomputable section
namespace w228282.w642562
open Matrix Complex NumberField
open w230523 (w221971 v407895 w142498 w011396 v099498 w062698 w385834 w750543 w971331 w755921 w470615 Dual)

section
variable {κ : Type} [Fintype κ]
def w547448 (v : κ → ℂ) (t : ℝ) : Prop := ∃ (K : w870640) (_ : NumberField K) (x : κ → K) (s : ℂ), s ≠ 0 ∧ x ≠ 0 ∧
  (∀ i, v i = s * x i) ∧ Height.logHeight x = t * Module.finrank ℚ K
def w851393 (v : κ → ℂ) : Prop := ∃ t, w547448 v t
def w958879 (v : κ → ℂ) : ℝ := sInf {t | w547448 v t}
end
def v019152 : Prop := (∀ (κ : Type) [Fintype κ] (v : κ → ℂ), (∀ t, w547448 v t → w958879 v = t ∧ 0 ≤ t) ∧
    (w851393 v ↔ v ≠ 0 ∧ ∀ i j, IsAlgebraic ℚ (v i / v j)) ∧ (∀ σ : ℂ ≃+* ℂ, w958879 (fun i => σ (v i)) = w958879 v) ∧
    ∀ (k : w870640) [NumberField k] (y : κ × κ → k), v ≠ 0 → (∀ i, (y i : ℂ) = w022064 v i) →
      w958879 v ≤ ht y ∧ ht y ≤ Fintype.card κ ^ 2 * w958879 v) ∧
  ∀ (K : w870640) [NumberField K] (ι : Type) [Fintype ι] (κ : ι → Type) [∀ i, Fintype (κ i)] (x : ∀ i, κ i → K) (a : ι → ℤ)
    (c : ℝ), (∀ i, x i ≠ 0) → (∀ v : AbsoluteValue K ℝ, ∑ i, a i * Real.log (⨆ j, v (x i j)) ≤ c) →
    (∀ v : AbsoluteValue K ℝ, IsNonarchimedean v → ∑ i, a i * Real.log (⨆ j, v (x i j)) ≤ 0) →
      ∑ i, a i * w958879 (fun j => (x i j : ℂ)) ≤ c

structure w812906 {𝔸 Λ Γ : Type} [AddCommGroup 𝔸] [AddCommGroup Λ] [LinearOrderedCommGroupWithZero Γ]
    (j : Λ →+ 𝔸) (H : ℤ) (K lam : Γ) (φ ψ : 𝔸 → Γ) : Prop where
  one : 1 ≤ K ∧ 1 ≤ lam
  even : ∀ a, φ (-a) = φ a
  w404077 : ∀ a b c d y, a + b + c + d + (2 : ℤ) • y = 0 → ∃ m, φ a * φ b * φ c * φ d ≤
    K * (φ (a + y + H • j m) * φ (b + y + H • j m) * φ (c + y + H • j m) * φ (d + y + H • j m))
  le : ∀ a m, φ (a + j m) ≤ ψ a
  ex : ∀ a, ∃ m, φ (a + j m) = ψ a
  up : ψ 0 ≤ lam
  cls : ∀ m, ∃ m', 1 ≤ lam * φ (j (m + (2 : ℤ) • m'))
def w975152 : Prop := ∃ e : ℕ, ∀ (𝔸 Λ Γ : Type) [AddCommGroup 𝔸] [AddCommGroup Λ] [LinearOrderedCommGroupWithZero Γ]
  (j : Λ →+ 𝔸) (H : ℤ) (K lam : Γ) (φ ψ : 𝔸 → Γ), w812906 j H K lam φ ψ → (∀ a, ψ a ≠ 0) →
  (∀ P Q, ψ (P + Q) * ψ (P - Q) ≤ (K * lam) ^ e * (ψ P * ψ Q) ^ 2 ∧
    (ψ P * ψ Q) ^ 2 ≤ (K * lam) ^ e * (ψ (P + Q) * ψ (P - Q))) ∧
  (∀ P x (n : ℕ), 0 < n → n • x ∈ j.range → ψ (P + x) ≤ (K * lam) ^ e * ψ P) ∧
  (∀ P (n : ℕ), ψ P ^ n ^ 2 ≤ (K * lam) ^ (e * (n ^ 2 + 1)) * ψ (n • P) ∧
    ψ (n • P) ≤ (K * lam) ^ (e * (n ^ 2 + 1)) * ψ P ^ n ^ 2) ∧
  ∀ (r : ℕ) (p : Fin r → 𝔸) (B : Γ) (m : Fin r → ℤ) (n : ℕ), 1 ≤ B → (∀ i, ψ (p i) ≤ B ∧ 1 ≤ B * ψ (p i)) →
    (∀ i i', i ≠ i' → ψ (p i + p i') ≤ B ∧ 1 ≤ B * ψ (p i + p i')) → ∑ i, |m i| ≤ n →
      ψ (∑ i, m i • p i) ≤ (B * K * lam) ^ (e * (n ^ 2 + 1)) ∧ 1 ≤ (B * K * lam) ^ (e * (n ^ 2 + 1)) * ψ (∑ i, m i • p i)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
def v510590 (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (N : ℕ) (P : ι → ℝ) (a : ι → Fin N) : ℂ :=
  w062698 E (v099498 N fun i => ((a i : ℕ) : ℤ)) θ P
def w314287 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J θ g, w385834 E J θ → w971331 g E θ →
  (∀ P, ∃ c, w062698 E (w755921 c) θ P ≠ 0) ∧ ∀ (M : ℕ) (b : ℝ), 4 ∣ M → 0 < M → 1 ≤ b →
    (∀ a a', v510590 E θ M 0 a ≠ 0 → ‖v510590 E θ M 0 a'‖ ≤ b * ‖v510590 E θ M 0 a‖) →
    ∀ P x, ∃ c, ‖θ x‖ ≤ (2 ^ Fintype.card ι * b) ^ 100 * ‖w062698 E (w755921 c) θ P‖
def w966260 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : ℕ), 4 ∣ M → 0 < M → ∃ c : ℝ, ∀ (E : Matrix ι ι ℤ) J θ g,
  w385834 E J θ → w971331 g E θ → g ≤ Fintype.card ι → w851393 (v510590 E θ M 0) → ∃ 𝒜 : Submodule ℚ (ι → ℝ),
    (∀ P, P ∈ 𝒜 ↔ w851393 (v510590 E θ M P)) ∧ (∀ a, w011396 a ∈ 𝒜) ∧ ∀ P ∈ 𝒜, (∀ N, 0 < N → M ∣ N → w851393 (v510590 E θ N P) ∧
      w958879 (v510590 E θ N P) ≤ w958879 (v510590 E θ M P) + c * (w958879 (v510590 E θ M 0) + 1)) ∧ ∀ Q ∈ 𝒜,
      |w958879 (v510590 E θ M (P + Q)) + w958879 (v510590 E θ M (P - Q)) - 2 * w958879 (v510590 E θ M P) - 2 * w958879 (v510590 E θ M Q)| ≤
        c * (w958879 (v510590 E θ M 0) + 1)
def v461021 : Prop := ∀ (A : Type) [AddCommGroup A] [Module ℚ A] (h : A → ℝ) (C : ℝ), (∀ x, 0 ≤ h x) →
  (∀ x y, |h (x + y) + h (x - y) - 2 * h x - 2 * h y| ≤ C) → ∃ B : A →ₗ[ℚ] A →ₗ[ℚ] ℝ, (∀ x y, B x y = B y x) ∧
    ∀ x, 0 ≤ B x x ∧ |B x x - h x| ≤ C
def w447294 : Prop := ∀ g (A : w810138.v460876 g ℤ) (D : ℕ), 0 < D → Aᵀ * J (Fin g) ℤ * A = ((D : ℤ) ^ 2) • J (Fin g) ℤ →
  ∀ τ ∈ w810138.w499241 g, ∀ τ' ∈ w810138.w499241 g, w810138.toR (w810138.v886128 A) * w810138.w040329 τ = w810138.w040329 τ' * w810138.toR (w810138.v886128 A) →
  ∃ (s : ℂ) (n : (w810138.w613553 g → Fin (2 * D)) → ℤ) (x : (w810138.w613553 g → Fin (2 * D)) → w810138.w613553 g → ℤ), s ≠ 0 ∧ ∀ y,
    s * w810138.w645496.w309952 τ' ((D : ℝ)⁻¹ • w810138.toR (w810138.v886128 A) *ᵥ y) =
      ∑ m, w221971 (n m / (8 * D ^ 4)) * w062698 (-J (Fin g) ℤ) (v099498 (2 * D ^ 2) (x m)) (w810138.w645496.w309952 τ) y
def w677466 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒜 : Submodule ℚ (ι → ℝ)) (B : 𝒜 →ₗ[ℚ] 𝒜 →ₗ[ℚ] ℝ)
  (f f' : 𝒜 →ₗ[ℚ] 𝒜) (φ φ' : Matrix ι ι ℚ) (Q : Matrix ι ι ℝ), (∀ x y, B x y = B y x) → (∀ x, 0 ≤ B x x) →
  (∀ x, (f x : ι → ℝ) = w230523.w343542 φ *ᵥ x ∧ (f' x : ι → ℝ) = w230523.w343542 φ' *ᵥ x) → (∀ x y, B x (f y) = B (f' x) y) →
  Q.PosDef → (w230523.w343542 φ)ᵀ * Q = Q * w230523.w343542 φ' → ∀ x, B (f x) (f x) ≤ ((φ' * φ).trace : ℚ) * B x x
def w997774 : Prop := ∀ g (M : ℕ), 4 ∣ M → 0 < M → ∃ c : ℝ, ∀ τ ∈ w810138.w499241 g, w851393 (w810138.w814753 M τ) →
  ∃ (𝒜 : Submodule ℚ (w810138.w613553 g → ℝ)) (B : 𝒜 →ₗ[ℚ] 𝒜 →ₗ[ℚ] ℝ), (∀ P, P ∈ 𝒜 ↔ w851393 (w972207 M τ P)) ∧ (∀ x y, B x y = B y x) ∧
    (∀ a, ∃ h : w011396 a ∈ 𝒜, B ⟨_, h⟩ ⟨_, h⟩ = 0) ∧ ∀ x : 𝒜, 0 ≤ B x x ∧ B x x ≤ w958879 (w972207 M τ x) + c * (w958879 (w810138.w814753 M τ) + 1) ∧
      (∀ N, 0 < N → M ∣ N → w851393 (w972207 N τ x) ∧ w958879 (w972207 N τ x) ≤ B x x + c * (w958879 (w810138.w814753 M τ) + 1)) ∧
      ∀ φ : w810138.v460876 g ℤ, w810138.w040329 τ * w810138.toR (w810138.v886128 φ) = w810138.toR (w810138.v886128 φ) * w810138.w040329 τ → ∃ y : 𝒜,
        (y : w810138.w613553 g → ℝ) = w810138.toR (w810138.v886128 φ) *ᵥ x ∧ B y y ≤ -((φ * J (Fin g) ℤ * φᵀ * J (Fin g) ℤ).trace : ℝ) * B x x

def w047994 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J (f : (ι → ℝ) → ℂ) (β a : ℝ) (q w : ι → ℝ) (R : ℕ),
  w750543 E J f → (∀ x, ‖f x‖ ≤ β) → 0 ≤ w142498 E J w → 60 * R * w142498 E J w ≤ 1 →
  (∀ j : ℤ, |a + j| ≤ R → f (q + (a + j) • w) = 0) → ∀ t : ℝ, |t| ≤ R → ‖f (q + t • w)‖ ≤ β * Real.exp (-(R / 2))
def w260135 : Prop := ∀ (K : w870640) [NumberField K] [IsGalois ℚ K] (G R : Type) [Group G] [Fintype G] [Fintype R]
  (s : G →* (K ≃ₐ[ℚ] K)) (d r : ℕ) (x : Fin r → R → K) (A : Matrix (Fin r) (Fin r) K) (η : ℝ) (γ : G → ℝ),
  Module.finrank ℚ K ≤ d * Nat.card s.range → A.det ≠ 0 → 0 ≤ η →
  (∀ i j (v : AbsoluteValue K ℝ), v (A i j) ≤ ⨆ a, v (x j a)) → (∀ j, w958879 (fun a => (x j a : ℂ)) ≤ η) →
  (∀ σ, ‖(s σ A.det : ℂ)‖ ≤ r ^ r * Real.exp (-γ σ) * ∏ j, ⨆ a, ‖(s σ (x j a) : ℂ)‖) →
    ∑ σ, γ σ ≤ d * Nat.card G * (r * (η + Real.log r))
def w109801 (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (N : ℕ) (σ : ℂ → ℂ) (u : Matrix ι ι ℤ) (w : ι → ℝ) (c : ι → ℤ) : Prop :=
  (∀ j : ℤ, ∃ s : ℂ, ∀ a, σ (w062698 E (v099498 N a) θ (((j : ℝ) / N) • w)) =
    s * w062698 E (v099498 N (u *ᵥ a)) θ (((j : ℝ) / N) • (w + w011396 c))) ∧
  ∀ a b, σ (w221971 (v407895 E (v099498 N a) (v099498 N b) / 2)) = w221971 (v407895 E (v099498 N (u *ᵥ a)) (v099498 N (u *ᵥ b)) / 2)
def w645496 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) J θ (k : w870640) [NumberField k] (η : ℝ)
  (L : AddSubgroup (ι → ℤ)) (N' R : ℕ) (w : ι → ℝ) (y : Fin (4 * R + 3) → ι → ℝ), w385834 E J θ → 0 < N' → 1 ≤ η →
  (∀ a : ι → ℤ, N' • a ∈ L) → (∀ i, Dual E L (y i)) → 60 * R * w142498 E J w ≤ 1 →
  (∀ σ : ℂ ≃+* ℂ, (∀ x ∈ k, σ x = x) → ∀ N, 0 < N → ∃ u, ∃ b ∈ L, w109801 E θ N σ u w b ∧ ∀ a ∈ L, u *ᵥ a ∈ L) →
  (∀ N, 0 < N → N' ∣ N → ∀ t : ℚ, |t| ≤ R → w851393 (v510590 E θ N ((t : ℝ) • w)) ∧ w958879 (v510590 E θ N ((t : ℝ) • w)) ≤ η) →
  (∀ P x, ∃ h, ‖θ x‖ ≤ Real.exp η * ‖w062698 E (w755921 h) θ P‖) →
  c * Module.finrank ℚ k * (η + Real.log (R + 1)) < R → ∀ n : ℕ, ∃ ξ : Fin _ → ℂ, ξ ≠ 0 ∧ ∀ j : ℤ, |j| ≤ R * 2 ^ n →
    ∀ a ∈ L, ∑ i, ξ i * w062698 E (y i) θ (((j : ℝ) / 2 ^ n) • w + w011396 a) = 0
def w239012 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J (r : ℕ) (f : Fin r → (ι → ℝ) → ℂ)
  (L : AddSubgroup (ι → ℤ)) (N : ℕ) (w : ι → ℝ) W, 0 < N → (∀ a : ι → ℤ, N • a ∈ L) → (∀ i, w750543 E J (f i)) →
  IsLeast (w470615 J w) W → (∀ n : ℕ, ∃ ξ : Fin r → ℂ, ξ ≠ 0 ∧ ∀ j : ℤ, |j| ≤ 2 ^ n → ∀ a ∈ L,
    ∑ i, ξ i * f i (((j : ℝ) / 2 ^ n) • w + w011396 a) = 0) → ∃ ξ : Fin r → ℂ, ξ ≠ 0 ∧ ∀ x ∈ W, ∑ i, ξ i * f i x = 0
def w243048 : Prop := ∀ n : ℕ, ∃ c : ℕ, ∀ (ν : (Fin n → ℤ) → ℝ) (X : ℝ), 1 ≤ X → (∀ a b, ν (a + b) ≤ ν a + ν b) →
  (∀ (t : ℤ) a, ν (t • a) = |(t : ℝ)| * ν a) → (∀ i, ν (Pi.single i 1) ≤ X) → (∀ a, ν a * X < 1 → ν a = 0) →
  ∀ a, ν a = 0 → ∃ q : ℤ, q ≠ 0 ∧ q • a ∈ Submodule.span ℤ {b | ν b = 0 ∧ ∀ i, |(b i : ℝ)| ≤ (X + 1) ^ c}
def w366097 : Prop := ∃ c : ℕ, ∀ (k : w870640) [NumberField k] (x : k), x ≠ 0 →
  Height.logHeight₁ x * (Module.finrank ℚ k + 2) ^ c < 1 → ∃ e : ℕ, 0 < e ∧ e ≤ (Module.finrank ℚ k + 2) ^ c ∧ x ^ e = 1
def w761166 : Prop := w810138.w006228 → w810138.w883958 → w810138.w645496.w979360 → w810138.w645496.w792351 → w810138.w645496.w557516 → w230523.w926895 → w230523.w998768 → w093650 → v019152 → w314287 → w997774 → w645496 → w239012 → v512523

end w228282.w642562
