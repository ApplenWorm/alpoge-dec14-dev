import P.M15912
import P.M58032

set_option autoImplicit false
noncomputable section
namespace w228282.w205746
open Matrix Complex NumberField w228282.w642562
open w230523 (w221971 v407895 w142498 w011396 v099498 w062698 w385834 w704041 Std w971331 w755921 IsRat w277309 w343542 w707904 v721114)

def w793557 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) (t : Γ) : Prop :=
  1 ≤ t ∧ ∀ a b, ν (a + b) ≤ t * max (ν a) (ν b)
def v558972 {Γ κ : Type} [LinearOrderedCommGroupWithZero Γ] [Fintype κ] (ν : ℂ →*₀ Γ) (x : κ → ℂ) : Γ :=
  Finset.univ.sup fun i => ν (x i)
def w123946 {κ : Type} (x : κ → ℂ) : Prop := ∀ i, IsAlgebraic ℚ (x i)
def Le {κ κ' : Type} [Fintype κ] [Fintype κ'] (e : ℕ) (x : κ → ℂ) (y : κ' → ℂ) : Prop :=
  ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) t, w793557 ν t → v558972 ν x ≤ t ^ e * v558972 ν y
def w816339 {κ : Type} (k : w870640) (x : κ → ℂ) : Prop := ∀ i j, x i / x j ∈ k
def w409063 (k : w870640) (σ : ℂ ≃+* ℂ) : Prop := ∀ a ∈ k, σ a = a

def v998734 : Prop := (∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (x : κ → ℂ) (y : κ' → ℂ) (e : ℕ), Le e x y →
    (w123946 y → w123946 x) ∧ (w851393 y → x ≠ 0 → w851393 x ∧ w958879 x ≤ w958879 y + e)) ∧
  (∀ (κ : Type) [Fintype κ] (x : κ → ℂ), w851393 x → (∀ s : ℂ, s ≠ 0 → w851393 (s • x) ∧ w958879 (s • x) = w958879 x) ∧
    ∀ n : ℕ, w851393 (x ^ n) ∧ w958879 (x ^ n) = n * w958879 x) ∧
  ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (x : κ → ℂ) (y : κ' → ℂ), w851393 x → w851393 y →
    w851393 (fun p : κ × κ' => x p.1 * y p.2) ∧ w958879 (fun p : κ × κ' => x p.1 * y p.2) = w958879 x + w958879 y

variable {ι : Type} [Fintype ι] [DecidableEq ι]
def w070671 (θ : (ι → ℝ) → ℂ) : Prop := ∀ P, ∃ c, θ (P + w755921 c) ≠ 0
def v184954 {r : ℕ} (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (N : ℕ) (v : Matrix ι (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℂ)
    (a : (ι → ℤ) × (Fin r → ℤ)) : ℂ :=
  w062698 E (v099498 N a.1) θ (v *ᵥ w011396 a.2) * exp ((fun j => (a.2 j : ℂ)) ⬝ᵥ S *ᵥ fun j => (a.2 j : ℂ))
def w375444 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J θ g (H n r : ℕ) v S c₀,
  w385834 E J θ → w971331 g E θ → w070671 θ → 0 < H → 0 < n → v510590 E θ (4 * H) 0 c₀ ≠ 0 →
  ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) t, w793557 ν t →
    let ψ := fun a => v558972 ν fun c : ι → Fin (4 * H) =>
      v184954 E θ (4 * H * n) v S (a + (fun i => ((n * c i : ℕ) : ℤ), 0)) / v510590 E θ (4 * H) 0 c₀
    w812906 (n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) (2 * H) (t ^ 2 ^ Fintype.card ι * v558972 ν ![1, 1 / 2] ^ g)
      (v558972 ν (w022064 (v510590 E θ (4 * H) 0))) (fun a => ν (v184954 E θ (4 * H * n) v S a / v510590 E θ (4 * H) 0 c₀)) ψ ∧ ∀ a, ψ a ≠ 0
def w418755 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J θ g, w385834 E J θ → w971331 g E θ → w070671 θ
def w057381 : Prop := v019152 → v998734 → w975152 → w375444 → w418755 → w966260

def w413276 : Prop := ∀ (K : w870640) [NumberField K] [IsGalois ℚ K] (T G R C : Type) [AddCommGroup T] [Finite T] [Group G]
  [Finite G] [Fintype R] [DistribMulAction G T] (s : G →* (K ≃ₐ[ℚ] K)) (S₀ : AddSubgroup T) (w : T) (n ν d ρ : ℕ)
  (π : C → T) (Φ : R → C → K) (η ε : ℝ) (y : Fin (2 * ρ + 1) → R),
  (∀ γ : G, ∀ x ∈ S₀, γ • x ∈ S₀) → 2 ^ n • w ∈ S₀ → Nat.card {x : T // 2 • x = 0} ≤ ν →
  Module.finrank ℚ K ≤ d * Nat.card s.range → 0 ≤ η → 0 < ε → (∀ b, w958879 (fun a => (Φ a b : ℂ)) ≤ η) →
  (∀ γ : G, ∃ (p : R ≃ R) (f : C ≃ C) (c : C → ℂ), ∀ b, c b ≠ 0 ∧ π (f b) = γ • π b ∧
    ∀ a, (s γ (Φ a b) : ℂ) = c b * Φ (p a) (f b)) →
  (∀ (a : Fin (2 * ρ + 1) → R) (ξ : Fin (2 * ρ + 1) → ℂ) (b : C) (j : ℤ),
    (∀ b', π b' - (π b - j • w) ∈ S₀ → ∑ i, ξ i * Φ (a i) b' = 0) →
      ‖∑ i, ξ i * Φ (a i) b‖ ≤ ε * ((∑ i, ‖ξ i‖) * ⨆ a, ‖(Φ a b : ℂ)‖)) →
  (∃ P : Finset C, P.card ≤ ρ ∧ ∀ b, π b ∈ S₀ → ∃ p ∈ P, ∃ c : ℂ, ∀ i, (Φ (y i) b : ℂ) = c * Φ (y i) p) →
  2 * ν * d * (η + Real.log (2 * ρ + 1)) < -Real.log ε →
  ∃ ξ : Fin (2 * ρ + 1) → ℂ, ξ ≠ 0 ∧ ∀ b (j : ℤ), π b - j • w ∈ S₀ → ∑ i, ξ i * Φ (y i) b = 0
def w565278 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) J θ (k : w870640) [NumberField k]
  (η : ℝ) (N' R : ℕ) (w : ι → ℝ) (y : Fin (4 * R + 3) → ι → ℤ), w385834 E J θ → 0 < N' → 1 ≤ η → 60 * R * w142498 E J w ≤ 1 →
  (∀ σ, w409063 k σ → ∀ N, 0 < N → ∃ (u : _) (b : ι → ℤ), w109801 E θ N σ u w (N' • b)) →
  (∀ N, 0 < N → N' ∣ N → ∀ t : ℚ, |t| ≤ R → w851393 (v510590 E θ N ((t : ℝ) • w)) ∧ w958879 (v510590 E θ N ((t : ℝ) • w)) ≤ η) →
  (∀ P x, ∃ a, ‖θ x‖ ≤ Real.exp η * ‖w062698 E (v099498 N' a) θ P‖) →
  c * Module.finrank ℚ k * (η + Real.log (R + 1)) < R → ∀ n : ℕ, ∃ ξ : Fin _ → ℂ, ξ ≠ 0 ∧ ∀ j : ℤ, |j| ≤ R * 2 ^ n →
    ∀ a : ι → ℤ, ∑ i, ξ i * w062698 E (v099498 N' (y i)) θ (((j : ℝ) / 2 ^ n) • w + w011396 (N' • a)) = 0
def w904834 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J θ, w385834 E J θ →
  (∀ N (σ : ℂ ≃+* ℂ) u w c, 0 < N → w109801 E θ N σ u w c → ∀ (q : ℤ) (l : ι → ℤ),
    w109801 E θ N σ u ((q : ℝ) • w + w011396 l) (q • c + (u *ᵥ l - l))) ∧
  (w070671 θ → ∀ (W : Submodule ℝ (ι → ℝ)) (L : ℕ), IsRat W → W ≠ ⊥ → ∃ y : Fin L → ι → ℤ, ∀ ξ : Fin L → ℂ,
    (∀ x ∈ W, ∑ i, ξ i * w062698 E (v099498 (2 * L) (y i)) θ x = 0) → ξ = 0) ∧
  ∀ w, ∃ W, IsLeast (w230523.w470615 J w) W
def w909457 {r : ℕ} (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (k : w870640) (v : Matrix ι (Fin r) ℝ) : Prop :=
  ∀ σ, w409063 k σ → ∀ N, 0 < N → ∀ n, ∃ u c, w109801 E θ N σ u (v *ᵥ w011396 n) c
def v667774 {r : ℕ} {κ : Type} {R : Type} [Ring R] (v : Matrix κ (Fin r) R) (Y : ℝ) : Prop := ∀ n : Fin r → ℤ,
  (∃ (e : ℕ) (a : κ → ℤ), 0 < e ∧ e • (v *ᵥ fun j => (n j : R)) = fun i => (a i : R)) → ∃ q : ℤ, q ≠ 0 ∧
    q • n ∈ Submodule.span ℤ {b : Fin r → ℤ | (∀ j, |(b j : ℝ)| ≤ Y) ∧ ∃ (e : ℕ) (a : κ → ℤ), 0 < e ∧ (e : ℝ) ≤ Y ∧
      e • (v *ᵥ fun j => (b j : R)) = fun i => (a i : R)}
def w909851 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M r : ℕ), 4 ∣ M → 0 < M → ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) J θ g
  (k : w870640) [NumberField k] (X : ℝ) (v : Matrix ι (Fin r) ℝ), w385834 E J θ → w971331 g E θ → g ≤ Fintype.card ι → Std E →
  Module.finrank ℚ k ≤ X → (∀ i j, |J i j| ≤ X) → w851393 (v510590 E θ M 0) → w958879 (v510590 E θ M 0) ≤ X →
  (∀ j, w851393 (v510590 E θ M (vᵀ j)) ∧ w958879 (v510590 E θ M (vᵀ j)) ≤ X) →
  (∀ P x, ∃ a, ‖θ x‖ ≤ Real.exp X * ‖v510590 E θ M P a‖) → w909457 E θ k v → v667774 v ((X + 2) ^ c)
def w715018 : Prop := ∀ r : ℕ, ∃ c : ℕ, ∀ (k : w870640) [NumberField k] (X : ℝ) (z : Fin r → ℂ), Module.finrank ℚ k ≤ X →
  (∀ j, w810138.ex (z j) ∈ k ∧ w958879 ![1, w810138.ex (z j)] ≤ X) → v667774 (replicateRow Unit z) ((X + 2) ^ c)

def w236842 (κ : Type) [DecidableEq κ] {R : Type} [Zero R] (A : Matrix ι ι R) : Matrix (ι × κ) (ι × κ) R :=
  blockDiagonal fun _ => A
def v463352 {κ : Type} [Fintype κ] [DecidableEq κ] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (A : Matrix (ι × κ) (ι × κ) ℤ)
    (D : ℕ) : Prop := 0 < D ∧ Aᵀ * w236842 κ E * A = ((D : ℤ) ^ 2) • w236842 κ E ∧ w277309 A ∈ w707904 (w236842 κ J)
def v870906 (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ) : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
  (A : Matrix (ι × κ) (ι × κ) ℤ) (D : ℕ), v463352 E J A D → ∃ s : ℂ, s ≠ 0 ∧ ∀ M : ℕ, 0 < M → ∀ c : ι × κ → ℤ,
    ∃ (ζ : (ι × κ → Fin (2 * D)) → ℂ) (x : (ι × κ → Fin (2 * D)) → ι × κ → ℤ),
      (∀ m, ζ m ^ (2 * (2 * D ^ 2 * M) ^ 2) = 1) ∧ ∀ y : ι × κ → ℝ,
      s * ∏ j, w062698 E (v099498 M fun i => c (i, j)) θ (fun i => ((D : ℝ)⁻¹ • w343542 (w277309 A) *ᵥ y) (i, j)) =
        ∑ m, ζ m * ∏ j, w062698 E (v099498 (2 * D ^ 2 * M) fun i => x m (i, j)) θ fun i => y (i, j)
def w524528 : Prop := w447294 ∧ ∀ g, ∀ τ ∈ w810138.w499241 g, v870906 (-J (Fin g) ℤ) (-w810138.w040329 τ) (w810138.w645496.w309952 τ)
def w416749 {R : Type} (A : Matrix (ι × Fin 2) (ι × Fin 2) R) : Matrix ι ι R := of fun i j => A (i, 0) (j, 1)
def w554999 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ m c : ℕ, ∀ (E : Matrix ι ι ℤ) J (X : ℝ), w704041 E J → Std E →
  0 ≤ X → v721114 (w707904 J) X → ∃ (A : Fin m → Matrix (ι × Fin 2) (ι × Fin 2) ℤ) (D : Fin m → ℕ),
    (∀ l, v463352 E J (A l) (D l) ∧ (D l : ℝ) ≤ (X + 2) ^ c ∧ w277309 (w416749 (A l)) ∈ w707904 J ∧ ∀ p q, |(A l p q : ℝ)| ≤ (X + 2) ^ c) ∧
      w707904 J ⊆ Submodule.span ℚ (Set.range fun l => w277309 (w416749 (A l)))
def v441779 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J θ A (D M : ℕ) (p : ι → ℝ) (k : w870640),
  w385834 E J θ → w070671 θ → v870906 E J θ → v463352 E J A D → 0 < M → 2 ∣ M → let N := 2 * D ^ 2 * M
  let p' := (D : ℝ)⁻¹ • w343542 (w277309 (w416749 A)) *ᵥ p
  (w851393 (v510590 E θ N p) → w851393 (v510590 E θ N 0) → w851393 (v510590 E θ M p') ∧
    w958879 (v510590 E θ M p') ≤ w958879 (v510590 E θ N p) + w958879 (v510590 E θ N 0) + (2 * D) ^ (2 * Fintype.card ι)) ∧
  (w810138.ex (1 / (2 * N ^ 2 : ℕ)) ∈ k → w816339 k (v510590 E θ N p) → w816339 k (v510590 E θ N 0) → w816339 k (v510590 E θ M p'))
def w705812 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) J θ (k : w870640) [NumberField k]
  (w : ι → ℝ) (N : ℕ), w385834 E J θ → 0 < N → (∀ σ, w409063 k σ → ∃ u b, w109801 E θ N σ u w b) → ∃ k' : w870640,
    FiniteDimensional ℚ k' ∧ k ≤ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * (N + 2) ^ c ∧ w816339 k' (v510590 E θ N w)
def w689938 : Prop := ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (r : ℕ), ∃ c : ℕ,
  ∀ (E : Matrix ι ι ℤ) J (U : Submodule ℚ (Matrix ι (Fin r) ℚ)) (D₁ D₂ : Matrix (Fin r) κ ℤ) (X : ℕ), w704041 E J → Std E →
  w591806 U X → (∀ w ∈ U, J * w228282.w343542 w ∈ w821985 ℝ U) → (∀ i j, |D₁ i j| ≤ X ∧ |D₂ i j| ≤ X) → D₂ * D₁ᵀ = 0 →
  (∀ w ∈ U, ∀ w' ∈ U, (wᵀ * w277309 E * w' * (D₁ * D₁ᵀ - D₂ * D₂ᵀ).map Int.cast).trace = 0) →
  ∃ A D, v463352 E J A D ∧ D ≤ (X + 2) ^ c ∧ ∀ w ∈ w821985 ℝ U,
    (D : ℝ)⁻¹ • w343542 (w277309 A) *ᵥ (fun p => (w * D₁.map (Int.cast : ℤ → ℝ)) p.1 p.2) =
      fun p => (w * D₂.map (Int.cast : ℤ → ℝ)) p.1 p.2
def w207974 : Prop := ∀ (m n : Type) [Fintype m] [Fintype n], ∃ c : ℕ, ∀ (X : ℕ) (𝒮 : Set (Matrix m n ℤ)) (x : Matrix m n ℂ),
  (∀ i j, |(x i j).re| ≤ X) → (∀ a ∈ 𝒮, (∀ i j, |a i j| ≤ X) ∧ ∃ (e : ℕ) (z : ℤ), 0 < e ∧ e ≤ X ∧
    e * ∑ i, ∑ j, a i j * x i j = z) →
  ∃ (q : ℕ) (z : Matrix m n ℤ) (U : Submodule ℚ (Matrix m n ℚ)), 0 < q ∧ q ≤ (X + 2) ^ c ∧ (∀ i j, |z i j| ≤ (X + 2) ^ c) ∧
    w591806 U ((X + 2) ^ c) ∧ (∀ w, w ∈ U ↔ ∀ a ∈ 𝒮, ∑ i, ∑ j, a i j * w i j = 0) ∧
    (∀ a ∈ 𝒮, ∑ i, ∑ j, a i j * (x i j + z i j / q) = 0) ∧
    ∀ (K : Type) [Field K] [CharZero K] (w : Matrix m n K), w ∈ w821985 K U ↔ ∀ a ∈ 𝒮, ∑ i, ∑ j, a i j * w i j = 0

end w228282.w205746
