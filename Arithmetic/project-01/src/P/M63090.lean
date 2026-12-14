import Mathlib

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace w341306.w776185

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

def v393366 (X Y : Module.End ℂ S) : Prop := ∀ u v, ⟪X u, v⟫_ℂ = ⟪u, Y v⟫_ℂ

theorem v393366.symm {X Y : Module.End ℂ S} (h : v393366 X Y) : v393366 Y X := fun u v => by
  rw [← inner_conj_symm, ← h v u, inner_conj_symm]

section w159368
variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure w684124 (c c' : ι → Module.End ℂ S) (π : ℕ → Module.End ℂ S) : Prop where
  adj : ∀ i, v393366 (c i) (c' i)
  comm : ∀ i j, Commute (c i) (c j)
  comm' : ∀ i j, Commute (c' i) (c' j)
  w038574 : ∀ i j, c i * c' j - c' j * c i = if i = j then 1 else 0
  symm : ∀ k, v393366 (π k) (π k)
  idem : ∀ j k, j ≤ k → π j * π k = π j ∧ π k * π j = π j
  zero : π 0 = 0
  shift : ∀ i k, c i * π (k + 1) = π k * c i
  shift' : ∀ i k, c' i * π k = π (k + 1) * c' i

structure w738401 (c c' : ι → Module.End ℂ S) (π : ℕ → Module.End ℂ S) : Prop where
  fin : ∀ k, FiniteDimensional ℂ (LinearMap.range (π k))
  lim : ∀ u, Tendsto (fun k => π k u) atTop (𝓝 u)
  w938749 : ∀ (k : ℕ) u, k * ‖u - π k u‖ ^ 2 ≤ ∑ i, ‖c i u‖ ^ 2
  cyc : ∀ W : Submodule ℂ S, (∀ w, (∀ i, c i w = 0) → w ∈ W) → (∀ i, ∀ u ∈ W, c' i u ∈ W) → ∀ k u, π k u ∈ W

def w631000 (c : ι → Module.End ℂ S) : Prop := ∀ u : ℕ → S, (∃ B, ∀ k, ‖u k‖ ≤ B) →
  (∀ i (j : ℕ), ∃ B, ∀ k, ‖(c i ^ j) (u k)‖ ≤ B) → ∃ (v : S) (σ : ℕ → ℕ), StrictMono σ ∧ Tendsto (u ∘ σ) atTop (𝓝 v)

structure w799406 (e e' : ι → Module.End ℂ S) : Prop where
  adj : ∀ i, v393366 (e i) (e' i)
  anti : ∀ i j, e i * e j + e j * e i = 0
  w267311 : ∀ i j, e' i * e' j + e' j * e' i = 0
  w133764 : ∀ i j, e i * e' j + e' j * e i = if i = j then 1 else 0

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

structure w732113 (co : S →ₗ[ℂ] (ι → ℕ) → V) : Prop where
  inner : ∀ u v, HasSum (fun α => ⟪co u α, co v α⟫_ℂ) ⟪u, v⟫_ℂ
  range : ∀ f, (∃ u, co u = f) ↔ ∀ j : ℕ, Summable fun α : ι → ℕ => (1 + ∑ i, (α i : ℝ)) ^ j * ‖f α‖ ^ 2

structure w274805 (co : S →ₗ[ℂ] (ι → ℕ) → V) (c c' : ι → Module.End ℂ S) (π : ℕ → Module.End ℂ S) : Prop where
  down : ∀ i u α, co (c i u) α = ((Real.sqrt ((α i : ℝ) + 1) : ℝ) : ℂ) • co u (α + Pi.single i 1)
  up : ∀ i u α, co (c' i u) α = ((Real.sqrt (α i : ℝ) : ℝ) : ℂ) • co u (α - Pi.single i 1)
  cut : ∀ k u α, co (π k u) α = if ∑ i, α i < k then co u α else 0

end w159368

def w674610 : Prop := ∀ (ι V : Type) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V],
  ∃ (S : Type) (_ : NormedAddCommGroup S) (_ : InnerProductSpace ℂ S) (co : S →ₗ[ℂ] (ι → ℕ) → V), w732113 co

def w942211 : Prop := ∀ (ι V S : Type) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup S] [InnerProductSpace ℂ S] (co : S →ₗ[ℂ] (ι → ℕ) → V), w732113 co →
  Function.Injective co ∧ (∃ c c' π, w274805 co c c' π) ∧
    ∀ T : Module.End ℂ V, ∃ X : Module.End ℂ S, ∀ u α, co (X u) α = T (co u α)

def w302138 : Prop := ∀ (ι V S : Type) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] (co : S →ₗ[ℂ] (ι → ℕ) → V) (c c' : ι → Module.End ℂ S)
  (π : ℕ → Module.End ℂ S), w732113 co → w274805 co c c' π → w684124 c c' π

def w747098 : Prop := ∀ (ι V S : Type) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup S] [InnerProductSpace ℂ S] (co : S →ₗ[ℂ] (ι → ℕ) → V)
  (c c' : ι → Module.End ℂ S) (π : ℕ → Module.End ℂ S), w732113 co → w274805 co c c' π → w738401 c c' π

def w511487 : Prop := ∀ (ι V S : Type) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup S] [InnerProductSpace ℂ S] (co : S →ₗ[ℂ] (ι → ℕ) → V)
  (c c' : ι → Module.End ℂ S) (π : ℕ → Module.End ℂ S), w732113 co → w274805 co c c' π → w631000 c

def v810778 : Prop := ∀ (κ V S : Type) [Fintype κ] [DecidableEq κ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] (co : S →ₗ[ℂ] (κ ⊕ κ → ℕ) → V) (c c' : κ ⊕ κ → Module.End ℂ S)
  (π : ℕ → Module.End ℂ S) (v : V), w732113 co → w274805 co c c' π → ∃ l : S →ₗ[ℂ] ℂ,
    (∀ u, HasSum (fun α : κ → ℕ => ⟪v, co u (Sum.elim α α)⟫_ℂ) (l u)) ∧ ∀ i u, l (c (.inr i) u) = l (c' (.inl i) u)

def w677331 : Prop := ∀ n : ℕ, ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
  (_ : FiniteDimensional ℂ V) (e e' : Fin n ⊕ Fin n → Module.End ℂ V) (v : V), w799406 e e' ∧ ‖v‖ = 1 ∧
    ∀ i, e' (.inl i) v = 0 ∧ e (.inr i) v = 0

def w540370 : Prop := ∀ (ι S : Type) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  (c c' : ι → Module.End ℂ S) (π : ℕ → Module.End ℂ S) (Q : Module.End ℂ S) (B : Set (Module.End ℂ S)),
  w684124 c c' π → w738401 c c' π → w631000 c → v393366 Q Q → Q ∈ B → (∀ i, c i ∈ B) →
  (∀ X ∈ B, ∀ i, c i * X - X * c i ∈ B ∧ c' i * X - X * c' i ∈ B) → (∀ X ∈ B, ∃ C, ∀ u, ‖X u‖ ≤ C * (‖u‖ + ‖Q u‖)) →
    ∃ (m : ℕ) (C : ℝ), (∀ u, ‖u‖ ≤ C * (‖Q u‖ + ‖π m u‖)) ∧ Function.Surjective (Q * Q + π m : Module.End ℂ S)

variable (S) in
structure w303889 where
  (D D' H G : Module.End ℂ S)
  γ : ℝ
  w549927 : 0 ≤ γ
  adj : v393366 D D'
  sq : D * D = 0
  sq' : D' * D' = 0
  w740367 : v393366 H H
  w692555 : v393366 G G
  split : H + (D * D' + D' * D) * G = 1
  w286322 : D * H = 0
  w742467 : D' * H = 0
  HD : H * D = 0
  w563453 : H * D' = 0
  w399875 : H * G = 0
  comm : ∀ X, Commute X (D * D' + D' * D) → Commute X H ∧ Commute X G
  fin : FiniteDimensional ℂ (LinearMap.range H)
  w938749 : ∀ u, ‖u - H u‖ ≤ γ * (‖D u‖ + ‖D' u‖)

def v873513 : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (D D' π : Module.End ℂ S) (C : ℝ),
  v393366 D D' → D * D = 0 → v393366 π π → π * π = π → FiniteDimensional ℂ (LinearMap.range π) →
  (∀ u, ‖u‖ ≤ C * (‖(D + D') u‖ + ‖π u‖)) → Function.Surjective ((D + D') * (D + D') + π : Module.End ℂ S) →
    ∃ h : w303889 S, h.D = D ∧ h.D' = D'

def w687516 (D D' : Module.End ℂ S) (u : S) : ℝ := ‖u‖ + ‖D u‖ + ‖D' u‖

structure w156362 (D D' P P' : Module.End ℂ S) : Prop where
  adj : v393366 D D'
  sq : D * D = 0
  w002578 : v393366 P P'
  w645276 : P * P = 0
  sq' : D' * D' = 0
  w062724 : P' * P' = 0
  w319061 : D * P + P * D = 0
  w739512 : D * P' + P' * D = 0
  w732318 : D' * P + P * D' = 0
  w284868 : D' * P' + P' * D' = 0
  w183201 : P * P' + P' * P = D * D' + D' * D

structure w473735 (D D' P P' x x' A A' : Module.End ℂ S) : Prop where
  adj : v393366 x x'
  normal : Commute x x'
  w321285 : v393366 A A'
  w218667 : Commute D x
  w715825 : Commute D' x'
  w028937 : Commute P' x
  w446723 : Commute P x'
  w656361 : A = P * x - x * P
  w484584 : A' = x' * P' - P' * x'
  w802090 : A * A = 0
  w472646 : A' * A' = 0

structure w056892 (h h₁ : w303889 S) (P P' x x' A A' : Module.End ℂ S) (δ : ℝ) : Prop where
  kahler : w156362 h.D h.D' P P'
  shift : w473735 h.D h.D' P P' x x' A A'
  w445809 : h₁.D = h.D + A
  w071924 : h₁.D' = h.D' + A'
  nonneg : 0 ≤ δ
  small : δ ≤ 1 / 4
  bound : ∀ u, (h.γ + 1) * ‖A u‖ ≤ δ * w687516 h.D h.D' u
  bound' : ∀ u, (h.γ + 1) * ‖A' u‖ ≤ δ * w687516 h.D h.D' u

def w303889.v388146 (h : w303889 S) : w303889 S where
  D := h.D'
  D' := h.D
  H := h.H
  G := h.G
  γ := h.γ
  w549927 := h.w549927
  adj := h.adj.symm
  sq := h.sq'
  sq' := h.sq
  w740367 := h.w740367
  w692555 := h.w692555
  split := by rw [add_comm (h.D' * h.D)]; exact h.split
  w286322 := h.w742467
  w742467 := h.w286322
  HD := h.w563453
  w563453 := h.HD
  w399875 := h.w399875
  comm := fun X hX => h.comm X (by rwa [add_comm] at hX)
  fin := h.fin
  w938749 := fun u => by rw [add_comm]; exact h.w938749 u

theorem w056892.v388146 {h h₁ : w303889 S} {P P' x x' A A' : Module.End ℂ S} {δ : ℝ} (N : w056892 h h₁ P P' x x' A A' δ) :
    w056892 h.v388146 h₁.v388146 P' P (-x') (-x) A' A δ where
  kahler := ⟨N.kahler.adj.symm, N.kahler.sq', N.kahler.w002578.symm, N.kahler.w062724, N.kahler.sq, N.kahler.w645276,
    N.kahler.w284868, N.kahler.w732318, N.kahler.w739512, N.kahler.w319061, by
      rw [add_comm, N.kahler.w183201, add_comm]; rfl⟩
  shift := ⟨fun u v => by simp [N.shift.adj.symm u v], N.shift.normal.symm.neg_left.neg_right, N.shift.w321285.symm,
    N.shift.w715825.neg_right, N.shift.w218667.neg_right, N.shift.w446723.neg_right, N.shift.w028937.neg_right,
    by rw [N.shift.w484584]; noncomm_ring, by rw [N.shift.w656361]; noncomm_ring, N.shift.w472646, N.shift.w802090⟩
  w445809 := N.w071924
  w071924 := N.w445809
  nonneg := N.nonneg
  small := N.small
  bound := fun u => by have := N.bound' u; simp only [w687516, w303889.v388146] at this ⊢; linarith
  bound' := fun u => by have := N.bound u; simp only [w687516, w303889.v388146] at this ⊢; linarith

def w303889.term (h : w303889 S) (A : Module.End ℂ S) (k : ℕ) : Module.End ℂ S := (-(h.D' * h.G * A)) ^ k

def w499469 (h h₁ : w303889 S) (A : Module.End ℂ S) (β w : S) : Prop :=
  Tendsto (fun N => h₁.H (∑ k ∈ Finset.range N, h.term A k β)) atTop (𝓝 w)

def v754175 : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (h h₁ : w303889 S)
  (P P' x x' A A' : Module.End ℂ S) (δ : ℝ), w056892 h h₁ P P' x x' A A' δ → ∀ β, h.H β = β →
  (∀ k, h.D (h.term A (k + 1) β) = -A (h.term A k β) ∧ h.D' (h.term A k β) = 0 ∧ h.H (h.term A (k + 1) β) = 0 ∧
    w687516 h.D h.D' (h.term A k β) ≤ δ ^ k * ‖β‖) ∧ ‖h.term A 1 β‖ ^ 2 = ‖x β‖ ^ 2 - ‖h.H (x β)‖ ^ 2

def w252727 : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (h h₁ : w303889 S)
  (P P' x x' A A' : Module.End ℂ S) (δ : ℝ), w056892 h h₁ P P' x x' A A' δ →
  (∃ U : Module.End ℂ S, ∀ β, h.H β = β → w499469 h h₁ A β (U β) ∧ h₁.H (U β) = U β) ∧
    ∀ u, h₁.H u = u → h.H u = 0 → u = 0

def w071412 : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (h h₁ : w303889 S)
  (P P' x x' A A' : Module.End ℂ S) (δ : ℝ), w056892 h h₁ P P' x x' A A' δ → ∀ β w, h.H β = β → w499469 h h₁ A β w →
    ‖w‖ ^ 2 ≤ ‖β‖ ^ 2 + ‖h.H (x' β)‖ ^ 2 - ‖h.H (x β)‖ ^ 2 + 20 * δ ^ 3 * ‖β‖ ^ 2

def w324956 (K A y : Module.End ℂ S) : Module.End ℂ S :=
  y - (y * K * A + A * K * y) + (y * K * A * K * A + A * K * y * K * A + A * K * A * K * y)

def w491641 : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (h h₁ : w303889 S)
  (P P' x x' A A' : Module.End ℂ S) (δ : ℝ), w056892 h h₁ P P' x x' A A' δ → ∀ β β' w w', h.H β = β → h.H β' = β' →
  w499469 h h₁ A β w → w499469 h.v388146 h₁.v388146 A' β' w' → ⟪w', w⟫_ℂ = ⟪β', β⟫_ℂ ∧
    ∀ (y : Module.End ℂ S) (c : ℝ), Commute y h₁.D → (∀ u v, ‖⟪v, y u⟫_ℂ‖ ≤ c * w687516 h.D h.D' v * w687516 h.D h.D' u) →
      ‖⟪w', y w⟫_ℂ - ⟪β', w324956 (h.D' * h.G) A y β⟫_ℂ‖ ≤ 20 * c * δ ^ 3 * ‖β'‖ * ‖β‖

end w341306.w776185
