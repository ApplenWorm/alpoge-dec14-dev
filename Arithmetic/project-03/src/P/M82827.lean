module

public import P.M64375

@[expose] public section

open Finset Filter Topology

namespace w357961

variable {V : Type} {X : V → Type}

abbrev v297605 := EuclideanSpace ℝ (Fin 2)

structure Flat extends v412880 v297605 where
  w749239 : ∀ p q, tov412880.d p q = dist p q

namespace Flat
variable (F : Flat)

instance : TopologicalSpace Flat := TopologicalSpace.induced (fun F => F.val) inferInstance

def w735106 : Prop := ∀ (x : w048932 v297605) (t : ℝ), 0 ≤ t → F.val { x with y := fun v => t • x.y v } = t * F.val x

noncomputable def w844658 {V : Type} [Fintype V] (y : V → v297605) : ℝ :=
  (∫ θ in (0 : ℝ)..2 * Real.pi, ⨆ v, (y v 0 * Real.cos θ + y v 1 * Real.sin θ)) / 2

end Flat

def w303269 (O : w724855) : Prop := ∃ F : Flat, F.v974137 O

abbrev w873584 : Prop := w303269 w724855.v233276

def Flat.w684939 (F : Flat) (x : w048932 v297605) (S : Finset ℕ) (s H c : ℝ) : Prop :=
  ∃ᶠ m : ℕ in atTop, ∃ (b : ℕ → ℕ) (y : ℕ → (∀ v, Fin m → x.X v) → ℚ),
    (∀ p ∈ S, Integral (y p) ∧ (∀ z, |(y p z : ℝ)| ≤ Real.exp (H * m)) ∧
      (∀ z, ∃ n : ℤ, w857491 m x.T z - y p z = p ^ b p * n) ∧ (y p ≠ 0 → F.val (w156992 (y p) x.y) ≤ s * m)) ∧
    ∀ z, |(w857491 m x.T z : ℝ)| * Real.exp (c * m) ≤ ∏ p ∈ S, (p : ℝ) ^ b p

structure w039973 where
  K : Set Flat
  closed : IsClosed K
  w475112 : ∀ G ∈ K, G.w735106
  F : Flat
  mem : F ∈ K
  minimal : ∀ G ∈ K, G.w098372 F.tov412880 → G = F
  liouville : ∀ (L : List (w048932 v297605)) (δ κ : ℝ), (∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) → 0 < δ → 0 < κ → ∃ C : ℝ,
    ∀ (x : w048932 v297605) (N v s H : ℝ) (S : Finset ℕ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N →
      x.w185712 N → (∀ p ∈ S, p.Prime) →
      (∀ G ∈ K, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
      F.w684939 x S s H (C * N) → v - κ * N ≤ max s 0

end w357961
