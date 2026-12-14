import P.M47911

set_option autoImplicit false
noncomputable section
namespace w581521.N
open Matrix Complex Filter Topology w581521.w063846 NormedSpace

def w216394 : Prop := (∀ (n : ℕ) (A : w427199 n ℝ), (∀ (c : ℝ) v, A *ᵥ v = c • v → exp A *ᵥ v = Real.exp c • v) ∧
    (∀ S : Submodule ℝ (w295602 n ℝ), (∀ v ∈ S, A *ᵥ v ∈ S) → ∀ v ∈ S, exp A *ᵥ v ∈ S) ∧ exp A * exp (-A) = 1) ∧
  ∀ D : w063846, Continuous (fun Z => exp (ad D.L ℝ Z)) ∧
    ∀ Z, ad D.L ℝ Z ^ 3 = 0 → (exp (ad D.L ℝ Z)).map ofReal = D.e2 (v337716 Z)
def LT : Prop := ∀ (D : w063846) (S : Submodule ℝ (w295602 D.n ℝ)), (∀ y ∈ D.X, ∀ v, ∃ s ∈ S, w059037 D ℝ y (v - s) = 0) →
  (∀ y ∈ D.X, ∀ ε : ℝ, 0 < ε → ∀ᶠ x in 𝓝[D.X] y, ∃ Z ∈ S, ‖Z‖ < ε ∧ x = exp (ad D.L ℝ Z) *ᵥ y) ∧
  ∀ p : w295602 D.n ℝ → Prop, (∀ x ∈ D.X, ∀ Z ∈ S, p x → p (exp (ad D.L ℝ Z) *ᵥ x)) → ∀ x ∈ D.X, ∀ y ∈ D.X, p x → p y
def w064184 : Prop := w722121 → w781405 → w943397 → w216394 → LT
def w563564 : Prop := ∀ (D : w063846), ∀ K ⊆ D.X, IsCompact K → ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ v ⬝ᵥ D.w569409 x *ᵥ v
def w731612 : Prop := ∀ (n r : ℕ) (V : ℕ → w508236 n) (S : ℕ → w295602 n ℝ) (O : ℕ → Set (w295602 n ℝ)), Monotone V → V 0 = ⊥ →
  (∀ i < r, S i ∈ w398963 (V (i + 1)) ∧ S i ∉ w398963 (V i) ∧ O i ∈ 𝓝 (S i)) →
  ∃ (m : ℕ) (N : Fin m → w295602 n ℤ) (k : Fin m → ℕ) (c : Fin m → w295602 n ℝ →ₗ[ℝ] ℝ), LinearIndependent ℤ N ∧
    (∀ j, k j < r ∧ w684624 (N j) ∈ V (k j + 1) ∧ (∃ s : ℝ, 0 < s ∧ s • w729349 (w684624 (N j)) ∈ O (k j)) ∧ 0 < c j (S (k j)) ∧
      ∀ v ∈ w398963 (V (k j)), c j v = 0) ∧ ∀ v ∈ w398963 (V r), v = ∑ j, c j v • w729349 (w684624 (N j))

end w581521.N
