import P.M63090
set_option autoImplicit false

noncomputable section
open Matrix
open scoped InnerProductSpace
namespace w341306.w776185.w735868

theorem v152324 (m : ℕ) : ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (f : Fin m → Matrix κ κ ℂ) (k₀ : κ), (∀ i j, f i * f j + f j * f i = 0) ∧
    (∀ i j, f i * (f j)ᴴ + (f j)ᴴ * f i = if i = j then 1 else 0) ∧ ∀ i k, f i k₀ k = 0 := by
  induction m with
  | zero => exact ⟨Unit, inferInstance, inferInstance, Fin.elim0, (), (·.elim0), (·.elim0), (·.elim0)⟩
  | succ m ih =>
    obtain ⟨κ, _, _, f, k₀, a, c, z⟩ := ih
    refine ⟨κ ⊕ κ, inferInstance, inferInstance, Fin.cons (fromBlocks 0 0 1 0) fun i => fromBlocks (f i) 0 0 (-f i), .inl k₀, fun i j => ?_, fun i j => ?_, fun i k => ?_⟩
    · cases i using Fin.cases <;> cases j using Fin.cases <;> simp [fromBlocks_multiply, fromBlocks_add, a]
    · cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp [fromBlocks_multiply, fromBlocks_add, fromBlocks_conjTranspose, c, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
      split_ifs <;> simp
    · cases i using Fin.cases <;> cases k <;> simp [z]

theorem v224196 (n : ℕ) : ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (e : Fin n ⊕ Fin n → Matrix κ κ ℂ) (k₀ : κ), (∀ i j, e i * e j + e j * e i = 0) ∧
    (∀ i j, e i * (e j)ᴴ + (e j)ᴴ * e i = if i = j then 1 else 0) ∧ ∀ i k, (e (.inl i))ᴴ k k₀ = 0 ∧ e (.inr i) k k₀ = 0 := by
  obtain ⟨κ, _, _, f, k₀, a, c, z⟩ := v152324 (n + n)
  obtain ⟨g, a, c, z⟩ : ∃ g : Fin n ⊕ Fin n → Matrix κ κ ℂ, (∀ i j, g i * g j + g j * g i = 0) ∧
      (∀ i j, g i * (g j)ᴴ + (g j)ᴴ * g i = if i = j then 1 else 0) ∧ ∀ i k, g i k₀ k = 0 :=
    ⟨fun s => f (finSumFinEquiv s), fun _ _ => a _ _, fun i j => by rw [c]; simp only [EmbeddingLike.apply_eq_iff_eq], fun _ => z _⟩
  have a' : ∀ i j, (g i)ᴴ * (g j)ᴴ + (g j)ᴴ * (g i)ᴴ = 0 := fun i j => by
    rw [← conjTranspose_mul, ← conjTranspose_mul, ← conjTranspose_add, a, conjTranspose_zero]
  have c' : ∀ i j, (g i)ᴴ * g j + g j * (g i)ᴴ = if i = j then 1 else 0 := fun i j => by rw [add_comm, c]; simp only [eq_comm]
  refine ⟨κ, inferInstance, inferInstance, Sum.elim (fun i => g (.inl i)) fun i => (g (.inr i))ᴴ, k₀, fun i j => ?_, fun i j => ?_, fun i k => ?_⟩
  · cases i <;> cases j <;> simp [a, a', c, c']
  · cases i <;> cases j <;> simp [a, a', c, c']
  · simp [z]

theorem rep (κ : Type) [Fintype κ] [DecidableEq κ] : ∃ Φ : Matrix κ κ ℂ →+* Module.End ℂ (EuclideanSpace ℂ κ),
    (∀ A u v, ⟪Φ A u, v⟫_ℂ = ⟪u, Φ Aᴴ v⟫_ℂ) ∧ ∀ A k₀, (∀ k, A k k₀ = 0) → Φ A (EuclideanSpace.single k₀ 1) = 0 := by
  refine ⟨ContinuousLinearMap.toLinearMapRingHom.comp (toEuclideanCLM (𝕜 := ℂ) (n := κ)).toRingEquiv.toRingHom, fun A u v => ?_, fun A k₀ h => ?_⟩
  · show ⟪toEuclideanCLM (𝕜 := ℂ) (n := κ) A u, v⟫_ℂ = ⟪u, toEuclideanCLM (𝕜 := ℂ) (n := κ) (star A) v⟫_ℂ
    rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  · ext k
    show (A *ᵥ Pi.single k₀ 1) k = 0
    simp [h]

theorem v044035 (n : ℕ) : ∃ (κ : Type) (_ : Fintype κ) (e e' : Fin n ⊕ Fin n → Module.End ℂ (EuclideanSpace ℂ κ)) (v : EuclideanSpace ℂ κ),
    (∀ i u w, ⟪e i u, w⟫_ℂ = ⟪u, e' i w⟫_ℂ) ∧ (∀ i j, e i * e j + e j * e i = 0) ∧ (∀ i j, e' i * e' j + e' j * e' i = 0) ∧
    (∀ i j, e i * e' j + e' j * e i = if i = j then 1 else 0) ∧ ‖v‖ = 1 ∧ ∀ i, e' (.inl i) v = 0 ∧ e (.inr i) v = 0 := by
  obtain ⟨κ, _, _, e, k₀, a, c, z⟩ := v224196 n
  obtain ⟨Φ, h1, h2⟩ := rep κ
  refine ⟨κ, inferInstance, fun i => Φ (e i), fun i => Φ (e i)ᴴ, EuclideanSpace.single k₀ 1, fun i => h1 _, fun i j => ?_, fun i j => ?_, fun i j => ?_, by simp,
    fun i => ⟨h2 _ _ fun k => (z i k).1, h2 _ _ fun k => (z i k).2⟩⟩
  · rw [← map_mul, ← map_mul, ← map_add, a, map_zero]
  · rw [← map_mul, ← map_mul, ← map_add, ← conjTranspose_mul, ← conjTranspose_mul, ← conjTranspose_add, a, conjTranspose_zero, map_zero]
  · rw [← map_mul, ← map_mul, ← map_add, c]
    split_ifs <;> simp
end w341306.w776185.w735868

theorem w341306.w776185.w555415 : w341306.w776185.w677331 := fun n => by
  obtain ⟨κ, _, e, e', v, a, b, c, d, h⟩ := w341306.w776185.w735868.v044035 n
  exact ⟨_, inferInstance, inferInstance, inferInstance, e, e', v, ⟨a, b, c, d⟩, h⟩
