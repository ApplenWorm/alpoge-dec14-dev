import P.M22934
import P.M46687

set_option autoImplicit false
noncomputable section
namespace w581521.w476154.X
open Matrix Filter Topology
theorem w683382 {A : Type} [NormedCommRing A] {κ : Type} [DecidableEq κ] {r : ℝ} (w575353 : 0 ≤ r) {X Y Z : Matrix κ κ A} (x : w536022 r (X - 1))
    (y : w536022 r Y) (z : w536022 r (Z - 1)) : w536022 r (fromBlocks X Y 0 Z - 1) := by
  rw [← fromBlocks_one]
  rintro (i | i) (j | j)
  · exact x i j
  · simpa using y i j
  · simpa using w575353
  · exact z i j
theorem v748064 : w178750 := by
  intro HE w904492 p _ S ζ A c T κ _ _ ρ N hN Θ ε hc hm hS e
  have q0 := v308542 (p := p)
  obtain ⟨w027302, ha, ha'⟩ := hc ((p : ℝ)⁻¹ ^ 20) (by positivity)
  obtain ⟨M, hM, w234606⟩ := (T.w831843 N hN).2.2.1 w027302 ha
  obtain ⟨C, hC⟩ := HE p S ζ A c T M hM
  have m0 : 0 < max C 1 := one_pos.trans_le (le_max_right _ _)
  obtain ⟨d, d0, d1⟩ := NormedField.exists_norm_lt ℚ_[p] (r := min 1 (ε / max C 1)) (by positivity)
  have w807418 : d ≠ 0 := norm_pos_iff.1 d0
  have d2 : ‖d‖ ≤ 1 := d1.le.trans (min_le_left _ _)
  refine ⟨‖d‖ * (p : ℝ)⁻¹ ^ 20, by positivity, fun ρ' w223361 hc' hm' hS' h => ?_⟩
  have key : ∀ (g : S.G) (r : ℝ), 0 ≤ r → w536022 r (ρ g - 1) → w536022 (‖d‖ * r) (ρ' g - ρ g) →
      w536022 r (fromBlocks (ρ g) (d⁻¹ • (ρ' g - ρ g)) 0 (ρ' g) - 1) := fun g r w575353 a b => by
    refine w683382 w575353 a (mono (v680860 (norm_inv d).le b) (le_of_eq (by field_simp))) ?_
    simpa using add (mono b (mul_le_of_le_one_left w575353 d2)) a
  obtain ⟨w938284, s2, w570428⟩ := hC (κ ⊕ κ) (fun g => fromBlocks (ρ g) (d⁻¹ • (ρ' g - ρ g)) 0 (ρ' g)) (fun η w512593 => by
      obtain ⟨N₁, h1, a1⟩ := hc (‖d‖ * η) (by positivity)
      obtain ⟨N₂, h2, a2⟩ := hc' (‖d‖ * η) (by positivity)
      obtain ⟨N₃, h3, w166225⟩ := (T.w831843 N₁ h1).2.2.1 N₂ h2
      refine ⟨N₃, h3, fun g hg => key g η w512593.le (mono (a1 g (w166225 hg).1) (mul_le_of_le_one_left w512593.le d2)) ?_⟩
      simpa using v121055 (a2 g (w166225 hg).2) (a1 g (w166225 hg).1))
    ⟨by simp [hm.1, hm'.1], fun g hg k hk => by
      simp only [fromBlocks_multiply, hm.2 g (w234606 hg).1 k (w234606 hk).1, hm'.2 g (w234606 hg).1 k (w234606 hk).1, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, zero_add, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, Matrix.mul_sub, Matrix.sub_mul,
        sub_self, smul_zero, sub_add_sub_cancel']⟩
    fun g hg => key g _ (by positivity) (ha' g (w234606 hg).2) (h g (w234606 hg).1)
  have x := w904492 p S ζ A c T κ ρ (κ ⊕ κ) _ (fromRows 1 0) Θ w938284 hS s2 ⟨M, hM, fun g _ => by
    simp [fromBlocks_mul_fromRows, fromRows_mul]⟩
  have y := w904492 p S ζ A c T κ ρ' (κ ⊕ κ) _ (fromRows 1 (d • 1)) w223361 w938284 hS' s2 ⟨M, hM, fun g _ => by
    simp [fromBlocks_mul_fromRows, fromRows_mul, smul_smul, w807418]⟩
  intro i j
  have x' := congrFun (congrFun x (.inl i)) j
  have y' := congrFun (congrFun y (.inl i)) j
  simp [w342987.up, Matrix.mul_apply, Matrix.one_apply, apply_ite (algebraMap ℚ_[p] S.Λ)] at x' y'
  rw [Matrix.sub_apply, x', y', add_sub_cancel_left]
  refine (norm_mul_le _ _).trans ?_
  rw [norm_algebraMap', mul_comm]
  exact (mul_le_mul_of_nonneg_left ((w570428 _ _).trans (le_max_left C 1)) d0.le).trans
    ((le_div_iff₀ m0).1 (d1.le.trans (min_le_right _ _)))
end w581521.w476154.X
