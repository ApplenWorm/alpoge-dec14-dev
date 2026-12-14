import P.M22934
import P.M46687

set_option autoImplicit false
noncomputable section
namespace w581521.w476154.X
open Matrix Filter Topology
theorem w910061 : w748115 := by
  rintro p _ S S' f κ _ _ ρ ρ' Θ hf h ⟨B, B', C, N, hN, e, hB⟩
  obtain ⟨N', hN', h'⟩ := h N hN
  have w357546 : ∀ X Y : Matrix κ κ S.Λ, (X * Y).map f = X.map f * Y.map f := fun X Y => by ext i j; simp [Matrix.mul_apply]
  have f1 : (1 : Matrix κ κ S.Λ).map f = 1 := Matrix.map_one _ (map_zero _) (map_one _)
  have w338389 : ∀ X : Matrix κ κ ℚ_[p], (S.up X).map f = S'.up X := fun X => by ext i j; simp [w342987.up]
  refine ⟨B.map f, B'.map f, C, N', hN', by rw [← w357546, e, f1], fun σ hσ => ?_⟩
  obtain ⟨g, hg, a, b, c⟩ := h' σ hσ
  have fa : (B.map f).map (S'.a σ) = (B.map (S.a g)).map f := by ext i j; simp [c]
  have hz : S'.z σ = S.z g := by simp [w342987.z, b]
  rw [a, fa, ← w338389, hz]
  refine ⟨fun i j τ hτ => ?_, ?_⟩
  · obtain ⟨g', hg', -, -, c'⟩ := h' τ hτ
    rw [← w357546, ← w357546, Matrix.map_apply, ← c', (hB g hg).1 i j g' hg']
  · rw [← w357546, ← w357546, ← f1]
    intro i j
    have := (hf _).trans ((hB g hg).2 i j)
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, map_sub, map_smul] at this ⊢
    exact this
theorem v116123 {p : ℕ} [Fact p.Prime] (z : ℚ_[p]) (h0 : ‖z‖ ≤ 1) (h1 : ‖z + 1‖ = 1) (w : ℤ) : ‖(z + 1) ^ w - 1 - z * w‖ ≤ ‖z‖ ^ 2 := by
  have u0 : z + 1 ≠ 0 := norm_pos_iff.1 (h1 ▸ one_pos)
  have a : ∀ v : ℤ, ‖(v : ℚ_[p]) * z ^ 2‖ ≤ ‖z‖ ^ 2 := fun v => by
    rw [norm_mul, norm_pow]; exact mul_le_of_le_one_left (by positivity) (Padic.norm_int_le_one v)
  have e : ∀ v : ℤ, (z + 1) ^ (v + 1) - 1 - z * (v + 1 : ℤ) = ((z + 1) ^ v - 1 - z * v) * (z + 1) + v * z ^ 2 := fun v => by
    rw [zpow_add_one₀ u0]; push_cast; ring
  induction w using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rwa [norm_mul, h1, mul_one]) (a _))
  | pred n ih =>
    have := e (-n - 1)
    rw [sub_add_cancel] at this
    have e' := (sub_eq_iff_eq_add.2 this).symm
    rw [← mul_one ‖(z + 1) ^ (-(n : ℤ) - 1) - 1 - _‖, ← h1, ← norm_mul, e', sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (by rw [norm_neg]; exact a _))
theorem w427508 {p : ℕ} [Fact p.Prime] (S : w342987 p) (g : S.G) : ‖S.z g + 1‖ = 1 ∧ ‖S.z g‖ ≤ 1 := by
  have a : ‖((S.χ g : ℤ_[p]) : ℚ_[p])‖ = 1 := PadicInt.norm_units (S.χ g)
  refine ⟨by simpa [w342987.z] using a, ?_⟩
  rw [w342987.z, sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a.le (by simp))
theorem w471465 : w279745 := by
  rintro p _ S ζ A _ T κ _ _ ρ w ⟨N, hN, h⟩
  refine ⟨1, 1, 1, N, hN, Matrix.mul_one _, fun g hg => ?_⟩
  rw [w664319, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, h g hg]
  refine ⟨fun i j k _ => by simp [w342987.up], fun i j => ?_⟩
  by_cases e : i = j
  · subst e
    have : (S.up (diagonal fun i => (S.z g + 1) ^ w i) - 1 - S.z g • diagonal fun i => (w i : S.Λ)) i i =
        algebraMap ℚ_[p] S.Λ ((S.z g + 1) ^ w i - 1 - S.z g * w i) := by
      simp only [w342987.up, Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, diagonal_apply_eq, Matrix.one_apply_eq]
      rw [Algebra.smul_def, map_sub, map_sub, map_mul, map_one, map_intCast]
    rw [this, norm_algebraMap', one_mul]
    exact v116123 _ (w427508 S g).2 (w427508 S g).1 _
  · simp [w342987.up, e, Matrix.one_apply]
theorem v048702 : w037117 := by
  rintro H p _ S ζ A c T κ _ _ ρ Θ g hm hS
  obtain ⟨B, B', C, N, hN, e, hB⟩ := id hS
  have nN := (T.w831843 N hN).1
  have w391106 : ∀ h ∈ N, g⁻¹ * h * g ∈ N := fun h hh => by simpa using nN.conj_mem h hh g⁻¹
  refine H p S ζ A c T κ (fun h => ρ (g⁻¹ * h * g)) κ ρ (ρ g) _ _
    ⟨B.map (S.a g), B'.map (S.a g), C, N, hN, by rw [← w487337, e, w664319], fun h hh => ?_⟩ hS ⟨N, hN, fun h _ => ?_⟩
  · have a : (B.map (S.a g)).map (S.a h) = (B.map (S.a (g⁻¹ * h * g))).map (S.a g) := by
      rw [w973359, w973359]; congr 3; group
    have hz : S.z h = S.z (g⁻¹ * h * g) := by
      have : S.χ (g⁻¹ * h * g) = S.χ h := by rw [map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel, one_mul]
      rw [w342987.z, w342987.z, this]
    obtain ⟨x, y⟩ := hB _ (w391106 h hh)
    rw [a, ← w383175 S g (ρ _), hz]
    refine ⟨fun i j k hk => ?_, ?_⟩
    · rw [← w487337, ← w487337, Matrix.map_apply]
      conv_rhs => rw [← x i j _ (w391106 k hk)]
      rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, ← map_mul, ← map_mul]; congr 2; group
    · rw [← w487337, ← w487337, ← w664319 S g]
      intro i j
      have := (T.iso g _).le.trans (y i j)
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, map_sub, map_smul] at this ⊢
      exact this
  · rw [← hm.2 _ trivial _ trivial, ← hm.2 _ trivial _ trivial]; congr 1; group
end w581521.w476154.X
