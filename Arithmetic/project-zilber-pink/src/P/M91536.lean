import Mathlib

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w399838.w276988.w854751
open Matrix Finset
variable {n : ℕ}

theorem w314679 (V : Submodule ℚ (Fin n → ℚ)) : ∃ π : Matrix (Fin n) (Fin n) ℚ, πᵀ = π ∧ (∀ x, π *ᵥ x ∈ V) ∧ ∀ x ∈ V, π *ᵥ x = x := by
  let φ : V →ₗ[ℚ] Module.Dual ℚ V := LinearMap.mk₂ ℚ (fun u v => u.1 ⬝ᵥ v.1) (fun _ _ _ => add_dotProduct _ _ _)
    (fun _ _ _ => smul_dotProduct _ _ _) (fun _ _ _ => dotProduct_add _ _ _) fun _ _ _ => dotProduct_smul _ _ _
  choose u h using fun i => (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := φ) Subspace.dual_finrank_eq.symm).1
    ((injective_iff_map_eq_zero φ).2 fun u e => Subtype.ext (dotProduct_self_eq_zero.1 (LinearMap.congr_fun e u)))
    ((LinearMap.proj i).comp V.subtype)
  replace h : ∀ i (v : V), (u i).1 ⬝ᵥ v.1 = v.1 i := fun i v => LinearMap.congr_fun (h i) v
  have s : (of fun i => (u i).1)ᵀ = of fun i => (u i).1 :=
    Matrix.ext fun i j => (h i (u j)).symm.trans ((dotProduct_comm _ _).trans (h j (u i)))
  refine ⟨_, s, fun x => ?_, fun x m => funext fun i => h i ⟨x, m⟩⟩
  rw [← s, mulVec_transpose, vecMul_eq_sum]
  exact V.sum_mem fun i _ => V.smul_mem _ (u i).2

theorem w662640 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {A B : E →L[ℝ] E} (d : ‖A - B‖ < 1)
    (st : ∀ v, B v = (2 : ℝ) • v → B (A v) = (2 : ℝ) • A v) {v : E} (m : B v = (2 : ℝ) • v)
    (h : ∀ a b c e, a = A v - (2 : ℝ) • v → b = A a + a → c = A b - b → e = A c + (2 : ℝ) • c → A e = 0) : A v = (2 : ℝ) • v := by
  have k : ∀ (c : ℝ) v, B v = (2 : ℝ) • v → B (A v - c • v) = (2 : ℝ) • (A v - c • v) := fun c v m => by
    rw [map_sub, st v m, map_smul, m, smul_sub, smul_comm]
  have i : ∀ c ≤ (1 : ℝ), ∀ v, B v = (2 : ℝ) • v → A v - c • v = 0 → v = 0 := fun c l v m e => norm_le_zero_iff.1 (by
    have := (A - B).le_opNorm v
    rw [_root_.sub_apply, m, sub_eq_zero.1 e, ← sub_smul, norm_smul, Real.norm_of_nonpos (by linarith)] at this
    nlinarith [norm_nonneg v])
  have m1 := k 2 _ m
  have w066881 := k (-1) _ m1
  have w894543 := k 1 _ w066881
  exact sub_eq_zero.1 (i (-1) (by norm_num) _ m1 (i 1 le_rfl _ w066881 (i (-2) (by norm_num) _ w894543 (i 0 zero_le_one _ (k (-2) _ w894543) (by
    simpa only [neg_smul, one_smul, sub_neg_eq_add, zero_smul, sub_zero] using h _ _ _ _ rfl rfl rfl rfl)))))

theorem w834409 {V κ : Type} [AddCommGroup V] [Module ℝ V] (N : κ → V) (m : ℕ) : ∀ (e : Fin m → κ) (t : Fin m → ℝ), (∀ j, 0 ≤ t j) →
    ∃ (m' : ℕ) (e' : Fin m' → κ) (t' : Fin m' → ℝ), LinearIndependent ℝ (N ∘ e') ∧ (∀ j, 0 ≤ t' j) ∧
      ∑ j, t j • N (e j) = ∑ j, t' j • N (e' j) := by
  induction m with
  | zero => exact fun e t h => ⟨0, e, t, linearIndependent_empty_type, h, rfl⟩
  | succ m ih =>
    intro e t h
    by_cases l : ∀ g : Fin (m + 1) → ℝ, ∑ j, g j • N (e j) = 0 → ∀ j, g j ≤ 0
    · exact ⟨_, e, t, Fintype.linearIndependent_iff.2 fun g z j => (l g z j).antisymm (neg_nonpos.1 (l (-g) (by
        simpa using z) j)), h, rfl⟩
    push Not at l
    obtain ⟨g, z, j, p⟩ := l
    obtain ⟨k, w456038, w475049⟩ := exists_min_image (univ.filter (0 < g ·)) (fun j => t j / g j) ⟨j, by simpa using p⟩
    simp only [mem_filter, mem_univ, true_and] at w456038 w475049
    obtain ⟨m', e', t', a, b, c⟩ := ih (e ∘ k.succAbove) ((fun j => t j - t k / g k * g j) ∘ k.succAbove) fun j => sub_nonneg.2
      ((lt_or_ge 0 (g _)).elim (fun u => (le_div_iff₀ u).1 (w475049 _ u)) fun u =>
        (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (h k) w456038.le) u).trans (h _))
    refine ⟨m', e', t', a, b, Eq.trans ?_ c⟩
    have := Fin.sum_univ_succAbove (fun j => (t j - t k / g k * g j) • N (e j)) k
    rw [div_mul_cancel₀ _ w456038.ne', sub_self, zero_smul, zero_add] at this
    refine Eq.trans ?_ this
    simp only [sub_smul, mul_smul, sum_sub_distrib, ← smul_sum, z, smul_zero, sub_zero]

theorem w623496 (s : Fin n → ℝ) : ∃ (p : Fin n × Bool → Fin n → ℤ) (c : Fin n × Bool → ℝ),
    (∀ k, 0 ≤ c k ∧ ∀ i, |p k i - s i| ≤ n + 1) ∧ s = ∑ k, c k • fun i => (p k i : ℝ) := by
  refine ⟨fun k i => ⌊s i⌋ + if k.2 ∧ k.1 = i then n else 0, fun k => (if k.2 then Int.fract (s k.1) else 1 - Int.fract (s k.1)) / n,
    fun k => ⟨div_nonneg ?_ n.cast_nonneg, fun i => abs_le.2 ?_⟩, funext fun i => ?_⟩
  · split_ifs
    exacts [Int.fract_nonneg _, sub_nonneg.2 (Int.fract_lt_one _).le]
  · have := Int.floor_le (s i); have := Int.lt_floor_add_one (s i); have := n.cast_nonneg (α := ℝ)
    beta_reduce
    split_ifs <;> push_cast <;> constructor <;> linarith
  have n0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 i.pos.ne'
  rw [Finset.sum_apply, Fintype.sum_prod_type, sum_congr rfl (g := fun j => ⌊s i⌋ / n + if j = i then Int.fract (s i) else 0) fun j _ => by
    by_cases e : j = i <;> simp [e] <;> field_simp <;> ring]
  simp [sum_add_distrib, mul_div_cancel₀ _ n0]

end w399838.w276988.w854751
