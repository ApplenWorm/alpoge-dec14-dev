import P.M86570
import P.M60607

namespace w595962.v240081.w333016

open w242173.K w123946

variable {g g' G : ℕ}

theorem w855526 : Submodule.span ℝ (Set.range (v382633 : w811617 (Fin g) → V (Fin g))) = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  have w573381 : v = ∑ i, (v.1 i • v382633 ((Pi.single i 1, 0) : w811617 (Fin g)) +
      v.2 i • v382633 ((0, Pi.single i 1) : w811617 (Fin g))) := by
    ext j <;> simp [v382633, Pi.single_apply, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply,
      apply_ite ((↑) : ℚ → ℝ)]
  rw [w573381]
  exact Submodule.sum_mem _ fun i _ => Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))

private def w729542 {n : ℕ} (π : ℝ →ₗ[ℚ] ℚ) : V (Fin n) →ₗ[ℚ] w811617 (Fin n) where
  toFun v := (fun i => π (v.1 i), fun i => π (v.2 i))
  map_add' u v := by ext <;> simp
  map_smul' t v := by ext <;> simp

private theorem w707395 {n : ℕ} (π : ℝ →ₗ[ℚ] ℚ) (r : ℝ) (q : w811617 (Fin n)) :
    w729542 π (r • v382633 q) = π r • q := by
  ext i
  · change π (r * (q.1 i : ℝ)) = π r * q.1 i
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  · change π (r * (q.2 i : ℝ)) = π r * q.2 i
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

private theorem w643960 {n m : ℕ} (π : ℝ →ₗ[ℚ] ℚ) (w794137 : w811617 (Fin n) →ₗ[ℚ] w811617 (Fin m))
    (w975152 : V (Fin n) →ₗ[ℝ] V (Fin m)) (hT : ∀ a, w975152 (v382633 a) = v382633 (w794137 a)) (v : V (Fin n)) :
    w729542 π (w975152 v) = w794137 (w729542 π v) := by
  have key : ∀ u ∈ Submodule.span ℝ (Set.range (v382633 : w811617 (Fin n) → V (Fin n))),
      ∀ r : ℝ, w729542 π (w975152 (r • u)) = w794137 (w729542 π (r • u)) := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨q, rfl⟩ := hu
      intro r
      rw [w975152.map_smul, hT, w707395, w707395, map_smul]
    | zero => intro r; simp
    | add u w _ _ hu hw =>
      intro r
      simp only [smul_add, map_add]
      rw [hu r, hw r]
    | smul s u _ hu =>
      intro r
      rw [smul_smul]
      exact hu (r * s)
  simpa using key v (by rw [w855526]; exact Submodule.mem_top) 1

theorem w919977 (w763350 : w811617 (Fin g) →ₗ[ℚ] w811617 (Fin G)) (w876892 : V (Fin g) →ₗ[ℝ] V (Fin G))
    (hψ : ∀ a, w876892 (v382633 a) = v382633 (w763350 a)) (φQ : w811617 (Fin g') →ₗ[ℚ] w811617 (Fin G)) (w787475 : V (Fin g') →ₗ[ℝ] V (Fin G))
    (hφ : ∀ a, w787475 (v382633 a) = v382633 (φQ a)) (w : w811617 (Fin G)) (x : V (Fin g)) (y : V (Fin g'))
    (h : w876892 x - w787475 y = v382633 w) : ∃ x₀ y₀, w763350 x₀ - φQ y₀ = w := by
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℝ)
    (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  have h1 : π 1 = 1 := by simpa using LinearMap.congr_fun hπ 1
  refine ⟨w729542 π x, w729542 π y, ?_⟩
  rw [← w643960 π w763350 w876892 hψ, ← w643960 π φQ w787475 hφ, ← map_sub, h, ← one_smul ℝ (v382633 w),
    w707395, h1, one_smul]

theorem w769568 (w763350 : w811617 (Fin g) →ₗ[ℚ] w811617 (Fin G)) (w876892 : V (Fin g) →ₗ[ℝ] V (Fin G))
    (hψ : ∀ a, w876892 (v382633 a) = v382633 (w763350 a)) (φQ : w811617 (Fin g') →ₗ[ℚ] w811617 (Fin G)) (w787475 : V (Fin g') →ₗ[ℝ] V (Fin G))
    (hφ : ∀ a, w787475 (v382633 a) = v382633 (φQ a)) (x : V (Fin g)) (y : V (Fin g')) (h : w876892 x = w787475 y) :
    x ∈ Submodule.span ℝ (v382633 '' ((LinearMap.range φQ).comap w763350 : Set (w811617 (Fin g)))) := by
  classical
  let B := Module.Basis.ofVectorSpace ℚ ℝ
  have hU : ∀ b, w729542 (B.coord b) x ∈ (LinearMap.range φQ).comap w763350 := fun b =>
    Submodule.mem_comap.2 (LinearMap.mem_range.2 ⟨w729542 (B.coord b) y, by
      rw [← w643960 _ φQ w787475 hφ, ← h, w643960 _ w763350 w876892 hψ]⟩)
  let S := Finset.univ.biUnion fun j => (B.repr (x.1 j)).support ∪ (B.repr (x.2 j)).support
  have key : ∀ t : ℝ, (B.repr t).support ⊆ S → t = ∑ b ∈ S, B b * (B.repr t b : ℝ) := by
    intro t ht
    conv_lhs => rw [← B.linearCombination_repr t, Finsupp.linearCombination_apply]
    rw [Finsupp.sum_of_support_subset _ ht (fun i a => a • B i) (fun i _ => zero_smul ℚ (B i))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Rat.smul_def, mul_comm]
  have hx : x = ∑ b ∈ S, B b • v382633 (w729542 (B.coord b) x) := by
    ext j
    · simpa [w729542, v382633, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply] using key (x.1 j) fun b hb =>
        Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_union_left _ hb⟩
    · simpa [w729542, v382633, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply] using key (x.2 j) fun b hb =>
        Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_union_right _ hb⟩
  rw [hx]
  exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hU b, rfl⟩)

end w595962.v240081.w333016
