import Mathlib

set_option autoImplicit false
noncomputable section
namespace w399838.w276988.w001622
open MvPolynomial Matrix Metric
variable {σ μ : Type} [Fintype σ] [Fintype μ] {j : ℕ}

def v454453 (j : ℕ) (u : σ → ℂ) (t : Fin j → σ) : ℂ := ∏ l, u (t l)
omit [Fintype σ] in
theorem w152979 (a : ℂ) (u : σ → ℂ) : v454453 j (a • u) = a ^ j • v454453 j u := funext fun t => by
  simp [v454453, Finset.prod_mul_distrib]
theorem w507150 (u : σ → ℂ) (t : Fin j → σ) : ‖v454453 j u t‖ ≤ ‖u‖ ^ j := by
  rw [v454453, norm_prod]
  calc _ ≤ ∏ _l : Fin j, ‖u‖ := by gcongr; exact norm_le_pi_norm u _
    _ = _ := by simp
theorem rep {P : MvPolynomial σ ℂ} (h : P.IsHomogeneous j) : ∃ c, ∀ u, eval u P = c ⬝ᵥ v454453 j u := by
  classical
  have m : P ∈ homogeneousSubmodule σ ℂ j := h
  rw [← homogeneousSubmodule_one_pow, homogeneousSubmodule_one_eq_span_X, Submodule.span_pow] at m
  clear h
  induction m using Submodule.span_induction with
  | mem Q q =>
    obtain ⟨f, rfl⟩ := Set.mem_pow.1 q
    choose t ht using fun l => (f l).2
    exact ⟨Pi.single t 1, fun u => by simp [List.prod_ofFn, ← ht, v454453]⟩
  | zero => exact ⟨0, by simp⟩
  | add Q Q' _ _ a b =>
    obtain ⟨c, a⟩ := a
    obtain ⟨d, b⟩ := b
    exact ⟨c + d, fun u => by rw [map_add, a, b, add_dotProduct]⟩
  | smul z Q _ a =>
    obtain ⟨c, a⟩ := a
    exact ⟨z • c, fun u => by rw [smul_eval, a, smul_dotProduct, smul_eq_mul]⟩
theorem w443008 (c : (Fin j → σ) → ℂ) : ∃ P : MvPolynomial σ ℂ, P.IsHomogeneous j ∧ ∀ u, eval u P = c ⬝ᵥ v454453 j u :=
  ⟨∑ t, C (c t) * ∏ l, X (t l), IsHomogeneous.sum _ _ _ fun t _ => IsHomogeneous.C_mul (by
    simpa using IsHomogeneous.prod Finset.univ (fun l => (X (t l) : MvPolynomial σ ℂ)) (fun _ => 1) fun l _ =>
      isHomogeneous_X ℂ (t l)) _, fun u => by simp [v454453, dotProduct]⟩

theorem v072991 (W : Set (μ → ℂ)) : ∃ n ≤ Fintype.card μ, ∃ M : Matrix μ (Fin n) ℂ, (∀ a, Mᵀ a ∈ W) ∧
    (∃ N : Matrix (Fin n) μ ℂ, N * M = 1) ∧ ∀ v, (∀ c, (∀ w ∈ W, c ⬝ᵥ w = 0) → c ⬝ᵥ v = 0) → ∃ l, M *ᵥ l = v := by
  classical
  obtain ⟨f, m, e, i⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ W
  refine ⟨_, (Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card ℂ), (Matrix.of f)ᵀ, m, ?_, fun v h => ?_⟩
  · obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' (Matrix.of f)ᵀ)
      (LinearMap.ker_eq_bot.2 (Matrix.mulVec_injective_iff.2 i))
    exact ⟨LinearMap.toMatrix' g, by simpa [LinearMap.toMatrix'_comp] using congrArg LinearMap.toMatrix' hg⟩
  · have : v ∈ Submodule.span ℂ W := by
      by_contra n
      obtain ⟨φ, a, b⟩ := Submodule.exists_dual_map_eq_bot_of_notMem n inferInstance
      have k : ∀ w, (fun i => φ fun j => if i = j then 1 else 0) ⬝ᵥ w = φ w := fun w => by
        rw [LinearMap.pi_apply_eq_sum_univ φ w]; simp [dotProduct, mul_comm]
      exact a ((k v).symm.trans (h _ fun w x => (k w).trans (b.le ⟨w, Submodule.subset_span x, rfl⟩)))
    rw [← e] at this
    exact (Matrix.range_mulVecLin (Matrix.of f)ᵀ).ge this
theorem w375114 {n : ℕ} {M : Matrix μ (Fin n) ℂ} {N : Matrix (Fin n) μ ℂ} (e : N * M = 1) {L s m : ℝ} (hN : ∀ a i, ‖N a i‖ ≤ L)
    {c : μ → ℂ} (hc : ∀ a, ‖c ⬝ᵥ Mᵀ a‖ ≤ s) {l : Fin n → ℂ} (hm : ∀ i, ‖(M *ᵥ l) i‖ ≤ m) :
    ‖c ⬝ᵥ M *ᵥ l‖ ≤ n * (s * (Fintype.card μ * (L * m))) := by
  have b : ∀ a, ‖l a‖ ≤ Fintype.card μ * (L * m) := fun a => by
    rw [← one_mulVec l, ← e, ← mulVec_mulVec]
    exact (norm_sum_le_of_le Finset.univ fun i _ => norm_mul_le_of_le (hN a i) (hm i)).trans_eq (by simp)
  rw [dotProduct_mulVec]
  exact (norm_sum_le_of_le Finset.univ fun a _ => norm_mul_le_of_le (hc a) (b a)).trans_eq (by simp)

theorem w305471 {E G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup G] [NormedSpace ℂ G] {f : E → G} {c v : E}
    {p K : ℝ} (p1 : 1 ≤ p) (w490573 : p ≤ K) (d : DifferentiableOn ℂ f (ball c p⁻¹)) (b : ∀ v ∈ ball c p⁻¹, ‖f v‖ ≤ ‖f c‖ * K)
    (h : ‖v - c‖ ≤ p * (1 / (4 * K ^ 3))) : ‖f c‖ / 2 ≤ ‖f v‖ := by
  have p0 : 0 < p := by linarith
  have K0 : 0 < K := by linarith
  have s0 := norm_nonneg (f c)
  have h' : dist v c ≤ p⁻¹ / (4 * K) := by
    rw [dist_eq_norm]
    refine h.trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), le_inv_mul_iff₀ p0]
    nlinarith [mul_le_mul w490573 w490573 p0.le K0.le]
  have := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 2 * (‖f c‖ * K)) d (fun w m => mem_closedBall_iff_norm.2
    ((norm_sub_le _ _).trans (by nlinarith [b w m]))) (h'.trans_lt (div_lt_self (inv_pos.2 p0) (by linarith)))
  have e : 2 * (‖f c‖ * K) / p⁻¹ * (p⁻¹ / (4 * K)) = ‖f c‖ / 2 := by field_simp; ring
  have := (this.trans (mul_le_mul_of_nonneg_left h' (by positivity))).trans_eq e
  rw [dist_comm, dist_eq_norm] at this
  linarith [norm_sub_norm_le (f c) (f v)]
theorem w641148 {u : σ → ℂ} {s : ℝ} (s0 : 0 < s) (h : s / 2 ≤ ‖u‖) : ∃ i, u i ≠ 0 ∧ ‖(u i)⁻¹‖ ≤ 4 / s := by
  obtain ⟨i, l⟩ := not_forall.1 fun k : ∀ i, ‖u i‖ ≤ s / 4 => by
    linarith [(pi_norm_le_iff_of_nonneg (by positivity)).2 k]
  have l := not_le.1 l
  exact ⟨i, norm_pos_iff.1 (lt_trans (by positivity) l), by rw [norm_inv, ← inv_div]; exact inv_anti₀ (by positivity) l.le⟩
theorem v761359 {a x s s₀ K Y b : ℝ} {n m : ℕ} {L : ℝ} (s0 : 0 < s₀) (w833695 : 0 ≤ s) (x0 : 0 ≤ x) (w279962 : 0 ≤ Y) (w763331 : 0 ≤ L)
    (h : a ≤ n * ((4 / s₀) ^ j * s * (m * (L * Y)))) (k : x ≤ s₀ * K) (l : n * (m * (L * (4 * K) ^ j)) ≤ b) :
    a * x ^ j ≤ b * s * Y := by
  have e : (4 / s₀) ^ j * (s₀ * K) ^ j = (4 * K) ^ j := by rw [← mul_pow]; congr 1; field_simp
  calc a * x ^ j ≤ n * ((4 / s₀) ^ j * s * (m * (L * Y))) * (s₀ * K) ^ j := by gcongr
    _ = n * (m * (L * (4 * K) ^ j)) * s * Y := by rw [← e]; ring
    _ ≤ _ := by gcongr

end w399838.w276988.w001622
