import P.M02337

namespace w341306.w776185
open MvPolynomial
open scoped InnerProductSpace

theorem v683949.fin {ι T : Type} (s : Finset ι) (f : ι → T → ℝ) (V : T → ℝ) (hV : ∀ u, 0 ≤ V u)
    (h : ∀ a ∈ s, ∃ C, ∀ u, f a u ≤ C * V u) : ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ s, ∀ u, f a u ≤ C * V u := by
  choose! c hc using h
  refine ⟨∑ a ∈ s, |c a|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun a m u => (hc a m u).trans ?_⟩
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun a => |c a|) (fun _ _ => abs_nonneg _) m)) (hV u)

theorem v683949.v078602 {n : ℕ} {E : Type} [SeminormedAddCommGroup E] (f : Fin n → E) (b : ℝ) (h : ∀ i, ‖f i‖ ≤ b) :
    ‖∑ i, f i‖ ≤ n * b := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans_eq ?_)
  simp

theorem w844103 : v602443 → w064238 → v419420 := by
  intro hL hS n S _ _ M d F d2 hB
  have L : M.w725893 := hL n S M
  obtain ⟨-, ⟨s, hs, he⟩, -⟩ := hS n d
  have hV : ∀ u, 0 ≤ w687516 (M.D F) (M.D' F) u := fun u => by unfold w687516; positivity
  have hB1 := hB.1
  generalize w687516 (M.D F) (M.D' F) = V at hV hB1 ⊢
  obtain ⟨C, C0, hC⟩ := v683949.fin (s ×ˢ (Finset.univ : Finset (Fin n)))
    (fun q u => ‖M.m (pderiv q.2 (monomial q.1 (1 : ℂ))) u‖) V hV
    fun q m => hB1 _ (hs _ (Finset.mem_product.1 m).1).pderiv.totalDegree_le
  obtain ⟨K, K0, hK⟩ := v683949.fin (Finset.univ : Finset (Fin n)) (fun i u => ‖M.m (X i) u‖) V hV
    fun i _ => hB1 _ ((isHomogeneous_X ℂ i).totalDegree_le.trans (by omega))
  have key : ∀ ζ : w704041 n, ζ.IsHomogeneous d → ∀ i u, ‖M.m (pderiv i ζ) u‖ ≤ C * size ζ * V u := by
    intro ζ hζ i u
    obtain ⟨e1, e2⟩ := he ζ hζ
    have w694113 : M.m (pderiv i ζ) u = ∑ α ∈ s, ζ.coeff α • M.m (pderiv i (monomial α (1 : ℂ))) u := by
      conv_lhs => rw [e1]
      simp only [map_sum, Derivation.map_smul, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [w694113, e2, Finset.mul_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α m => ?_)
    rw [norm_smul, mul_comm C, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC (α, i) (Finset.mem_product.2 ⟨m, Finset.mem_univ _⟩) u) (norm_nonneg _)
  refine ⟨n * C + n * C * K + 1, by positivity, fun ζ hζ u v => ?_⟩
  have s0 : 0 ≤ size ζ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have u0 := hV u
  have v0 := hV v
  have a0 : n * (C * size ζ * V u) ≤ (n * C + n * C * K + 1) * size ζ * V u := by
    have : 0 ≤ (n * C * K + 1) * size ζ * V u := by positivity
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [v827334.A, LinearMap.sum_apply]
    exact (v683949.v078602 _ _ fun i => (L.enorm _ _).1.trans (key ζ hζ i u)).trans a0
  · rw [v827334.A', LinearMap.sum_apply]
    exact (v683949.v078602 _ _ fun i => (L.enorm _ _).2.trans ((L.w901410 _ _).trans_le (key ζ hζ i u))).trans a0
  · have e : (d : ℂ) * ⟪v, M.m ζ u⟫_ℂ = ∑ i, ⟪M.m' (X i) v, M.m (pderiv i ζ) u⟫_ℂ := by
      have e1 : M.m (∑ i, X i * pderiv i ζ) u = (d : ℂ) • M.m ζ u := by
        rw [hζ.sum_X_mul_pderiv, map_nsmul, LinearMap.smul_apply, Nat.cast_smul_eq_nsmul]
      rw [← inner_smul_right, ← e1, map_sum, LinearMap.sum_apply, inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(M.w818296 (X i)).symm, map_mul, Module.End.mul_apply]
    have b : ‖(d : ℂ) * ⟪v, M.m ζ u⟫_ℂ‖ ≤ n * (K * V v * (C * size ζ * V u)) := by
      rw [e]
      refine v683949.v078602 _ _ fun i => (norm_inner_le_norm _ _).trans ?_
      rw [L.w901410]
      exact mul_le_mul (hK i (Finset.mem_univ _) v) (key ζ hζ i u) (norm_nonneg _) (by positivity)
    rw [norm_mul, Complex.norm_natCast] at b
    have d1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    have c := le_mul_of_one_le_left (norm_nonneg ⟪v, M.m ζ u⟫_ℂ) d1
    have : 0 ≤ (n * C + 1) * size ζ * V v * V u := by positivity
    linarith
end w341306.w776185
