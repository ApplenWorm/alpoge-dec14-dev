import P.M25476
import P.M67546
import P.M53121

noncomputable section

open MvPolynomial w439130.V.w052580 w439130.w633140 w439130.w772194 w439130.w733592.w965082

namespace w439130.w691679

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem w603308 (X : v827334 L K) (b : Fin (X.M + 1)) {A : MvPolynomial (Fin (X.M + 1)) L} {d : ℕ}
    (hA : A.IsHomogeneous d) : aeval X.x A / X.x b ^ d ∈ X.w667821 b := by
  have h : aeval X.x A / X.x b ^ d = aeval (fun i => X.x i / X.x b) A := by
    simp_rw [div_eq_inv_mul]
    rw [w306198 hA, inv_pow]
  rw [h, v827334.w667821, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨A, rfl⟩

theorem w625975 (X : v827334 L K) (T : Finset K) : ∃ (g : MvPolynomial (Fin (X.M + 1)) L) (d : ℕ),
    g.IsHomogeneous d ∧ aeval X.x g ≠ 0 ∧ ∀ a ∈ T, ∃ A : MvPolynomial (Fin (X.M + 1)) L, A.IsHomogeneous d ∧
      a * aeval X.x g = aeval X.x A := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, 0, isHomogeneous_one _ _, by simp, by simp⟩
  | insert a T _ ih =>
    obtain ⟨g, d, hg, hg0, hT⟩ := ih
    have ha : a ∈ IntermediateField.adjoin L (Set.range X.x) := X.w501751 ▸ trivial
    obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_range_iff L X.x a).1 ha
    by_cases hQ : aeval X.x Q = 0
    · refine ⟨g, d, hg, hg0, fun c hc => (Finset.mem_insert.1 hc).elim (fun h => ?_) (hT c)⟩
      exact ⟨0, isHomogeneous_zero _ _ _, by simp [h, hQ]⟩
    have hP' := (w913768 P).mul (isHomogeneous_X_pow (R := L) (0 : Fin (X.M + 1)) Q.totalDegree)
    have hQ' := (isHomogeneous_X_pow (R := L) (0 : Fin (X.M + 1)) P.totalDegree).mul (w913768 Q)
    refine ⟨_, _, hg.mul hQ', by simp [w064310 X.x_zero, X.x_zero, hg0, hQ], fun c hc => ?_⟩
    rcases Finset.mem_insert.1 hc with rfl | hc
    · refine ⟨_, hg.mul hP', ?_⟩
      simp only [map_mul, map_pow, aeval_X, w064310 X.x_zero, X.x_zero, one_pow, one_mul, mul_one]
      rw [mul_left_comm, div_mul_cancel₀ _ hQ]
    · obtain ⟨A, hA, h⟩ := hT c hc
      exact ⟨_, hA.mul hQ', by rw [map_mul, map_mul _ A, ← h, mul_assoc]⟩

theorem w602943 : v086179 := by
  rintro L K _ _ _ _ n T ⟨X₀⟩ hn
  obtain ⟨g, d, hg, hg0, hT⟩ := w625975 X₀ T
  obtain ⟨X, hX⟩ := v795747.w716043 v795747.w191258 v795747.w118091 w441560
    (v795747.w021059 w237359) L K X₀ n 1 d (fun _ => g) hn (fun _ => hg) ⟨0, hg0⟩
  refine ⟨X, fun b => (hX b).1, fun b q hq => ?_⟩
  obtain ⟨-, b₀, hb₀, h⟩ := hX b
  obtain ⟨z, e, l, hz, hD, -, hm, -⟩ := h q hq
  refine ⟨z, fun i => (hz i).1, hD, fun O hO hu a ha => ?_⟩
  obtain ⟨A, hA, w772803⟩ := hT a ha
  have hx := X₀.x_ne b₀
  have w333658 : ∏ i, z i ^ e i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hz i).2.1
  have h1 : (∏ i, z i ^ e i)⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (by simp [map_prod, hu])
  have h2 : a = aeval X₀.x A / X₀.x b₀ ^ d * ((∏ i, z i ^ e i) / (aeval X₀.x g / X₀.x b₀ ^ d)) * (∏ i, z i ^ e i)⁻¹ := by
    rw [← w772803]
    field_simp
  rw [h2]
  exact mul_mem (mul_mem (hO (w784135 q (hb₀ (w603308 X₀ b₀ hA)))) (hO hm)) h1

theorem w723870 : w161533 := by
  intro K _ _ X n hn hX
  obtain ⟨C, hC⟩ := w714974 ℂ K n X hn hX
  exact ⟨C.count, C.w492881, C.eqn, C.dim, C.homogeneous, fun y => (hC y).symm, fun y hy =>
    C.smooth y hy.1 ((hC y).2 hy).2⟩

end w439130.w691679
