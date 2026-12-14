module
public import P.M59692
public import P.M44291

@[expose] public section

noncomputable section
namespace w387988.w430892.w603568
open MvPolynomial

theorem w463349 {κ K : Type} [Field κ] [Field K] [Algebra κ K] {d A : ℕ} (y : Fin d → K)
    (α : Fin d → Fin A) (c : κ) :
    aeval y (monomial (Finsupp.equivFunOnFinite.symm fun k => (α k : ℕ)) c) = c • ∏ k, y k ^ (α k : ℕ) := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Algebra.smul_def]
  simp

theorem w581520 {κ K : Type} [Field κ] [Field K] [Algebra κ K] {d A : ℕ} {y : Fin d → K}
    (hy : AlgebraicIndependent κ y) {ι : Type} [Fintype ι] {b : ι → K}
    (hb : LinearIndependent (IntermediateField.adjoin κ (Set.range y)) b) :
    LinearIndependent κ fun q : ι × (Fin d → Fin A) => b q.1 * ∏ k, y k ^ (q.2 k : ℕ) := by
  classical
  rw [Fintype.linearIndependent_iff] at hb ⊢
  intro c hc q
  have hmem : ∀ x, ∑ α : Fin d → Fin A, c (x, α) • ∏ k, y k ^ (α k : ℕ) ∈ IntermediateField.adjoin κ (Set.range y) :=
    fun x => IntermediateField.sum_mem _ fun α _ => IntermediateField.smul_mem _
      (IntermediateField.prod_mem _ fun k _ => pow_mem (IntermediateField.subset_adjoin κ _ (Set.mem_range_self k)) _)
  have h0 := hb (fun x => (⟨_, hmem x⟩ : IntermediateField.adjoin κ (Set.range y))) ?_ q.1
  · have h1 : ∑ α : Fin d → Fin A, c (q.1, α) • ∏ k, y k ^ (α k : ℕ) = 0 := by
      simpa using congrArg (fun z : IntermediateField.adjoin κ (Set.range y) => (z : K)) h0
    have h2 : aeval y (∑ α : Fin d → Fin A,
        monomial (Finsupp.equivFunOnFinite.symm fun k => (α k : ℕ)) (c (q.1, α))) = 0 := by
      rw [map_sum]
      simpa only [w463349] using h1
    have h3 := congrArg (fun P => P.coeff (Finsupp.equivFunOnFinite.symm fun k => (q.2 k : ℕ)))
      (hy.eq_zero_of_aeval_eq_zero _ h2)
    have hinj : Function.Injective fun α : Fin d → Fin A =>
        Finsupp.equivFunOnFinite.symm fun k => (α k : ℕ) := by
      intro α β h
      funext k
      exact Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective h) k)
    simp only [coeff_sum, coeff_monomial] at h3
    rw [Finset.sum_eq_single q.2 (fun β _ hβ => if_neg fun h => hβ (hinj h)) (by simp), if_pos rfl] at h3
    simpa using h3
  · rw [← hc, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [smul_mul_assoc, mul_comm]

end w387988.w430892.w603568

namespace w387988.w430892
open MvPolynomial w603568

theorem w102208 : w603568 := by
  intro κ K n _ _ _ _ ξ hξ d hd
  classical
  haveI : Fintype n := Fintype.ofFinite n
  obtain ⟨C₀, hC₀⟩ := w558616 ξ hξ hd
  refine ⟨C₀ * (d + 1) ^ d, fun D f hD hf hy => ?_⟩
  set y : Fin d → K := fun i => aeval ξ (f (some i)) / aeval ξ (f none) with w964859
  have w029106 : aeval ξ (f none) ≠ 0 ∨ d = 0 := by
    by_contra! h
    obtain ⟨h1, h2⟩ := h
    exact hy.ne_zero ⟨0, Nat.pos_of_ne_zero h2⟩ (by simp [y, h1])
  refine rank_le fun s hs => ?_
  choose r q hq hrq using fun x : s => w887086 (κ := κ) (i := ξ) (x := (x : K)) (by rw [hξ]; trivial)
  set Q := ∏ x, aeval ξ (q x)
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.2 fun x _ => hq x
  let p : s → MvPolynomial n κ := fun x => r x * ∏ x' ∈ Finset.univ.erase x, q x'
  have hp : ∀ x : s, (x : K) * Q = aeval ξ (p x) := by
    intro x
    simp only [p, Q, map_mul, map_prod, ← hrq x, mul_assoc]
    rw [Finset.mul_prod_erase _ (fun x' => aeval ξ (q x')) (Finset.mem_univ _)]
  have hb : LinearIndependent (IntermediateField.adjoin κ (Set.range y)) fun x : s => aeval ξ (p x) := by
    have := hs.map' (LinearMap.mulRight (IntermediateField.adjoin κ (Set.range y)) Q)
      (LinearMap.ker_eq_bot.2 (mul_left_injective₀ hQ))
    convert this using 1
    funext x
    simp [hp]
  set B := Finset.univ.sup fun x => (p x).totalDegree
  set A := B + 1
  set F := aeval ξ (f none) ^ (d * A)
  have hF : F ≠ 0 := by
    rcases w029106 with h | h
    · exact pow_ne_zero _ h
    · simp [F, h]
  have hli := (w581520 (A := A) hy hb).map' (LinearMap.mulRight κ F)
    (LinearMap.ker_eq_bot.2 (mul_left_injective₀ hF))
  have w795580 : ∀ z : s × (Fin d → Fin A), ∃ P : MvPolynomial n κ, P.totalDegree ≤ B + d * A * D ∧
      aeval ξ P = (LinearMap.mulRight κ F) (aeval ξ (p z.1) * ∏ k, y k ^ (z.2 k : ℕ)) := by
    rintro ⟨x, α⟩
    have hsum : ∑ k, (α k : ℕ) ≤ d * A := by
      calc ∑ k, (α k : ℕ) ≤ ∑ _k : Fin d, A := Finset.sum_le_sum fun k _ => (α k).isLt.le
        _ = d * A := by simp
    refine ⟨p x * (∏ k, f (some k) ^ (α k : ℕ)) * f none ^ (d * A - ∑ k, (α k : ℕ)), ?_, ?_⟩
    · have e0 : (p x).totalDegree ≤ B := Finset.le_sup (f := fun x => (p x).totalDegree) (Finset.mem_univ x)
      have e1 : (∏ k, f (some k) ^ (α k : ℕ)).totalDegree ≤ (∑ k, (α k : ℕ)) * D := by
        refine (totalDegree_finsetProd _ _).trans ?_
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun k _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hf _))
      have e2 : (f none ^ (d * A - ∑ k, (α k : ℕ))).totalDegree ≤ (d * A - ∑ k, (α k : ℕ)) * D :=
        (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hf _))
      calc _ ≤ (p x).totalDegree + (∏ k, f (some k) ^ (α k : ℕ)).totalDegree +
            (f none ^ (d * A - ∑ k, (α k : ℕ))).totalDegree :=
            (totalDegree_mul _ _).trans (Nat.add_le_add_right (totalDegree_mul _ _) _)
        _ ≤ B + (∑ k, (α k : ℕ)) * D + (d * A - ∑ k, (α k : ℕ)) * D := Nat.add_le_add (Nat.add_le_add e0 e1) e2
        _ = B + d * A * D := by rw [add_assoc, ← add_mul, Nat.add_sub_cancel' hsum]
    · simp only [LinearMap.mulRight_apply, map_mul, map_prod, map_pow, F, mul_assoc]
      congr 1
      rcases w029106 with h | h
      · have key : ∏ k, aeval ξ (f (some k)) ^ (α k : ℕ) =
            (∏ k, y k ^ (α k : ℕ)) * aeval ξ (f none) ^ (∑ k, (α k : ℕ)) := by
          rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun k _ => ?_
          rw [← mul_pow]
          simp only [w964859]
          rw [div_mul_cancel₀ _ h]
        rw [key, mul_assoc, ← pow_add, Nat.add_sub_cancel' hsum]
      · subst h
        simp
  have hcard := hC₀ (B + d * A * D) _ hli w795580
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe] at hcard
  have hA : 0 < A ^ d := by positivity
  have hle : B + d * A * D + 1 ≤ (d + 1) * D * A := by
    have h1 : A ≤ D * A := Nat.le_mul_of_pos_left A hD
    have e : B + 1 = A := rfl
    calc B + d * A * D + 1 = (B + 1) + d * A * D := by ring
      _ = A + d * A * D := by rw [e]
      _ ≤ D * A + d * A * D := Nat.add_le_add_right h1 _
      _ = (d + 1) * D * A := by ring
  have h3 : s.card * A ^ d ≤ C₀ * (d + 1) ^ d * D ^ d * A ^ d :=
    calc s.card * A ^ d ≤ C₀ * (B + d * A * D + 1) ^ d := hcard
      _ ≤ C₀ * ((d + 1) * D * A) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle _)
      _ = C₀ * (d + 1) ^ d * D ^ d * A ^ d := by rw [mul_pow, mul_pow, ← mul_assoc, ← mul_assoc]
  exact Nat.le_of_mul_le_mul_right h3 hA

end w387988.w430892
