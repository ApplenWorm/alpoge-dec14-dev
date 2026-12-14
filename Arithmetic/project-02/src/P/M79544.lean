import P.M70292
noncomputable section
namespace w439130.w618655
namespace w386142
open MvPolynomial V.w052580 w824234

def w767388 (E : List v107705) (x : ℕ → ℂ) (n : ℕ) (D : MvPolynomial ℕ ℤ) (w101355 R : ℕ → MvPolynomial ℕ ℤ) : Prop :=
  aeval x D ≠ 0 ∧ ∀ θ : ℂ, aeval x D * θ ^ (n + 1) + ∑ k ∈ Finset.range (n + 1), aeval x (w101355 k) * θ ^ k = 0 →
    ∀ c ∈ E, c.val (w392675 x fun i => if i < w375114 E then aeval (v189870 θ x) (R i) / aeval x D else 0) = 0

theorem w556846 (x : ℕ → ℂ) (D : MvPolynomial ℕ ℤ) (p : Polynomial (IntermediateField.adjoin ℚ (Set.range x)))
    (P : ℕ → MvPolynomial ℕ ℤ) (hP : ∀ k, (p.coeff k : ℂ) * aeval x D = aeval x (P k)) (s : ℂ) :
    aeval (v189870 s x) (∑ k ∈ Finset.range (p.natDegree + 1), rename Nat.succ (P k) * X 0 ^ k) =
      aeval x D * Polynomial.aeval s p := by
  rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  simp only [map_sum, map_mul, map_pow, aeval_rename, aeval_X]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e1 : (v189870 s x ∘ Nat.succ) = x := rfl
  have e0 : v189870 s x 0 = s := rfl
  rw [e1, e0, ← hP k, Algebra.smul_def, IntermediateField.algebraMap_apply]
  ring

theorem v392561 (w344057 : w799279) (E : List v107705) (x : ℕ → ℂ) (hs : v922859 E x) :
    ∃ n D w101355 R, w767388 E x n D w101355 R := by
  classical
  obtain ⟨y, hy, halg⟩ := w344057.witness E x hs
  obtain ⟨θ, hθ, q, hq⟩ := v418731 E x y hy halg
  let W := minpoly (IntermediateField.adjoin ℚ (Set.range x)) θ
  have hN : 0 < W.natDegree := minpoly.natDegree_pos hθ
  have w295639 : W.coeff W.natDegree = 1 := (minpoly.monic hθ).coeff_natDegree
  let l : List ℂ := (List.range (W.natDegree + 1)).map (fun k => (W.coeff k : ℂ)) ++
    (List.range (w375114 E)).flatMap fun i => (List.range ((q i).natDegree + 1)).map fun k => ((q i).coeff k : ℂ)
  have hl : ∀ z ∈ l, z ∈ IntermediateField.adjoin ℚ (Set.range x) := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hz
      exact (W.coeff k).2
    · obtain ⟨i, -, hz⟩ := List.mem_flatMap.mp hz
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hz
      exact ((q i).coeff k).2
  obtain ⟨D, hD, hP⟩ := w816503 x l hl
  have w755951 : ∀ k, ∃ P : MvPolynomial ℕ ℤ, (W.coeff k : ℂ) * aeval x D = aeval x P := by
    intro k
    by_cases hk : k < W.natDegree + 1
    · exact hP _ (List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))
    · refine ⟨0, ?_⟩
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  have w158248 : ∀ i k, ∃ P : MvPolynomial ℕ ℤ, i < w375114 E → ((q i).coeff k : ℂ) * aeval x D = aeval x P := by
    intro i k
    by_cases hi : i < w375114 E
    · by_cases hk : k < (q i).natDegree + 1
      · obtain ⟨P, e⟩ := hP _ (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨i, List.mem_range.mpr hi, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩⟩))
        exact ⟨P, fun _ => e⟩
      · refine ⟨0, fun _ => ?_⟩
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp
    · exact ⟨0, fun h => absurd h hi⟩
  choose w101355 w755951 using w755951
  choose w299855 w158248 using w158248
  let R : ℕ → MvPolynomial ℕ ℤ := fun i =>
    ∑ k ∈ Finset.range ((q i).natDegree + 1), rename Nat.succ (w299855 i k) * X 0 ^ k
  have hR : ∀ i < w375114 E, ∀ s, aeval (v189870 s x) (R i) = aeval x D * Polynomial.aeval s (q i) :=
    fun i hi s => w556846 x D (q i) (w299855 i) (fun k => w158248 i k hi) s
  have w179694 : ∀ s : ℂ, aeval x D * s ^ (W.natDegree - 1 + 1) +
      ∑ k ∈ Finset.range (W.natDegree - 1 + 1), aeval x (w101355 k) * s ^ k = aeval x D * Polynomial.aeval s W := by
    intro s
    rw [Nat.sub_add_cancel hN, Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, w295639, mul_add, Finset.mul_sum]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [← w755951 k, Algebra.smul_def, IntermediateField.algebraMap_apply]
      ring
    · simp
  refine ⟨W.natDegree - 1, D, w101355, R, hD, fun θ' w425588 c hc => ?_⟩
  rw [w179694] at w425588
  have w547309 : Polynomial.aeval θ' W = 0 := (mul_eq_zero.mp w425588).resolve_left hD
  have := hq θ' w547309 c hc
  refine Eq.trans ?_ this
  congr 2
  funext i
  by_cases hi : i < w375114 E
  · simp only [hi, ite_true]
    rw [hR i hi, mul_div_cancel_left₀ _ hD]
  · simp [hi]

end w386142
end w439130.w618655
