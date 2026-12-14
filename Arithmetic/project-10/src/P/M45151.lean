module
public import P.M46548

@[expose] public section

namespace w387988

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private theorem w046747 {W : WeierstrassCurve ℤ_[p]}
    {P : (W.baseChange ℚ_[p]).toAffine.Point} (hP : P ∉ w311478 W) :
    ∃ x y h, P = .some x y h ∧ w432404 W x y := by
  simp only [w311478, Set.mem_ofPred_eq] at hP
  push Not at hP
  exact hP

private theorem w206668 {x : ℚ_[p]} {n : ℕ} (h₁ : ‖x‖ < 1)
    (h₂ : (p : ℝ) ^ (-(n : ℤ)) < ‖x‖ ^ 2) :
    ∃ i < (n - 1) / 2, ‖x‖ = (p : ℝ) ^ (-((i : ℤ) + 1)) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hx : x ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow two_ne_zero] at h₂
    linarith [zpow_pos (zero_lt_one.trans hp) (-(n : ℤ))]
  rw [Padic.norm_eq_zpow_neg_valuation hx] at h₁ h₂ ⊢
  rw [← zpow_natCast, ← zpow_mul, zpow_lt_zpow_iff_right₀ hp] at h₂
  rw [← zpow_zero (p : ℝ), zpow_lt_zpow_iff_right₀ hp] at h₁
  refine ⟨(x.valuation - 1).toNat, by omega, ?_⟩
  congr 1
  omega

theorem w999915 : w966323 := by
  intro hcover w523213 hodd w286148 p _ W hW
  classical
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  set n := W.b₈.valuation
  have w960011 : ‖W.b₈‖ = (p : ℝ) ^ (-(n : ℤ)) := PadicInt.norm_eq_zpow_neg_valuation hW.2.2.2.2
  have hn₁ : 1 ≤ n := by
    have h := (PadicInt.norm_lt_one_iff_dvd _).2 hW.2.2.2.1
    rw [w960011, ← zpow_zero (p : ℝ), zpow_lt_zpow_iff_right₀ hp] at h
    omega
  have hsub : ∀ P ∈ w311478 W, P ∈ AddSubgroup.closure (w311478 W) :=
    fun _ hP => AddSubgroup.subset_closure hP
  let A : Set (W.baseChange ℚ_[p]).toAffine.Point := {P | ‖P.xRep 0‖ ^ 2 ≤ ‖W.b₈‖}
  let S := if Even n then [A] else []
  let T := (List.range ((n - 1) / 2)).map fun i : ℕ =>
    {P : (W.baseChange ℚ_[p]).toAffine.Point | ‖P.xRep 0‖ = (p : ℝ) ^ (-((i : ℤ) + 1))}
  have key := hcover _ (AddSubgroup.closure (w311478 W)) S T ?_ ?_ ?_
  · refine ⟨key.1, key.2.trans ?_⟩
    simp only [S, T, List.length_map, List.length_range]
    split_ifs with he <;> simp only [List.length_cons, List.length_nil] <;>
      rw [Nat.even_iff] at he <;> omega
  · intro B hB P hP Q hQ
    simp only [S] at hB
    split_ifs at hB
    · rw [List.mem_singleton] at hB
      subst hB
      exact hsub _ ((w286148 p W P Q hW).2 hP hQ)
    · simp at hB
  · intro B hB P hP Q hQ
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hB
    rw [Set.mem_ofPred_eq] at hP hQ
    exact ((w286148 p W P Q hW).1 (hP.trans hQ.symm)).imp (hsub _) (hsub _)
  · intro P
    by_cases hP : P ∈ w311478 W
    · exact .inl (hsub _ hP)
    right
    obtain ⟨x, y, h, rfl, hs⟩ := w046747 hP
    have hx₁ := w523213 p W x y hW h.1 hs
    by_cases hle : ‖x‖ ^ 2 ≤ ‖W.b₈‖
    · have he : Even n := by
        by_contra ho
        exact (hodd p W x y hW (Nat.not_even_iff_odd.1 ho) h.1).not_ge hle
      exact .inl ⟨A, by simp [S, he], by simpa [A] using hle⟩
    · obtain ⟨i, hi, hxi⟩ := w206668 hx₁ (w960011 ▸ not_le.1 hle)
      exact .inr ⟨_, List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩, by simpa using hxi⟩

end w387988
