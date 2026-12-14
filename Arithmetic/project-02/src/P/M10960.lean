import P.M79422
namespace w439130.w618655.w364211
open w902588
set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [Algebra ℂ K] [w030724 ℂ K]

theorem w758444 (P : w877358 ℂ K) : P.w600707 0 = 0 := by
  unfold w877358.w600707
  rw [show {n : ℕ | ∃ h : (0 : K) ∈ P.R, (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ from
    Set.eq_univ_of_forall fun n => ⟨P.R.zero_mem, Submodule.zero_mem _⟩,
    csSup_of_not_bddAbove not_bddAbove_univ, csSup_empty] <;> rfl

theorem v511322 (P : w877358 ℂ K) : P.v121985 0 = 0 := by
  unfold w877358.v121985
  rw [if_pos P.R.zero_mem, w758444, Nat.cast_zero]

theorem v976526 (L : w325526) (P : w877358 ℂ K) : P.v121985 1 = 0 := by
  simpa using L.w041664 ℂ K P 1 one_ne_zero

theorem v232594 (L : w325526) (P : w877358 ℂ K) {f g : K} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.v121985 (f * g) = P.v121985 f + P.v121985 g := L.w633397 ℂ K P f g hf hg

theorem w926864 (L : w325526) (P : w877358 ℂ K) {f : K} (hf : f ≠ 0) : P.v121985 f⁻¹ = -P.v121985 f := by
  have := L.w633397 ℂ K P f f⁻¹ hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf, v976526 L] at this
  omega

theorem w620740 (L : w325526) (P : w877358 ℂ K) {f g : K} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.v121985 (f / g) = P.v121985 f - P.v121985 g := by
  rw [div_eq_mul_inv, v232594 L P hf (inv_ne_zero hg), w926864 L P hg]
  omega

theorem v182947 (L : w325526) (P : w877358 ℂ K) {f : K} (hf : f ≠ 0) (m : ℕ) :
    P.v121985 (f ^ m) = m * P.v121985 f := by
  induction m with
  | zero => simp [v976526 L]
  | succ m ih =>
    rw [pow_succ, v232594 L P (pow_ne_zero _ hf) hf, ih]
    push_cast
    ring

theorem w674486 (L : w325526) (P : w877358 ℂ K) {f : K} (hf : f ≠ 0) (m : ℤ) :
    P.v121985 (f ^ m) = m * P.v121985 f := by
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast, v182947 L P hf]
  · rw [zpow_neg, zpow_natCast, w926864 L P (pow_ne_zero _ hf), v182947 L P hf]
    ring

theorem w621130 (L : w325526) (P : w877358 ℂ K) {c : ℂ} (hc : c ≠ 0) :
    P.v121985 (algebraMap ℂ K c) = 0 := L.w041664 ℂ K P c hc

theorem v755959 (L : w325526) (P : w877358 ℂ K) {f : K} (hf : f ≠ 0) : P.v121985 (-f) = P.v121985 f := by
  have h1 : algebraMap ℂ K (-1) ≠ 0 := by simp
  have := L.w633397 ℂ K P (algebraMap ℂ K (-1)) f h1 hf
  rw [L.w041664 ℂ K P (-1) (by norm_num), zero_add] at this
  rw [← this]
  congr 1
  simp

theorem v364476 (P : w877358 ℂ K) {n : ℤ} {f : K} (hf : f ≠ 0) : P.v494659 n f ↔ n ≤ P.v121985 f := by
  simp [w877358.v494659, hf]

theorem w874764 (P : w877358 ℂ K) (n : ℤ) : P.v494659 n 0 := Or.inl rfl

theorem w621548 (L : w325526) (P : w877358 ℂ K) {n : ℤ} {f : K} (h : P.v494659 n f) : P.v494659 n (-f) := by
  by_cases hf : f = 0
  · left; simp [hf]
  · rw [v364476 P hf] at h
    rw [v364476 P (neg_ne_zero.2 hf), v755959 L P hf]
    exact h

theorem w778331 (L : w325526) (P : w877358 ℂ K) {n : ℤ} {f g : K} (hf : P.v494659 n f) (hg : P.v494659 n g) :
    P.v494659 n (f + g) := L.w252861 ℂ K P n f g hf hg

theorem w305260 (L : w325526) (P : w877358 ℂ K) {n : ℤ} {f g : K} (hf : P.v494659 n f) (hg : P.v494659 n g) :
    P.v494659 n (f - g) := by
  rw [sub_eq_add_neg]
  exact w778331 L P hf (w621548 L P hg)

theorem w826404 (P : w877358 ℂ K) {n m : ℤ} {f : K} (h : n ≤ m) (hf : P.v494659 m f) : P.v494659 n f := by
  rcases hf with hf | hf
  · exact Or.inl hf
  · exact Or.inr (h.trans hf)

theorem w784327 (L : w325526) (P : w877358 ℂ K) {c : ℂ} (hc : c ≠ 0) :
    ¬P.v494659 1 (algebraMap ℂ K c) := by
  rw [v364476 P ((map_ne_zero (algebraMap ℂ K)).2 hc), w621130 L P hc]
  omega

theorem w855743 (P : w877358 ℂ K) {t : K} (ht : P.v121985 t = 1) : t ≠ 0 := by
  rintro rfl
  rw [v511322] at ht
  omega

theorem w063401 (L : w325526) (P : w877358 ℂ K) {t : K} (ht : P.v121985 t = 1) :
    ∀ c : ℂ, t ≠ algebraMap ℂ K c := by
  intro c hc
  rw [hc] at ht
  by_cases c0 : c = 0
  · rw [c0, map_zero, v511322] at ht
    omega
  · rw [w621130 L P c0] at ht
    omega

end w439130.w618655.w364211
