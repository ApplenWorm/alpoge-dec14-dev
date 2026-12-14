import P.M04482
noncomputable section
namespace w439130.w618655.w237453
open MvPolynomial w902588 IsLocalRing

variable {K : Type} [Field K] [Algebra ℂ K]

theorem w387657 (P : w877358 ℂ K) {a : K} (h : P.v494659 1 a) : P.v494659 0 a := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (by omega)

theorem w444321 (hC : w325526) [w030724 ℂ K] (P : w877358 ℂ K) (c : ℂ) :
    P.v494659 0 (algebraMap ℂ K c) := by
  by_cases hc : c = 0
  · left; rw [hc, map_zero]
  · right; rw [hC.w041664 ℂ K P c hc]

theorem w591634 (hC : w325526) [w030724 ℂ K] (P : w877358 ℂ K) {u v : K} (hu : P.v494659 1 u)
    (w573381 : P.v494659 1 v) (f : MvPolynomial (Fin 2) ℂ) :
    P.v494659 1 (aeval ![u, v] f - algebraMap ℂ K (constantCoeff f)) := by
  induction f using MvPolynomial.induction_on with
  | C a => left; simp
  | add p q hp hq =>
    have := hC.w252861 ℂ K P 1 _ _ hp hq
    convert this using 1
    simp only [map_add]; ring
  | mul_X p n hp =>
    have hw : P.v494659 1 (![u, v] n) := by fin_cases n <;> assumption
    have h0 : P.v494659 0 (aeval ![u, v] p) := by
      have := hC.w252861 ℂ K P 0 _ _ (w387657 P hp) (w444321 hC P (constantCoeff p))
      simpa using this
    simp only [map_mul, aeval_X, constantCoeff_X, mul_zero, map_zero, sub_zero]
    by_cases ha : aeval ![u, v] p = 0
    · left; rw [ha, zero_mul]
    by_cases hw0 : ![u, v] n = 0
    · left; rw [hw0, mul_zero]
    right
    rw [hC.w633397 ℂ K P _ _ ha hw0]
    rcases h0 with h0 | h0
    · exact absurd h0 ha
    rcases hw with hw | hw
    · exact absurd hw hw0
    omega

theorem w474437 (P : w877358 ℂ K) {b : K} (hb : 1 ≤ P.v121985 b) :
    ∃ h : b ∈ P.R, (⟨b, h⟩ : P.R) ∈ maximalIdeal P.R := by
  unfold w877358.v121985 at hb
  split_ifs at hb with w457901
  · refine ⟨w457901, ?_⟩
    set S := {n : ℕ | ∃ h : b ∈ P.R, (⟨b, h⟩ : P.R) ∈ (maximalIdeal P.R) ^ n}
    have hS : 1 ≤ sSup S := by exact_mod_cast hb
    have w713276 : S.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      rw [h] at hS
      simp at hS
    have w700477 : BddAbove S := by
      by_contra h
      rw [Nat.sSup_of_not_bddAbove h] at hS
      omega
    obtain ⟨h, hm⟩ := Nat.sSup_mem w713276 w700477
    exact Ideal.pow_le_self (by omega) hm
  · omega

theorem w570848 (P : w877358 ℂ K) {c : ℂ} (hc : c ≠ 0) :
    (⟨algebraMap ℂ K c, P.w329091 c⟩ : P.R) ∉ maximalIdeal P.R := by
  rw [mem_maximalIdeal, mem_nonunits_iff, not_not]
  refine IsUnit.of_mul_eq_one (⟨algebraMap ℂ K c⁻¹, P.w329091 _⟩ : P.R) (Subtype.ext ?_)
  simp only [MulMemClass.coe_mul, OneMemClass.coe_one, map_inv₀]
  exact mul_inv_cancel₀ ((map_ne_zero_iff _ (algebraMap ℂ K).injective).2 hc)

theorem w154486 (hC : w325526) [w030724 ℂ K] (P : w877358 ℂ K) {w : K}
    (hw : ∃ h : w ∈ P.R, (⟨w, h⟩ : P.R) ∈ maximalIdeal P.R) : P.v494659 1 w := by
  obtain ⟨hR, hm⟩ := hw
  have h1 := hC.w701526 ℂ K P w ((hC.w130204 ℂ K P w).1 hR)
  by_cases hc : P.val w = 0
  · rwa [hc, map_zero, sub_zero] at h1
  exfalso
  rcases h1 with h1 | h1
  · apply w570848 P hc
    convert hm using 2
    rw [sub_eq_zero] at h1; exact h1.symm
  · obtain ⟨hb, w367314⟩ := w474437 P h1
    apply w570848 P hc
    have := (maximalIdeal P.R).sub_mem hm w367314
    convert this using 1
    ext; simp

theorem w607936 (hC : w325526) [w030724 ℂ K] {u v : K} (P : w877358 ℂ K) (hu : P.v494659 1 u)
    (w573381 : P.v494659 1 v) (D : ℕ) (y : ℕ × ℕ → ℂ) (h : aeval ![u, v] (w455305 D y) = 0) : y (0, 0) = 0 := by
  have := w591634 hC P hu w573381 (w455305 D y)
  rw [h, constantCoeff_eq, w754443] at this
  simp only [Finsupp.coe_zero, Pi.zero_apply, zero_le, and_self, if_true, zero_sub] at this
  by_contra hc
  rcases this with h0 | h0
  · exact hc (by simpa using h0)
  · rw [← map_neg, hC.w041664 ℂ K P _ (neg_ne_zero.2 hc)] at h0
    omega

end w439130.w618655.w237453
