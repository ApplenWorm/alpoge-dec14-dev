import P.M14858
import P.M54676
import P.M32220

noncomputable section

namespace w439130.w902588.w526801

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

namespace w927394

variable {L K : Type} [Field L] [Field K] [Algebra L K] [w030724 L K]

theorem w512866 (D : v211053 L K) (h : ∀ Q, 0 ≤ D Q) (P : w877358 L K) : D P ≤ D.v957260 := by
  classical
  unfold v211053.v957260 Finsupp.sum
  by_cases h0 : D P = 0
  · rw [h0]; exact Finset.sum_nonneg fun Q _ => h Q
  · exact Finset.single_le_sum (f := fun Q => D Q) (fun Q _ => h Q) (Finsupp.mem_support_iff.2 h0)

theorem w961006 (σ : K ≃ₐ[L] K) (x : K) (hx : IntermediateField.adjoin L {x} = ⊤) (h : σ x = x) : σ = 1 := by
  have key : (σ : K →ₐ[L] K).comp (IntermediateField.adjoin L ({x} : Set K)).val =
      (IntermediateField.adjoin L ({x} : Set K)).val := by
    apply IntermediateField.adjoin_algHom_ext
    intro y hy
    have hy' : y = x := Set.mem_singleton_iff.1 hy
    subst hy'
    simpa using h
  ext a
  have ha : a ∈ IntermediateField.adjoin L {x} := by rw [hx]; trivial
  have := DFunLike.congr_fun key ⟨a, ha⟩
  rw [AlgEquiv.one_apply]
  simpa using this

theorem inj (φ : K ≃ₐ[L] K) (f : K) (hf : f ≠ 0) : φ f ≠ 0 :=
  fun h => hf (φ.injective (h.trans (map_zero φ).symm))

theorem w881154 (hC : w325526) (w301784 : w696799) (X : Frame L K) (P Q : w877358 L K) (x : K)
    (hxP : P.v121985 x = 1) (hxQ : Q.v121985 x = -1) (hxR : ∀ R : w877358 L K, R ≠ P → R ≠ Q → R.v121985 x = 0)
    (hgen : IntermediateField.adjoin L {x} = ⊤) (φ : K ≃ₐ[L] K) :
    (v089970 φ P = P → v089970 φ Q = Q → w645499 φ P * w645499 φ Q = 1) ∧ (v089970 φ P = Q → v089970 φ Q = P → φ ^ 2 = 1) := by
  obtain ⟨-, -, hA⟩ := w301784 L K X
  have hbij := (hA φ φ).2.2.2.1
  have w592256 := (hA φ φ).2.2.2.2.1
  have hM := hC.w633397
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, P.v511322] at hxP
    exact absurd hxP (by norm_num)
  have w819743 : φ x ≠ 0 := inj φ x hx0
  constructor
  · intro hP hQ
    have w472461 : ∀ R : w877358 L K, R.v121985 (φ x / x) = 0 := by
      intro R
      obtain ⟨R', rfl⟩ := hbij.2 R
      rw [(v089970 φ R').w620740 hM w819743 hx0, (w592256 R' x).1]
      by_cases h1 : R' = P
      · rw [h1, hP, sub_self]
      by_cases h2 : R' = Q
      · rw [h2, hQ, sub_self]
      have hne1 : v089970 φ R' ≠ P := fun h => h1 (hbij.1 (h.trans hP.symm))
      have hne2 : v089970 φ R' ≠ Q := fun h => h2 (hbij.1 (h.trans hQ.symm))
      rw [hxR R' h1 h2, hxR _ hne1 hne2, sub_self]
    obtain ⟨c, hc⟩ := hC.w596665 L K _ (fun R => Or.inr (w472461 R).ge)
    have hc0 : c ≠ 0 := by
      intro h
      rw [h, map_zero] at hc
      exact div_ne_zero w819743 hx0 hc
    have w940719 := (((hA φ φ).2.2.2.2.2.2 P hP).1 x hx0).2
    have w734758 := (((hA φ φ).2.2.2.2.2.2 Q hQ).1 x hx0).2
    rw [hc, P.w154774 hM hC.w252861 hC.w041664 hC.w701526, hxP, zpow_one] at w940719
    rw [hc, Q.w154774 hM hC.w252861 hC.w041664 hC.w701526, hxQ, zpow_neg_one] at w734758
    have w655215 : w645499 φ Q ≠ 0 := by
      intro h
      rw [h, inv_zero] at w734758
      exact hc0 w734758
    rw [← w940719, w734758, inv_mul_cancel₀ w655215]
  · intro hP hQ
    have w472461 : ∀ R : w877358 L K, R.v121985 (φ x * x) = 0 := by
      intro R
      obtain ⟨R', rfl⟩ := hbij.2 R
      rw [hM L K _ _ _ w819743 hx0, (w592256 R' x).1]
      by_cases h1 : R' = P
      · rw [h1, hP, hxP, hxQ]; norm_num
      by_cases h2 : R' = Q
      · rw [h2, hQ, hxP, hxQ]; norm_num
      have hne1 : v089970 φ R' ≠ P := fun h => h2 (hbij.1 (h.trans hQ.symm))
      have hne2 : v089970 φ R' ≠ Q := fun h => h1 (hbij.1 (h.trans hP.symm))
      rw [hxR R' h1 h2, hxR _ hne1 hne2]
      norm_num
    obtain ⟨c, hc⟩ := hC.w596665 L K _ (fun R => Or.inr (w472461 R).ge)
    have hc0 : algebraMap L K c ≠ 0 := by rw [← hc]; exact mul_ne_zero w819743 hx0
    have hφ : φ x = algebraMap L K c / x := eq_div_of_mul_eq hx0 hc
    have h2 : (φ ^ 2) x = x := by
      rw [pow_two, AlgEquiv.mul_apply, hφ, map_div₀, AlgEquiv.commutes, hφ]
      field_simp
    exact w961006 (φ ^ 2) x hgen h2

theorem v901826 (hC : w325526) (X : Frame L K) (P Q : w877358 L K) (x : K)
    (hxP : P.v121985 x = 1) (hxQ : Q.v121985 x = -1) (hxR : ∀ R : w877358 L K, R ≠ P → R ≠ Q → R.v121985 x = 0)
    (R : w877358 L K) (w584706 : R ≠ P) (w582426 : R ≠ Q) : X.K R = -R.v121985 (X.D x) := by
  have hM := hC.w633397
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, P.v511322] at hxP
    exact absurd hxP (by norm_num)
  have w622675 : ∀ R' : w877358 L K, R' ≠ Q → R'.v494659 0 x := by
    intro R' hR'
    right
    by_cases h : R' = P
    · rw [h, hxP]; norm_num
    · rw [hxR R' h hR']
  obtain ⟨t, ht⟩ : ∃ t, t = x - algebraMap L K (R.val x) := ⟨_, rfl⟩
  have w038255 : R.v494659 1 t := by rw [ht]; exact R.w086193 hC.w701526 (w622675 R w582426)
  have w846707 : t ≠ 0 := by
    intro h
    rw [ht, sub_eq_zero] at h
    by_cases hc : R.val x = 0
    · rw [hc, map_zero] at h; exact hx0 h
    · rw [h, hC.w041664 L K P _ hc] at hxP; exact absurd hxP (by norm_num)
  have w256607 : ∀ R' : w877358 L K, R' ≠ Q → R'.v494659 0 t := fun R' h => by
    rw [ht]; exact R'.w305260 hM hC.w252861 (w622675 R' h) (R'.w133803 hC.w041664 _)
  have w351318 : Q.v494659 (-1) t := by
    rw [ht]
    exact Q.w305260 hM hC.w252861 (Or.inr (le_of_eq hxQ.symm)) (Q.w826404 (by norm_num) (Q.w133803 hC.w041664 _))
  have hD0 : ∀ R', 0 ≤ (v964276 L t + Finsupp.single Q 1 : v211053 L K) R' := by
    intro R'
    rw [Finsupp.add_apply, v432712 hC.w907986 w846707, Finsupp.single_apply]
    by_cases h : R' = Q
    · rw [if_pos h.symm, h]
      have := (Q.w428718 w846707).1 w351318
      omega
    · rw [if_neg (Ne.symm h)]
      have := (R'.w428718 w846707).1 (w256607 R' h)
      omega
  have hs1 : v211053.v957260 (Finsupp.single Q (1 : ℤ) : v211053 L K) = 1 := by simp [v211053.v957260]
  have hle := w512866 _ hD0 R
  rw [v211053.w763942, hC.w962636 L K t w846707, zero_add, hs1, Finsupp.add_apply, v432712 hC.w907986 w846707,
    Finsupp.single_apply, if_neg (Ne.symm w582426)] at hle
  have hto : R.v121985 t = 1 := by
    have := (R.w428718 w846707).1 w038255
    omega
  have w378312 : X.D t = X.D x := by rw [ht, map_sub, X.D.map_algebraMap, sub_zero]
  rw [hC.w381394 L K X R t hto, w378312]

theorem w251543 (hC : w325526) (X : Frame L K) (P Q : w877358 L K) (hg : w236986 L K = 0) (hPQ : P ≠ Q) (x : K)
    (hxP : P.v121985 x = 1) (hxQ : Q.v121985 x = -1) (hxR : ∀ R : w877358 L K, R ≠ P → R ≠ Q → R.v121985 x = 0) :
    ∃ y : K, X.R 2 (.single P 2 + .single Q 2) = L ∙ y ∧ P.val (y * (P.v901826 / X.D P.v901826) ^ 2) = 1 ∧
      Q.val (y * (Q.v901826 / X.D Q.v901826) ^ 2) = 1 := by
  have hM := hC.w633397
  have hI := hC.w335429
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, P.v511322] at hxP
    exact absurd hxP (by norm_num)
  obtain ⟨w252782, hKP⟩ := X.w992032 hC.w041664 hC.w348956 hC.w302471 hC.w381394 P hxP
  have hxi : Q.v121985 x⁻¹ = 1 := by rw [Q.w926864 hM hx0, hxQ]; norm_num
  obtain ⟨w033908, w158170⟩ := X.w992032 hC.w041664 hC.w348956 hC.w302471 hC.w381394 Q hxi
  have hlb : X.D x⁻¹ * x = -(x⁻¹ * X.D x) := by
    have h := X.D.leibniz x x⁻¹
    rw [mul_inv_cancel₀ hx0, X.D.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
    linear_combination h.symm
  have w552198 : X.K Q = -(Q.v121985 (X.D x)) - 2 := by
    have := congrArg Q.v121985 hlb
    rw [hM L K Q _ _ w033908 hx0, Q.v755959 hM, hM L K Q _ _ (inv_ne_zero hx0) w252782, Q.w926864 hM hx0, hxQ] at this
    rw [w158170]
    linarith
  have hy0 : (X.D x / x) ^ 2 ≠ 0 := pow_ne_zero _ (div_ne_zero w252782 hx0)
  have hyo : ∀ R : w877358 L K, R.v121985 ((X.D x / x) ^ 2) = 2 * (R.v121985 (X.D x) - R.v121985 x) := by
    intro R
    rw [R.v182947 hM (div_ne_zero w252782 hx0), R.w620740 hM w252782 hx0]
    push_cast
    ring
  have w441031 : (X.D x / x) ^ 2 ∈ X.R 2 (.single P 2 + .single Q 2) := by
    show _ ∈ w169090 L _
    rw [hI]
    intro R
    rw [R.w428718 hy0, hyo]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
    by_cases h1 : R = P
    · rw [h1, if_pos rfl, if_neg (Ne.symm hPQ), hxP, hKP]
      omega
    by_cases h2 : R = Q
    · rw [h2, if_pos rfl, if_neg hPQ, hxQ, w552198]
      omega
    rw [if_neg (Ne.symm h1), if_neg (Ne.symm h2), hxR R h1 h2, v901826 hC X P Q x hxP hxQ hxR R h1 h2]
    omega
  have hs : ∀ R : w877358 L K, v211053.v957260 (Finsupp.single R (2 : ℤ) : v211053 L K) = 2 :=
    fun R => by simp [v211053.v957260]
  have w795580 : ((2 : ℤ) • X.K + (Finsupp.single P 2 + Finsupp.single Q 2)).v957260 = 0 := by
    rw [v211053.w763942, v211053.w763942, v211053.w276862, hC.w350606 L K X, hs, hs, hg]
    norm_num
  have hdim := hC.w470990 L K _ (le_of_eq w795580.symm)
  rw [w795580] at hdim
  have w005108 : (finrank L ↥(X.R 2 (.single P 2 + .single Q 2)) : ℤ) ≤ 0 + 1 := hdim
  have hfin : FiniteDimensional L (X.R 2 (.single P 2 + .single Q 2)) := hC.w581873 L K _
  have heq : L ∙ (X.D x / x) ^ 2 = X.R 2 (.single P 2 + .single Q 2) := by
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).2 w441031)
    rw [finrank_span_singleton hy0]
    omega
  refine ⟨_, heq.symm, ?_, ?_⟩
  · have hz := P.w768506 hC.w477299
    have w333658 := P.w211839 hC.w477299
    obtain ⟨hDz, w845572⟩ := X.w992032 hC.w041664 hC.w348956 hC.w302471 hC.w381394 P hz
    have w855972 := hC.w353015 L K X P x hx0
    rw [hxP, Int.cast_one] at w855972
    have w112245 : P.v494659 (-(X.K P) - 1) (X.D x / x) := by
      rw [P.w428718 (div_ne_zero w252782 hx0), P.w620740 hM w252782 hx0, hxP, hKP]
      omega
    have w460915 := hC.w359461 L K X P P.v901826 _ hz w112245
    obtain ⟨s, hs⟩ : ∃ s, s = X.D x / x * P.v901826 / X.D P.v901826 := ⟨_, rfl⟩
    have hvs : P.val s = 1 := by rw [hs, ← w460915, w855972]
    have w936555 : P.v121985 s = 0 := by
      rw [hs, P.w620740 hM (mul_ne_zero (div_ne_zero w252782 hx0) w333658) hDz,
        hM L K P _ _ (div_ne_zero w252782 hx0) w333658, P.w620740 hM w252782 hx0, hxP, hz]
      linarith [hKP, w845572]
    have w759487 : (X.D x / x) ^ 2 * (P.v901826 / X.D P.v901826) ^ 2 = s ^ 2 := by rw [hs]; ring
    rw [w759487, P.v855644 hC (Or.inr w936555.ge), hvs, one_pow]
  · have hz := Q.w768506 hC.w477299
    have w333658 := Q.w211839 hC.w477299
    obtain ⟨hDz, w845572⟩ := X.w992032 hC.w041664 hC.w348956 hC.w302471 hC.w381394 Q hz
    have w855972 := hC.w353015 L K X Q x hx0
    rw [hxQ] at w855972
    have w112245 : Q.v494659 (-(X.K Q) - 1) (X.D x / x) := by
      rw [Q.w428718 (div_ne_zero w252782 hx0), Q.w620740 hM w252782 hx0, hxQ, w552198]
      omega
    have w460915 := hC.w359461 L K X Q Q.v901826 _ hz w112245
    obtain ⟨s, hs⟩ : ∃ s, s = X.D x / x * Q.v901826 / X.D Q.v901826 := ⟨_, rfl⟩
    have hvs : Q.val s = -1 := by
      rw [hs, ← w460915, w855972]
      push_cast
      ring
    have w936555 : Q.v121985 s = 0 := by
      rw [hs, Q.w620740 hM (mul_ne_zero (div_ne_zero w252782 hx0) w333658) hDz,
        hM L K Q _ _ (div_ne_zero w252782 hx0) w333658, Q.w620740 hM w252782 hx0, hxQ, hz]
      linarith [w552198, w845572]
    have w759487 : (X.D x / x) ^ 2 * (Q.v901826 / X.D Q.v901826) ^ 2 = s ^ 2 := by rw [hs]; ring
    rw [w759487, Q.v855644 hC (Or.inr w936555.ge), hvs]
    norm_num

end w927394

theorem w202308 : w646899 := by
  intro hC w301784 L K _ _ _ _ X P Q hg hPQ
  obtain ⟨x, hxP, hxQ, hxR, hgen⟩ := hC.w638338 L K P Q hg hPQ
  exact ⟨fun φ => w927394.w881154 hC w301784 X P Q x hxP hxQ hxR hgen φ,
    w927394.w251543 hC X P Q hg hPQ x hxP hxQ hxR⟩

end w439130.w902588.w526801
