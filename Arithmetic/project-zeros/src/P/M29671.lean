module
public import P.M91486
public import P.M34196
public import P.M52460

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w771498
open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

variable {w : w178017} {sc : w816080} {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {f : Λ → ℤ → ℕ}
  {θ : ℝ≥0} {Hn J w669983 w535563 lo U w948122 w534851 w835165 w089193 w227138 w943703 w682902 w396146 w797563 w418186 w552644 w947478 w662103 w681037 w517557 w256125 w293008 w575927 : ℝ}

namespace v743419

def w234500 (e : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => e
  | k + 1 => w063115 (w234500 e k) k

theorem w339611 (e : ℕ → ℕ) (k : ℕ) : w234500 e (k + 1) = w063115 (w234500 e k) k := rfl

theorem w942286 (e : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    w234500 e k j = if j = 0 then e 0 - 1 else if j = k then e k + 1 else e j := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | w532320
    · rw [w339611]
      rcases eq_or_ne j 0 with rfl | hj0
      · simp [w234500, w063115]
      · rcases eq_or_ne j 1 with rfl | hj1
        · simp [w234500, w063115]
        · simp [w234500, w063115, Function.update_apply, hj0, hj1]
    · have w037248 : k ≠ 0 := w532320.ne'
      rcases eq_or_ne j 0 with rfl | hj0
      · simp [w339611, w063115, Function.update_apply, ih w532320, w037248, w037248.symm]
      · rcases eq_or_ne j k with rfl | hjk
        · simp [w339611, w063115, Function.update_apply, ih w532320, hj0, w037248]
        · rcases eq_or_ne j (k + 1) with rfl | w640856
          · simp [w339611, w063115, Function.update_apply, ih w532320, w037248]
          · simp [w339611, w063115, Function.update_apply, ih w532320, hj0, hjk, w640856]

theorem w160133 (hη : 0 ≤ η) {a b : ℕ} (hab : a ≤ b) : w807021 η m f a ≤ w807021 η m f b := by
  unfold w807021 w189047.wt
  refine Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith)))
  simp only [w189047.w225257]
  split_ifs <;> simp <;> omega

theorem w006527 (hη : 0 ≤ η) (s : ℕ) : 0 ≤ w807021 η m f s := by
  unfold w807021 w189047.wt
  refine Finset.sum_nonneg fun ℓ _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => ?_
  exact mul_nonneg (NNReal.coe_nonneg _) (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith)))

theorem w654594 {e : ℕ → ℕ} (he0 : 1 ≤ e 0) (w080981 : ∀ α ≤ m, w669983 + 1 ≤ e α ∧ (e α : ℝ) + 2 ≤ w535563) (k : ℕ) :
    ∀ α ≤ m, w669983 ≤ w234500 e k α ∧ (w234500 e k α : ℝ) + 1 ≤ w535563 := by
  intro α hα
  obtain ⟨h1, h2⟩ := w080981 α hα
  rcases Nat.eq_zero_or_pos k with rfl | w532320
  · exact ⟨by simp only [w234500]; linarith, by simp only [w234500]; linarith⟩
  · rw [w942286 e w532320 α]
    split_ifs with ha0 hak
    · subst ha0
      rw [Nat.cast_sub he0]; push_cast
      exact ⟨by linarith, by linarith⟩
    · subst hak; push_cast
      exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩

theorem w715731 {e : ℕ → ℕ} {S k : ℕ} (w328243 : ∀ s < S, Hn * J * 2 ^ (e s + 1) ≤ (2 : ℝ) ^ e (s + 1))
    (w302204 : k < S) : Hn * J * 2 ^ w234500 e k k ≤ (2 : ℝ) ^ w234500 e k (k + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | w532320
  · have hg := w328243 0 w302204
    show Hn * J * 2 ^ e 0 ≤ (2 : ℝ) ^ e (0 + 1)
    have hp : (0 : ℝ) < 2 ^ e 0 := by positivity
    have hq : (0 : ℝ) < 2 ^ e (0 + 1) := by positivity
    rw [pow_succ] at hg
    by_cases w983587 : 0 ≤ Hn * J
    · linarith [mul_nonneg w983587 hp.le]
    · linarith [mul_neg_of_neg_of_pos (not_le.mp w983587) hp]
  · rw [w942286 e w532320 k, w942286 e w532320 (k + 1)]
    simpa [w532320.ne'] using w328243 k w302204

theorem w226739 {A : ℝ≥0} {S k : ℕ} (hA : 1 / 2 + 2 * S * (θ : ℝ) ≤ A) (hk : k ≤ S) :
    ((A - 2 * (k : ℝ≥0) * θ : ℝ≥0) : ℝ) = A - 2 * k * θ := by
  have w370123 : (k : ℝ) ≤ S := by exact_mod_cast hk
  have hle : 2 * (k : ℝ≥0) * θ ≤ A := by
    rw [← NNReal.coe_le_coe]; push_cast
    have := mul_le_mul_of_nonneg_right w370123 θ.coe_nonneg
    linarith
  rw [NNReal.coe_sub hle]; push_cast; ring

theorem v668546 (hh : 0 ≤ h) (hη : 0 ≤ η) {A : ℝ≥0} (hA1 : A ≤ 1) {S k : ℕ} (hk : k ≤ S) :
    (A : ℝ) * h * (w807021 η m f k - w807021 η m f 0) * Real.log 2 ≤ h * w807021 η m f S * Real.log 2 := by
  have w463900 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have w520027 : (A : ℝ) ≤ 1 := by exact_mod_cast hA1
  have hx : 0 ≤ w807021 η m f k - w807021 η m f 0 := sub_nonneg.2 (w160133 hη (Nat.zero_le k))
  have w302204 := w160133 (m := m) (f := f) hη hk
  have w308160 := w006527 (m := m) (f := f) hη 0
  calc (A : ℝ) * h * (w807021 η m f k - w807021 η m f 0) * Real.log 2
      = A * (h * (w807021 η m f k - w807021 η m f 0) * Real.log 2) := by ring
    _ ≤ 1 * (h * (w807021 η m f k - w807021 η m f 0) * Real.log 2) :=
        mul_le_mul_of_nonneg_right w520027 (mul_nonneg (mul_nonneg hh hx) w463900.le)
    _ ≤ h * w807021 η m f S * Real.log 2 := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hh) w463900.le

theorem w825332 (w966771 : w835935 w sc h η m f θ Hn J w669983 w535563 lo U w948122 w534851 w835165 w089193 w227138 w943703 w682902 w396146 w797563 w418186 w293008)
    (hh : 0 ≤ h) (hη : 0 ≤ η) {e : ℕ → ℕ} (he0 : 1 ≤ e 0) {S : ℕ} (w898539 : S ≤ m)
    (w328243 : ∀ s < S, Hn * J * 2 ^ (e s + 1) ≤ (2 : ℝ) ^ e (s + 1))
    (w080981 : ∀ α ≤ m, w669983 + 1 ≤ e α ∧ (e α : ℝ) + 2 ≤ w535563) {A : ℝ≥0} (hA : 1 / 2 + 2 * S * (θ : ℝ) ≤ A)
    (hA1 : A ≤ 1) {D R o ε Uc : ℝ} (hD0 : 0 ≤ D)
    (hD : D + 2 * h * w807021 η m f S * Real.log 2 + S * w227138 + w552644 ≤ w948122) (hR : R + S * w943703 + w947478 ≤ w534851)
    (w116903 : 0 ≤ o) (ho : o + S * w682902 + w662103 ≤ w835165) (hε0 : 0 ≤ ε) (hε : ε + S * w396146 ≤ w089193)
    (w138854 : 0 ≤ w682902) (w763817 : 0 ≤ w396146) (w243701 : 0 ≤ w227138) (w274860 : 0 ≤ w552644) (hKr : 0 ≤ w943703) (w130580 : 0 ≤ w947478)
    (w798630 : 0 ≤ w662103) (hUc : Uc ≤ U) (hU : w535563 * Real.log 2 + w293008 + w575927 + S * w797563 + w517557 ≤ Uc)
    (hKu : 0 ≤ w797563) (w438755 : 0 ≤ w517557) (w141186 : 0 ≤ w575927) (st : w189929 w sc h η m f e A D R o ε) (k : ℕ)
    (hk : k ≤ S) :
    ∃ st' : w189929 w sc h η m f (w234500 e k) (A - 2 * (k : ℝ≥0) * θ)
      (D + A * h * (w807021 η m f k - w807021 η m f 0) * Real.log 2 + k * w227138) (R + k * w943703) (o + k * w682902)
      (ε + k * w396146),
      ∀ δ : ℝ, w648824.w974681 sc (w858600 h η (w773381 A (w323308 m f))) st.y lo Uc δ →
        w648824.w974681 sc (w858600 h η (w773381 (A - 2 * (k : ℝ≥0) * θ) (w323308 m f))) st'.y lo (Uc - k * w797563)
          (δ + k * w418186) := by
  have w463900 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have w965683 : (0 : ℝ) ≤ θ := θ.coe_nonneg
  induction k with
  | zero =>
    have h0 : A - 2 * ((0 : ℕ) : ℝ≥0) * θ = A := by simp
    rw [h0]
    obtain ⟨s', hs'⟩ := v568754.mono
      (D' := D + A * h * (w807021 η m f 0 - w807021 η m f 0) * Real.log 2 + ((0 : ℕ) : ℝ) * w227138)
      (R' := R + ((0 : ℕ) : ℝ) * w943703) (o' := o + ((0 : ℕ) : ℝ) * w682902) (ε' := ε + ((0 : ℕ) : ℝ) * w396146)
      (by simp) (by simp) (by simp) (by simp) st
    refine ⟨s', fun δ hδ => ?_⟩
    rw [hs']
    exact w004620 (by simp) (by simp) hδ
  | succ k ih =>
    have w302204 : k < S := hk
    obtain ⟨sk, hsk⟩ := ih w302204.le
    have w626830 := w226739 (θ := θ) hA w302204.le
    have w370123 : (k : ℝ) + 1 ≤ S := by exact_mod_cast hk
    have w815056 : k < m := lt_of_lt_of_le w302204 w898539
    have h1 : 1 ≤ w234500 e k k := by
      rcases Nat.eq_zero_or_pos k with rfl | w532320
      · exact he0
      · rw [w942286 e w532320]; split_ifs <;> omega
    have w350689 : 1 / 2 + 2 * (θ : ℝ) ≤ ((A - 2 * (k : ℝ≥0) * θ : ℝ≥0) : ℝ) := by
      rw [w626830]
      have := mul_le_mul_of_nonneg_right w370123 w965683
      linarith
    have w158765 : A - 2 * (k : ℝ≥0) * θ ≤ 1 := tsub_le_self.trans hA1
    have hx : 0 ≤ w807021 η m f k - w807021 η m f 0 := sub_nonneg.2 (w160133 hη (Nat.zero_le k))
    have w762278 : 0 ≤ D + A * h * (w807021 η m f k - w807021 η m f 0) * Real.log 2 + k * w227138 := by
      have := mul_nonneg (mul_nonneg (mul_nonneg A.coe_nonneg hh) hx) w463900.le
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) w243701
      linarith
    have w074275 : D + A * h * (w807021 η m f k - w807021 η m f 0) * Real.log 2 + k * w227138
        + h * w807021 η m f (k + 1) * Real.log 2 + w227138 ≤ w948122 := by
      have e1 := v668546 (m := m) (f := f) hh hη hA1 w302204.le
      have e2 : h * w807021 η m f (k + 1) * Real.log 2 ≤ h * w807021 η m f S * Real.log 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (w160133 hη hk) hh) w463900.le
      have w694113 := mul_le_mul_of_nonneg_right w370123 w243701
      linarith
    have w937202 : R + k * w943703 + w943703 ≤ w534851 := by
      have := mul_le_mul_of_nonneg_right w370123 hKr; linarith
    have w414375 : 0 ≤ o + k * w682902 := by have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) w138854; linarith
    have w737976 : o + k * w682902 + w682902 ≤ w835165 := by
      have := mul_le_mul_of_nonneg_right w370123 w138854; linarith
    have w368922 : 0 ≤ ε + k * w396146 := by have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) w763817; linarith
    have w755408 : ε + k * w396146 ≤ w089193 := by
      have := mul_le_mul_of_nonneg_right w370123 w763817; linarith
    have w858665 : Uc - k * w797563 ≤ U := by
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hKu; linarith
    have w399732 : w535563 * Real.log 2 + w293008 ≤ Uc - k * w797563 := by
      have := mul_le_mul_of_nonneg_right w370123 hKu; linarith
    obtain ⟨s1, hs1⟩ := w966771 k (w234500 e k) (A - 2 * (k : ℝ≥0) * θ)
      (D + A * h * (w807021 η m f k - w807021 η m f 0) * Real.log 2 + k * w227138) (R + k * w943703) (o + k * w682902)
      (ε + k * w396146) (Uc - k * w797563) w815056 h1 (w715731 w328243 w302204) (w654594 he0 w080981 k) w350689 w158765 w762278 w074275 w937202 w414375 w737976 w368922 w755408
      w858665 w399732 sk
    have w190548 : A - 2 * (k : ℝ≥0) * θ - 2 * θ = A - 2 * ((k + 1 : ℕ) : ℝ≥0) * θ := by
      rw [tsub_tsub]; congr 1; push_cast; ring
    rw [← w190548, w339611]
    have hD' : D + A * h * (w807021 η m f k - w807021 η m f 0) * Real.log 2 + k * w227138 +
        ((A - 2 * (k : ℝ≥0) * θ : ℝ≥0) : ℝ) * h * (w807021 η m f (k + 1) - w807021 η m f k) * Real.log 2 + w227138 ≤
        D + A * h * (w807021 η m f (k + 1) - w807021 η m f 0) * Real.log 2 + ((k + 1 : ℕ) : ℝ) * w227138 := by
      rw [w626830]
      have hΔ : 0 ≤ h * (w807021 η m f (k + 1) - w807021 η m f k) * Real.log 2 :=
        mul_nonneg (mul_nonneg hh (sub_nonneg.2 (w160133 hη (Nat.le_succ k)))) w463900.le
      have := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) w965683) hΔ
      push_cast
      linarith
    obtain ⟨s2, w344415⟩ := v568754.mono
      (D' := D + A * h * (w807021 η m f (k + 1) - w807021 η m f 0) * Real.log 2 + ((k + 1 : ℕ) : ℝ) * w227138)
      (R' := R + ((k + 1 : ℕ) : ℝ) * w943703) (o' := o + ((k + 1 : ℕ) : ℝ) * w682902)
      (ε' := ε + ((k + 1 : ℕ) : ℝ) * w396146) hD' (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith) s1
    refine ⟨s2, fun δ hδ => ?_⟩
    rw [w344415]
    exact w004620 (by push_cast; linarith) (by push_cast; linarith) (hs1 (δ + k * w418186) (hsk δ hδ))

end v743419

open v743419 in
theorem w396594 (w966771 : w835935 w sc h η m f θ Hn J w669983 w535563 lo U w948122 w534851 w835165 w089193 w227138 w943703 w682902 w396146 w797563 w418186 w293008)
    (w053091 : w402824 w sc h η m f w669983 w535563 lo U w948122 w534851 w835165 w552644 w947478 w662103 w681037 w517557 w256125 w575927)
    (hh : 0 ≤ h) (hη : 0 ≤ η) {e : ℕ → ℕ} (he0 : 1 ≤ e 0) {S : ℕ} (hS1 : 1 ≤ S) (w898539 : S ≤ m)
    (w328243 : ∀ s < S, Hn * J * 2 ^ (e s + 1) ≤ (2 : ℝ) ^ e (s + 1))
    (w080981 : ∀ α ≤ m, w669983 + 1 ≤ e α ∧ (e α : ℝ) + 2 ≤ w535563) {A : ℝ≥0} (hA : 1 / 2 + 2 * S * (θ : ℝ) ≤ A)
    (hA1 : A ≤ 1) {D R o ε Uc : ℝ} (hD0 : 0 ≤ D)
    (hD : D + 2 * h * w807021 η m f S * Real.log 2 + S * w227138 + w552644 ≤ w948122) (hR : R + S * w943703 + w947478 ≤ w534851)
    (w116903 : 0 ≤ o) (ho : o + S * w682902 + w662103 ≤ w835165) (hε0 : 0 ≤ ε) (hε : ε + S * w396146 ≤ w089193)
    (w138854 : 0 ≤ w682902) (w763817 : 0 ≤ w396146) (w243701 : 0 ≤ w227138) (w274860 : 0 ≤ w552644) (hKr : 0 ≤ w943703) (w130580 : 0 ≤ w947478) (w798630 : 0 ≤ w662103) (hUc : Uc ≤ U) (hU : w535563 * Real.log 2 + w293008 + w575927 + S * w797563 + w517557 ≤ Uc)
    (hKu : 0 ≤ w797563) (w438755 : 0 ≤ w517557) (w675875 : 0 ≤ w293008) (w141186 : 0 ≤ w575927) (st : w189929 w sc h η m f e A D R o ε) :
    ∃ st' : w189929 w sc h η m f (v978183 e S) (A - 2 * S * θ)
        (D + A * h * w807021 η m f S * Real.log 2 + S * w227138 + w552644) (R + S * w943703 + w947478) (o + S * w682902 + w662103)
        (ε + S * w396146 + w681037),
      ∀ δ : ℝ, w648824.w974681 sc (w858600 h η (w773381 A (w323308 m f))) st.y lo Uc δ →
        w648824.w974681 sc (w858600 h η (w773381 (A - 2 * S * θ) (w323308 m f))) st'.y lo (Uc - S * w797563 - w517557)
          (δ + S * w418186 + w256125) := by
  have w463900 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have w612204 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  obtain ⟨w763186, hsS⟩ := w825332 w966771 hh hη he0 w898539 w328243 w080981 hA hA1 hD0 hD hR w116903 ho hε0 hε w138854 w763817 w243701 w274860
    hKr w130580 w798630 hUc hU hKu w438755 w141186 st S le_rfl
  have w240430 : D + A * h * (w807021 η m f S - w807021 η m f 0) * Real.log 2 + S * w227138 + w552644 ≤ w948122 := by
    have e1 := v668546 (m := m) (f := f) hh hη hA1 (le_refl S)
    have e2 : 0 ≤ h * w807021 η m f S * Real.log 2 :=
      mul_nonneg (mul_nonneg hh (w006527 hη S)) w463900.le
    linarith
  have w883109 : 0 ≤ D + A * h * (w807021 η m f S - w807021 η m f 0) * Real.log 2 + S * w227138 := by
    have := mul_nonneg (mul_nonneg (mul_nonneg A.coe_nonneg hh)
      (sub_nonneg.2 (w160133 (m := m) (f := f) hη (Nat.zero_le S)))) w463900.le
    have := mul_nonneg w612204 w243701
    linarith
  obtain ⟨w624511, w874173⟩ := w053091 (e 0) (w234500 e S) (A - 2 * (S : ℝ≥0) * θ)
    (D + A * h * (w807021 η m f S - w807021 η m f 0) * Real.log 2 + S * w227138) (R + S * w943703) (o + S * w682902)
    (ε + S * w396146) (Uc - S * w797563) (w654594 he0 w080981 S)
    ⟨by linarith [(w080981 0 (Nat.zero_le m)).1], by linarith [(w080981 0 (Nat.zero_le m)).2]⟩
    (tsub_le_self.trans hA1) w883109 w240430 hR (by have := mul_nonneg w612204 w138854; linarith) ho
    (by have := mul_nonneg w612204 hKu; linarith) (by linarith) w763186
  have w120650 : Function.update (w234500 e S) 0 (e 0) = v978183 e S := by
    funext j
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [v978183, (show S ≠ 0 by omega).symm]
    · simp [v978183, Function.update_apply, w942286 e hS1, hj0]
  rw [← w120650]
  have hfin : D + A * h * (w807021 η m f S - w807021 η m f 0) * Real.log 2 + S * w227138 + w552644 ≤
      D + A * h * w807021 η m f S * Real.log 2 + S * w227138 + w552644 := by
    have := mul_nonneg (mul_nonneg (mul_nonneg A.coe_nonneg hh) (w006527 (m := m) (f := f) hη 0)) w463900.le
    linarith
  obtain ⟨w886459, w122819⟩ := v568754.mono (D' := D + A * h * w807021 η m f S * Real.log 2 + S * w227138 + w552644)
    (R' := R + S * w943703 + w947478) (o' := o + S * w682902 + w662103) (ε' := ε + S * w396146 + w681037) hfin le_rfl le_rfl le_rfl w624511
  refine ⟨w886459, fun δ hδ => ?_⟩
  rw [w122819]
  exact w874173 _ (hsS δ hδ)

end w920300.w771498
