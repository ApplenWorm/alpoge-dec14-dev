module

public import P.M04396
public import P.M63696
public import P.M08298
public import P.M67785
public import P.M21759
public import P.M54249

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w640104

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w648824

variable {w : w883580.w178017} {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] {p : σ → ℕ → ℝ → ℝ≥0}

theorem w233287 (hT : w841544 sc) : 60 * √(sc.e * sc.T) ≤ v670591 sc 1 := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w624959 : (3600 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (3600 : ℝ) ≤ 10 ^ 4) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT.1
  have w462571 : sc.T ≤ sc.T ^ (55 / 3 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le w857782 (show (1 : ℝ) ≤ 55 / 3 by norm_num)
    simpa using this
  have he : sc.e * sc.T ≤ sc.T ^ (-19 : ℝ) := by
    have h1 : sc.T ^ (-19 : ℝ) = sc.T ^ (-20 : ℝ) * sc.T := by
      rw [← Real.rpow_add_one (ne_of_gt w404670)]; norm_num
    rw [h1]
    exact mul_le_mul_of_nonneg_right hT.2.2 (le_of_lt w404670)
  have hsplit : sc.T ^ (-(2 / 3) : ℝ) = sc.T ^ (55 / 3 : ℝ) * sc.T ^ (-19 : ℝ) := by
    rw [← Real.rpow_add w404670]; norm_num
  have hpos : 0 ≤ sc.T ^ (-19 : ℝ) := Real.rpow_nonneg (le_of_lt w404670) _
  have key : 3600 * (sc.e * sc.T) ≤ sc.T ^ (-(2 / 3) : ℝ) := by
    rw [hsplit]
    calc 3600 * (sc.e * sc.T) ≤ 3600 * sc.T ^ (-19 : ℝ) := by linarith
      _ ≤ sc.T ^ (55 / 3 : ℝ) * sc.T ^ (-19 : ℝ) :=
        mul_le_mul_of_nonneg_right (w624959.trans w462571) hpos
  have w264636 : (60 : ℝ) = √3600 := by
    rw [show (3600 : ℝ) = 60 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq : √(sc.T ^ (-(2 / 3) : ℝ)) = sc.T ^ (-(1 / 3) : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt w404670)]; norm_num
  unfold v670591
  rw [w264636, ← Real.sqrt_mul (by norm_num), show (-((1 / 3 : ℝ) ^ 1)) = -(1 / 3) by norm_num, ← hsq]
  exact Real.sqrt_le_sqrt key

theorem w586924 {a b : σ → ℕ → ℝ → ℝ≥0} {Q : σ → ℕ} [∀ α, NeZero (Q α)]
    (J : ∀ α, w.w514595 sc (Q α) (a α)) (J' : ∀ α, w.w514595 sc (Q α) (b α)) {X : w131897 → ∀ α, ZMod (Q α)}
    (hX : w369767 X) :
    |w530770 ((w889322.v361912 fun α => (J α).tow223076.tow889322).Y X) ((w889322.v361912 fun α => (J' α).tow223076.tow889322).Y X) -
             ∑ α, w081091 sc.n (a α) (b α)| ≤ 100 * sc.e * sc.T * Fintype.card σ := by
  classical
  have w327966 := (w834876 (E := fun α ω => X ω α)).1 hX
  have m1 : ∀ α, (J α).Y (fun o => X o α) ∈ w816920 w.A (fun o => X o α) :=
    fun α => ⟨(J α).fix _ (w327966.1 α), (J α).mean _ (w327966.1 α)⟩
  have w066881 : ∀ α, (J' α).Y (fun o => X o α) ∈ w816920 w.A (fun o => X o α) :=
    fun α => ⟨(J' α).fix _ (w327966.1 α), (J' α).mean _ (w327966.1 α)⟩
  have hip : w530770 ((w889322.v361912 fun α => (J α).tow223076.tow889322).Y X) ((w889322.v361912 fun α => (J' α).tow223076.tow889322).Y X) =
      ∑ α, w530770 ((J α).Y fun o => X o α) ((J' α).Y fun o => X o α) :=
    w662499.w448256 w327966.2 m1 w066881
  rw [hip, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun α _ => w178017.w514595.w366186 (w := w) (J := J α) (J' := J' α)
    (hX := w327966.1 α)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

theorem w592601 (n : ℕ) (c : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) :
    w081091 n (c • a) (c • a) = (c : ℝ) ^ 2 * w081091 n a a := by
  unfold w081091
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem w930995 (n : ℕ) (c : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) :
    w081091 n a (c • a) = (c : ℝ) * w081091 n a a := by
  unfold w081091
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem w249509 {Q : σ → ℕ} [∀ α, NeZero (Q α)] (c : ℝ≥0) (J : ∀ α, w.w514595 sc (Q α) (p α))
    (J' : ∀ α, w.w514595 sc (Q α) (c • p α)) :
    w623087 (w889322.smul c (w889322.v361912 fun α => (J α).tow223076.tow889322)) (w889322.v361912 fun α => (J' α).tow223076.tow889322)
      ((1 + c) * (10 * √(sc.e * sc.T * Fintype.card σ))) := by
  intro X hX
  have w206190 := abs_le.1 (w586924 J J hX)
  have w209487 := abs_le.1 (w586924 J' J' hX)
  have h12 := abs_le.1 (w586924 J J' hX)
  simp only [w592601, w930995, ← Finset.mul_sum] at w209487 h12
  set x := (w889322.v361912 fun α => (J α).tow223076.tow889322).Y X
  set z := (w889322.v361912 fun α => (J' α).tow223076.tow889322).Y X
  set G := ∑ α, w081091 sc.n (p α) (p α)
  set E := 100 * sc.e * sc.T * Fintype.card σ
  have hc : (0 : ℝ) ≤ c := c.2
  have hd : dist (c • x) z ^ 2 ≤ (1 + (c : ℝ)) ^ 2 * E := by
    rw [v758105, w889675, mul_pow, ← w206583, ← w206583, w126598]
    nlinarith [mul_le_mul_of_nonneg_left w206190.2 (sq_nonneg (c : ℝ)), mul_le_mul_of_nonneg_left h12.1 hc]
  have hE : √E = 10 * √(sc.e * sc.T * Fintype.card σ) := by
    rw [show E = 10 ^ 2 * (sc.e * sc.T * Fintype.card σ) by simp only [E]; ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h := Real.sqrt_le_sqrt hd
  rw [Real.sqrt_sq dist_nonneg, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), hE] at h
  exact h

theorem w455746 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∀ μ, f μ ≤ 1) (hg1 : ∀ μ, g μ ≤ 1) {L : ℝ} (hs : ∀ μ, f μ ≠ 0 → 1 < μ ∧ μ < L) :
    IntegrableOn (fun μ => (f μ : ℝ) * g μ / μ) (Set.Ioi 0) := by
  have hI : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo 1 L) :=
    (continuous_const.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  refine Integrable.mono' (g := (Set.Ioo 1 L).indicator fun _ => (1 : ℝ))
    (hI.integrable_indicator measurableSet_Ioo).integrableOn
    ((hf.coe_nnreal_real.mul hg.coe_nnreal_real).div measurable_id).aestronglyMeasurable
    (Filter.Eventually.of_forall fun μ => ?_)
  by_cases h0 : f μ = 0
  · simp only [h0, NNReal.coe_zero, zero_mul, zero_div, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) μ
  · obtain ⟨h1, h2⟩ := hs μ h0
    rw [Set.indicator_of_mem (show μ ∈ Set.Ioo 1 L from ⟨h1, h2⟩), Real.norm_eq_abs]
    have hf' : (f μ : ℝ) ≤ 1 := by exact_mod_cast hf1 μ
    have hg' : (g μ : ℝ) ≤ 1 := by exact_mod_cast hg1 μ
    have w029106 : (0 : ℝ) ≤ f μ := (f μ).2
    have hg0 : (0 : ℝ) ≤ g μ := (g μ).2
    rw [abs_of_nonneg (div_nonneg (mul_nonneg w029106 hg0) (by linarith)), div_le_one (by linarith)]
    nlinarith

theorem w785497 (n : ℕ) {a b c : ℕ → ℝ → ℝ≥0}
    (ha : ∀ m, IntegrableOn (fun μ => (a m μ : ℝ) * c m μ / μ) (Set.Ioi 0))
    (hb : ∀ m, IntegrableOn (fun μ => (b m μ : ℝ) * c m μ / μ) (Set.Ioi 0)) :
    w081091 n (a + b) c = w081091 n a c + w081091 n b c := by
  unfold w081091
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← MeasureTheory.integral_add (ha m) (hb m)]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

theorem w446164 (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : w081091 n a b = w081091 n b a := by
  unfold w081091
  refine Finset.sum_congr rfl fun m _ => ?_
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only
  ring

theorem w768600 {Q Q' : ℕ} [NeZero Q] [NeZero Q'] {a c : ℕ → ℝ → ℝ≥0}
    (J : w.w514595 sc Q a) (J' : w.w514595 sc Q' c) (m : ℕ) :
    IntegrableOn (fun μ => (a m μ : ℝ) * c m μ / μ) (Set.Ioi 0) :=
  w455746 (J.w321324.1 m) (J'.w321324.1 m) (J.le_one m) (J'.le_one m) (J.supp m)

theorem w167195 {p' : σ → ℕ → ℝ → ℝ≥0} {Q : σ → ℕ} [∀ α, NeZero (Q α)]
    (J : ∀ α, w.w514595 sc (Q α) (p α)) (J' : ∀ α, w.w514595 sc (Q α) (p' α))
    (w196975 : ∀ α, w.w514595 sc (Q α) ((p + p') α)) :
    w623087 (add (w889322.v361912 fun α => (J α).tow223076.tow889322) (w889322.v361912 fun α => (J' α).tow223076.tow889322))
      (w889322.v361912 fun α => (w196975 α).tow223076.tow889322) (30 * √(sc.e * sc.T * Fintype.card σ)) := by
  intro X hX
  have w824370 := abs_le.1 (w586924 J J hX)
  have w917417 := abs_le.1 (w586924 J' J' hX)
  have hab := abs_le.1 (w586924 J J' hX)
  have hss := abs_le.1 (w586924 w196975 w196975 hX)
  have hsa := abs_le.1 (w586924 w196975 J hX)
  have w718680 := abs_le.1 (w586924 w196975 J' hX)
  have e1 : ∑ α, w081091 sc.n ((p + p') α) ((p + p') α) =
      ∑ α, w081091 sc.n ((p + p') α) (p α) + ∑ α, w081091 sc.n ((p + p') α) (p' α) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [w446164, w446164 sc.n _ (p α), w446164 sc.n _ (p' α)]
    exact w785497 sc.n (w768600 (J α) (w196975 α)) (w768600 (J' α) (w196975 α))
  have e2 : ∑ α, w081091 sc.n ((p + p') α) (p α) =
      ∑ α, w081091 sc.n (p α) (p α) + ∑ α, w081091 sc.n (p α) (p' α) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [w446164 sc.n (p α) (p' α)]
    exact w785497 sc.n (w768600 (J α) (J α)) (w768600 (J' α) (J α))
  have w694113 : ∑ α, w081091 sc.n ((p + p') α) (p' α) =
      ∑ α, w081091 sc.n (p α) (p' α) + ∑ α, w081091 sc.n (p' α) (p' α) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    exact w785497 sc.n (w768600 (J α) (J' α)) (w768600 (J' α) (J' α))
  set x := (w889322.v361912 fun α => (J α).tow223076.tow889322).Y X
  set y := (w889322.v361912 fun α => (J' α).tow223076.tow889322).Y X
  set z := (w889322.v361912 fun α => (w196975 α).tow223076.tow889322).Y X
  set E := 100 * sc.e * sc.T * Fintype.card σ
  have w046396 := w828581 z x y
  have hd : dist (x ⊞₂ y) z ^ 2 ≤ 9 * E := by
    rw [v758105, w909958, ← w206583, ← w206583, ← w206583, w044525 (x ⊞₂ y) z]
    linarith
  have hE : √(9 * E) = 30 * √(sc.e * sc.T * Fintype.card σ) := by
    rw [show 9 * E = 30 ^ 2 * (sc.e * sc.T * Fintype.card σ) by simp only [E]; ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h := Real.sqrt_le_sqrt hd
  rw [Real.sqrt_sq dist_nonneg, hE] at h
  exact h

theorem w937819 {θ : ℝ≥0} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {E : ℝ} (hE : 0 ≤ E)
    (J : ∀ α, w.w514595 sc (Q α) (p α)) (J' : ∀ α, w.w514595 sc (Q α) (fun m μ => p α m μ - θ))
    (w469651 : ∀ α, w623087 (w145985 θ (J α).tow223076.tow889322) (J' α).tow223076.tow889322 E) :
    w623087 (w145985 θ (w889322.v361912 fun α => (J α).tow223076.tow889322)) (w889322.v361912 fun α => (J' α).tow223076.tow889322)
      (E * √(Fintype.card σ)) := by
  classical
  intro X hX
  have w327966 := (w834876 (E := fun α ω => X ω α)).1 hX
  rw [w438825 θ _ X hX]
  set u : σ → w.A.M.F := fun α => (w145985 θ (J α).tow223076.tow889322).Y fun o => X o α
  set v : σ → w.A.M.F := fun α => (J' α).Y fun o => X o α
  have mu : ∀ α, u α ∈ w816920 w.A (fun o => X o α) :=
    fun α => ⟨(w145985 θ (J α).tow223076.tow889322).fix _ (w327966.1 α), (w145985 θ (J α).tow223076.tow889322).mean _ (w327966.1 α)⟩
  have mv : ∀ α, v α ∈ w816920 w.A (fun o => X o α) :=
    fun α => ⟨(J' α).fix _ (w327966.1 α), (J' α).mean _ (w327966.1 α)⟩
  have w391890 := w662499.w448256 w327966.2 mu mu
  have w920957 := w662499.w448256 w327966.2 mv mv
  have huv := w662499.w448256 w327966.2 mu mv
  have w038678 : ∀ α, dist (u α) (v α) ≤ E := fun α => w469651 α _ (w327966.1 α)
  have hsum : dist (w381257 Finset.univ u) (w381257 Finset.univ v) ^ 2 ≤ (E * √(Fintype.card σ)) ^ 2 := by
    rw [v758105, ← w206583, ← w206583, w391890, w920957, huv, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have : ∀ α, w530770 (u α) (u α) + w530770 (v α) (v α) - 2 * w530770 (u α) (v α) ≤ E ^ 2 := fun α => by
      rw [w206583, w206583, ← v758105]
      exact pow_le_pow_left₀ dist_nonneg (w038678 α) 2
    calc ∑ α, w530770 (u α) (u α) + ∑ α, w530770 (v α) (v α) - 2 * ∑ α, w530770 (u α) (v α)
        = ∑ α, (w530770 (u α) (u α) + w530770 (v α) (v α) - 2 * w530770 (u α) (v α)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ ∑ _α : σ, E ^ 2 := Finset.sum_le_sum fun α _ => this α
      _ = E ^ 2 * Fintype.card σ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  exact (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 hsum

theorem w759801 {T lo U : ℝ} {c₀ : ℕ} (hT : (10 : ℝ) ^ 5000 ≤ T) (w971163 : 0 ≤ lo)
    (hlo : lo + (c₀ + 30) * Real.log T ≤ U) {w535769 : ℕ} (w463008 : 1 ≤ w535769) (hQa : Real.log w535769 ≤ U - 10 * Real.log T) :
    ∃ q' Q₀ : ℕ, 0 < q' ∧ q' ∣ Q₀ ∧ lo ≤ Real.log q' ∧ Real.log q' ≤ lo + 1 ∧ (q' : ℝ) * T ^ c₀ ≤ Q₀ ∧
      (w535769 : ℝ) * T ^ 4 ≤ Q₀ ∧ Real.log Q₀ ≤ U - 5 * Real.log T := by
  have w404670 : (0 : ℝ) < T := lt_of_lt_of_le (by positivity) hT
  have w798747 : (5 : ℝ) ≤ T :=
    le_trans (le_trans (by norm_num : (5 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT
  have w262360 : 0 ≤ Real.log T := Real.log_nonneg (le_trans (by norm_num) w798747)
  have w462571 : ∀ n : ℕ, T ^ n = Real.exp (n * Real.log T) := fun n => by
    rw [Real.exp_nat_mul, Real.exp_log w404670]
  have he1 : 1 ≤ Real.exp lo := Real.one_le_exp w971163
  have w094685 : Real.exp lo ≤ (⌈Real.exp lo⌉₊ : ℝ) := Nat.le_ceil _
  have w423175 : (⌈Real.exp lo⌉₊ : ℝ) < Real.exp lo + 1 := Nat.ceil_lt_add_one (by positivity)
  set q' : ℕ := ⌈Real.exp lo⌉₊ with hq'
  have w190203 : (0 : ℝ) < q' := lt_of_lt_of_le (by norm_num) (he1.trans w094685)
  have w480655 : 0 < q' := by exact_mod_cast w190203
  have w502370 : lo ≤ Real.log q' := by
    rw [← Real.log_exp lo]; exact Real.log_le_log (Real.exp_pos lo) w094685
  have hq3 : (q' : ℝ) ≤ 2 * Real.exp lo := by linarith
  have w203211 : Real.log q' ≤ lo + 1 := by
    have w032940 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have : (q' : ℝ) ≤ Real.exp (lo + 1) := by
      rw [Real.exp_add]; nlinarith [Real.exp_pos lo]
    calc Real.log q' ≤ Real.log (Real.exp (lo + 1)) := Real.log_le_log w190203 this
      _ = lo + 1 := Real.log_exp _
  set A : ℝ := (w535769 : ℝ) * T ^ 4 + q' * T ^ c₀ with hA
  have w236722 : 0 < T ^ c₀ := pow_pos w404670 _
  have w216720 : 0 ≤ (w535769 : ℝ) * T ^ 4 := by positivity
  have w671926 : 0 < A := by have := mul_pos w190203 w236722; linarith
  have w578897 : A / q' ≤ (⌈A / q'⌉₊ : ℝ) := Nat.le_ceil _
  have w053627 : (⌈A / q'⌉₊ : ℝ) < A / q' + 1 := Nat.ceil_lt_add_one (by positivity)
  set k : ℕ := ⌈A / q'⌉₊ with hk
  have w146387 : A ≤ (q' : ℝ) * k := by
    rw [div_le_iff₀ w190203] at w578897; linarith
  have w376242 : (q' : ℝ) * k ≤ A + q' := by
    have := mul_lt_mul_of_pos_left w053627 w190203
    rw [mul_add, mul_div_cancel₀ _ (ne_of_gt w190203)] at this; linarith
  refine ⟨q', q' * k, w480655, dvd_mul_right _ _, w502370, w203211, ?_, ?_, ?_⟩
  · push_cast; linarith
  · push_cast; have := mul_pos w190203 w236722; linarith
  · push_cast
    have hpos : (0 : ℝ) < q' * k := lt_of_lt_of_le w671926 w146387
    rw [Real.log_le_iff_le_exp hpos]
    have w594873 : (0 : ℝ) < w535769 := by exact_mod_cast w463008
    have w974265 : (w535769 : ℝ) ≤ Real.exp (U - 10 * Real.log T) := by
      rw [← Real.exp_log w594873]; exact Real.exp_le_exp.2 hQa
    have w747348 : (w535769 : ℝ) * T ^ 4 ≤ Real.exp (U - 6 * Real.log T) := by
      rw [w462571 4, show U - 6 * Real.log T = (U - 10 * Real.log T) + (4 : ℕ) * Real.log T by push_cast; ring,
        Real.exp_add]
      exact mul_le_mul_of_nonneg_right w974265 (Real.exp_pos _).le
    have hc0 : (0 : ℝ) ≤ c₀ * Real.log T := by positivity
    have w583709 : (q' : ℝ) * T ^ c₀ ≤ 2 * Real.exp (U - 30 * Real.log T) := by
      rw [w462571 c₀]
      calc (q' : ℝ) * Real.exp (c₀ * Real.log T) ≤ 2 * Real.exp lo * Real.exp (c₀ * Real.log T) :=
            mul_le_mul_of_nonneg_right hq3 (Real.exp_pos _).le
        _ = 2 * Real.exp (lo + c₀ * Real.log T) := by rw [Real.exp_add]; ring
        _ ≤ 2 * Real.exp (U - 30 * Real.log T) := by
            gcongr; linarith
    have w462446 : (q' : ℝ) ≤ 2 * Real.exp (U - 30 * Real.log T) := by
      refine hq3.trans ?_
      gcongr; linarith
    have w810668 : Real.exp (U - 30 * Real.log T) ≤ Real.exp (U - 6 * Real.log T) := by
      gcongr; linarith
    have w623347 : Real.exp (U - 5 * Real.log T) = T * Real.exp (U - 6 * Real.log T) := by
      rw [show U - 5 * Real.log T = Real.log T + (U - 6 * Real.log T) by ring, Real.exp_add, Real.exp_log w404670]
    rw [w623347]
    have w076856 : 0 ≤ Real.exp (U - 6 * Real.log T) := (Real.exp_pos _).le
    have h5 : (q' : ℝ) * k ≤ 5 * Real.exp (U - 6 * Real.log T) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right w798747 w076856]


theorem w074436 {x T : ℝ} (hx : 1 ≤ x) (hT : 1 ≤ T) (k : ℕ) :
    x * T ^ k ≤ (⌈x * T ^ k⌉₊ : ℝ) ∧ Real.log (⌈x * T ^ k⌉₊ : ℝ) ≤ Real.log x + k * Real.log T + 1 := by
  have hy1 : 1 ≤ x * T ^ k := one_le_mul_of_one_le_of_one_le hx (one_le_pow₀ hT)
  have hy0 : 0 < x * T ^ k := by linarith
  refine ⟨Nat.le_ceil _, ?_⟩
  have hc : (⌈x * T ^ k⌉₊ : ℝ) ≤ 2 * (x * T ^ k) := by
    have := Nat.ceil_lt_add_one (le_of_lt hy0); linarith
  have hcpos : (0 : ℝ) < ⌈x * T ^ k⌉₊ := lt_of_lt_of_le hy0 (Nat.le_ceil _)
  calc Real.log (⌈x * T ^ k⌉₊ : ℝ) ≤ Real.log (2 * (x * T ^ k)) := Real.log_le_log hcpos hc
    _ = Real.log 2 + (Real.log x + k * Real.log T) := by
        rw [Real.log_mul (by norm_num) (ne_of_gt hy0), Real.log_mul (by linarith) (by positivity), Real.log_pow]
    _ ≤ Real.log x + k * Real.log T + 1 := by
        have := Real.log_two_lt_d9; linarith

end w920300.w640104
