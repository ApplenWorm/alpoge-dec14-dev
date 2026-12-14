module

public import P.M70840
public import P.M36691
public import P.M00188
public import P.M80717
public import P.M82397

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
namespace w925553
open w903466 w560912
variable {L : Type*} [w694147 L] {P : Sublattice L} {d : L → ℝ}

private theorem w425643 {s : ℝ → L} (h : Antitone s) : Antitone fun t => val (s t) :=
  fun _ _ e => w919496.w543731 (h e)

theorem w501225 {V r : ℝ → ℝ} (anti : Antitone r) {a c : ℝ} (hac : a ≤ c)
    (h : ∀ x y, x ≤ y → V y - V x ≤ (y - x) * r x) : V c - V a ≤ ∫ b in a..c, r b := by
  have key : ∀ (n : ℕ) {t : ℝ}, 0 ≤ t →
      V (a + n * t) - V a ≤ (∫ b in a..(a + n * t), r b) + t * (r a - r (a + n * t)) := by
    intro n t ht
    induction n with
    | zero => simp
    | succ n ih =>
      have e : a + ((n + 1 : ℕ) : ℝ) * t = a + n * t + t := by push_cast; ring
      rw [e, ← intervalIntegral.integral_add_adjacent_intervals anti.intervalIntegrable
        anti.intervalIntegrable]
      have h1 := h (a + n * t) (a + n * t + t) (by linarith)
      have h2 := (w690284 anti (show a + n * t ≤ a + n * t + t by linarith)).1
      rw [add_sub_cancel_left] at h1 h2
      linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt ((c - a) * (r a - r c) / ε)
  have w252948 : (0 : ℝ) < n + 1 := by positivity
  have k := key (n + 1) (div_nonneg (sub_nonneg.2 hac) w252948.le)
  rw [Nat.cast_succ, mul_div_cancel₀ _ w252948.ne', add_sub_cancel] at k
  rw [div_lt_iff₀ hε] at hn
  have small : (c - a) / (n + 1) * (r a - r c) ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ w252948]
    nlinarith
  linarith

theorem w080978 {s : ℝ → L} (anti : Antitone s) (max : ∀ a, w426577 P d a (s a)) {a c : ℝ}
    (h : a ≤ c) :
    d (s a) - a * val (s a) - (d (s c) - c * val (s c)) = ∫ b in a..c, val (s b) := by
  have k := w658641 (V := fun b => -(d (s b) - b * val (s b)))
    (w425643 anti) h
    (fun x y _ hxy => by
      have m1 := (max x).2 (s y) (max y).1
      have w066881 := (max y).2 (s x) (max x).1
      constructor <;> linarith)
  linarith

theorem w277100 (x : w560912 L) (a : ℝ) : w426577 ⊤ (fun S => w530770 (v777704 S) x) a (x.step a) :=
  ⟨by simp, fun T _ => (w383440 x a T).1⟩

theorem w510089 (x : w560912 L) : w530770 (v777704 ⊥) x = 0 := by
  rw [w390320, w468558]

private theorem w932654 (S : L) : w225675 (v777704 S) = √(val S) := by
  rw [← w626534 S, Real.sqrt_sq (w603083 _)]

private theorem w675262 {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t, a < t → t ≤ b → f t = g t) : ∫ t in a..b, f t = ∫ t in a..b, g t :=
  intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => by
    rw [uIoc_of_le hab] at ht; exact h t ht.1 ht.2)

private theorem w294954 (x : w560912 L) (S : L) : Antitone fun t => val (S ⊓ x.step t) :=
  w425643 fun _ _ h => inf_le_inf_left _ (x.anti h)

private theorem w037017 {v : ℝ} (w573381 : 0 ≤ v) : Antitone fun t : ℝ => if t ≤ 0 then v else 0 := by
  intro a b hab
  dsimp only
  split_ifs <;> linarith

private theorem w607136 {v : ℝ} (w573381 : 0 ≤ v) {n : ℝ} (hn : 0 ≤ n) :
    ∫ t in (-n)..n, (if t ≤ 0 then v else 0) = n * v := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (w037017 w573381).intervalIntegrable (w037017 w573381).intervalIntegrable,
    w675262 (g := fun _ => v) (by linarith) fun t _ h => by simp [h],
    w675262 (g := fun _ => 0) hn fun t h _ => by simp [h]]
  simp

theorem w466033 (S : L) (x : w560912 L) : w530770 (v777704 S) x ≤ w225675 x * √(val S) :=
  (le_abs_self _).trans ((w248048 _ _).trans (by rw [w932654, mul_comm]))

theorem w007730 {s : ℝ → L} (anti : Antitone s) (left : ∀ a, s a = ⨅ b ∈ Iio a, s b) {R : ℝ}
    (hR : 0 ≤ R) :
    w023178 fun a => if a ≤ -R then ⊤ else if a ≤ R then s a else ⊥ := by
  have lo : ∀ a ≤ -R, (if a ≤ -R then ⊤ else if a ≤ R then s a else ⊥) = (⊤ : L) :=
    fun a ha => ite_eq_left ha
  have hi : ∀ a > R, (if a ≤ -R then ⊤ else if a ≤ R then s a else ⊥) = (⊥ : L) := fun a ha =>
    (ite_eq_right (by linarith)).trans (ite_eq_right (by linarith))
  have mid : ∀ a, -R < a → a ≤ R → (if a ≤ -R then ⊤ else if a ≤ R then s a else ⊥) = s a :=
    fun a h1 h2 => (ite_eq_right (by linarith)).trans (ite_eq_left h2)
  have w464246 : Antitone fun a => if a ≤ -R then ⊤ else if a ≤ R then s a else (⊥ : L) := by
    intro a b hab
    dsimp only
    split_ifs <;> first | exact le_top | exact bot_le | exact anti hab | (exfalso; linarith)
  refine ⟨w464246, fun a => ?_, ?_, ?_, (w011977 w464246 lo hi).1,
    (w011977 w464246 lo hi).2⟩
  · refine le_antisymm (le_iInf₂ fun b hb => w464246 (le_of_lt hb)) ?_
    rcases le_or_gt a (-R) with ha | ha
    · rw [lo a ha]; exact le_top
    rcases le_or_gt a R with ha' | ha'
    · rw [mid a ha ha', left a]
      refine le_iInf₂ fun b hb => ?_
      have hc : b ⊔ (a - R) / 2 < a := sup_lt_iff.2 ⟨hb, by linarith⟩
      refine iInf₂_le_of_le _ hc ?_
      rw [mid _ (lt_of_lt_of_le (by linarith) le_sup_right) (by linarith)]
      exact anti le_sup_left
    · exact iInf₂_le_of_le ((R + a) / 2) (by simp only [mem_Iio]; linarith)
        (by rw [hi _ (by linarith), hi a ha'])
  · exact eq_top_iff.2 (le_iSup_of_le (-R) (by rw [lo _ le_rfl]))
  · exact eq_bot_iff.2 (iInf_le_of_le (R + 1) (by rw [hi _ (by linarith)]))

section Cut
variable {s : ℝ → L} (hd : w726447 P d) (anti : Antitone s) (max : ∀ a, w426577 P d a (s a)) {R : ℝ}
  {x : w560912 L} (hx : v804745 x R) (mid : ∀ a, -R < a → a ≤ R → x.step a = s a)
include hd anti max hx mid

theorem w040626 {a : ℝ} (h₁ : -R < a) (h₂ : a ≤ R) :
    w530770 (v777704 (s a)) x ≤ d (s a) ∧ w530770 (v777704 (s a)) x - w530770 (v777704 ⊤) x ≤ d (s a) - d ⊤ := by
  have hR : 0 ≤ R := by linarith
  have F : ∀ S, w530770 (v777704 S) x = -R * val S + ∫ b in (-R)..R, val (x.step b ⊓ S) := fun S => by
    rw [w044525, w727992 hR (hx.low _ le_rfl) hx.high, w489059]
    simp only [w229852]
  have ii : ∀ (S : L) (u v : ℝ), IntervalIntegrable (fun b => val (x.step b ⊓ S)) volume u v :=
    fun S u v => (w425643 fun b c hbc => inf_le_inf_right _ (x.anti hbc)).intervalIntegrable
  have S1 := w080978 anti max h₂
  have w649985 := w080978 anti max (show -R ≤ R by linarith)
  have w450000 := (max R).2 ⊥ hd.bot_mem
  rw [hd.bot, w694147.val_bot] at w450000
  have w456038 := (max (-R)).2 ⊤ hd.top_mem
  have w417289 := F (s a)
  have w863139 := F ⊤
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii _ _ a) (ii _ a _),
    w675262 h₁.le (g := fun _ => val (s a)) fun b h1 h2 => by
      rw [mid b h1 (h2.trans h₂), inf_eq_right.2 (anti h2)],
    w675262 h₂ (g := fun b => val (s b)) fun b h1 h2 => by
      rw [mid b (h₁.trans h1) h2, inf_eq_left.2 (anti h1.le)],
    intervalIntegral.integral_const, smul_eq_mul] at w417289
  rw [w675262 (by linarith) (g := fun b => val (s b)) fun b h1 h2 => by
    rw [inf_top_eq, mid b h1 h2]] at w863139
  constructor <;> linarith

theorem w784068 (hR : 0 < R) {B : ℝ}
    (hB : ∀ y : w560912 L, (range y.step).Finite → (∀ a, y.step a ∈ P) → w615686 d y ≤ B * w225675 y) :
    w225675 x ≤ |B| := by
  have w888214 : ∀ c, x.step c ∈ P := fun c => by
    rcases le_or_gt c (-R) with h1 | h1
    · rw [hx.low c h1]; exact hd.top_mem
    rcases le_or_gt c R with h2 | h2
    · rw [mid c h1 h2]; exact (max c).1
    · rw [hx.high c h2]; exact hd.bot_mem
  have w047994 : ∀ c, -R < c → w530770 (v777704 (x.step c)) x ≤ d (x.step c) := fun c hc => by
    rcases le_or_gt c R with h2 | h2
    · rw [mid c hc h2]; exact (w040626 hd anti max hx mid hc h2).1
    · rw [hx.high c h2, w510089, hd.bot]
  have w260135 : ∀ c ≤ R, w530770 (v777704 (x.step c)) x - w530770 (v777704 ⊤) x ≤ d (x.step c) - d ⊤ := fun c hc => by
    rcases le_or_gt c (-R) with h1 | h1
    · rw [hx.low c h1]; simp
    · rw [mid c h1 hc]; exact (w040626 hd anti max hx mid h1 hc).2
  have bound : ∀ δ : ℝ, 0 < δ → δ ≤ R →
      w225675 x ^ 2 ≤ |B| * w225675 x + (|B| + w225675 x) * √(2 * (R + δ) * (δ * v296260 L)) := by
    intro δ hδ w899938
    have fin := hx.w375817 hδ
    have w866955 : ∀ a, (x.v189190 δ 0 hδ).step a = x.step (δ * ⌈a / δ⌉) := fun a => by simp
    have w766213 : ∀ a, a ≤ δ * ⌈a / δ⌉ := fun a => (div_le_iff₀' hδ).1 (Int.le_ceil _)
    have w144023 : ∀ a, δ * ⌈a / δ⌉ < a + δ := fun a => by
      nlinarith [Int.ceil_lt_add_one (a / δ), mul_div_cancel₀ a hδ.ne']
    have w593734 : w530770 x (x.v189190 δ 0 hδ) ≤ B * w225675 (x.v189190 δ 0 hδ) := by
      rw [w044525, w911232]
      refine (w416546 (w510089 x) hd.bot fin (fun a ha => ?_) (fun a ha => ?_)).trans
        (hB _ fin fun a => by rw [w866955]; exact w888214 _)
      · simp only [w866955]; exact w047994 _ (by linarith [w766213 a])
      · simp only [w866955]; exact w260135 _ (by linarith [w144023 a])
    have w800729 : ∀ a, (x.v933416 (-δ)).step a ≤ (x.v189190 δ 0 hδ).step a := fun a => by
      rw [w328518, w866955]; exact x.anti (by linarith [w144023 a])
    have w634477 : x.v463997 - (x.v189190 δ 0 hδ).v463997 ≤ δ * v296260 L := by
      have k := w661957 w800729
      rw [w669734] at k
      linarith
    have w379308 : ∫ p, |p.1 - p.2| ∂w663959 (x.v189190 δ 0 hδ) x = x.v463997 - (x.v189190 δ 0 hδ).v463997 := by
      rw [w734201 (x.v189190 δ 0 hδ) x, w858248 (x.v189190 δ 0 hδ) x,
        ← integral_sub (w495244 _ _) (w811940 _ _)]
      exact integral_congr_ae ((w307289 (w299680 x hδ)).mono fun p hp =>
        (abs_of_nonpos (sub_nonpos.2 hp)).trans (neg_sub _ _))
    have w521941 : dist (x.v189190 δ 0 hδ) x ^ 2 ≤ 2 * (R + δ) * (δ * v296260 L) := by
      have k := (w542077 (hx.v189190 hδ) (hx.mono (by linarith : R ≤ R + δ))).1
      rw [w379308] at k
      exact k.trans (mul_le_mul_of_nonneg_left w634477 (by linarith))
    have w466488 : dist x (x.v189190 δ 0 hδ) ≤ √(2 * (R + δ) * (δ * v296260 L)) := by
      rw [dist_comm]; exact (le_abs_self _).trans (Real.abs_le_sqrt w521941)
    have w674330 := w000746 x x (x.v189190 δ 0 hδ)
    rw [w206583] at w674330
    have ny : w225675 (x.v189190 δ 0 hδ) ≤ w225675 x + dist x (x.v189190 δ 0 hδ) :=
      (dist_triangle_left _ 0 x).trans_eq (add_comm _ _)
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self B) (w603083 (x.v189190 δ 0 hδ)),
      mul_le_mul_of_nonneg_left ny (abs_nonneg B), mul_le_mul_of_nonneg_left w466488 (w603083 x),
      mul_le_mul_of_nonneg_left w466488 (abs_nonneg B)]
  have main : w225675 x ^ 2 ≤ |B| * w225675 x := by
    have cont : Continuous fun δ : ℝ =>
        |B| * w225675 x + (|B| + w225675 x) * √(2 * (R + δ) * (δ * v296260 L)) := by fun_prop
    have T := (cont.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat R)
    simp only [add_zero, zero_mul, mul_zero, Real.sqrt_zero] at T
    refine ge_of_tendsto T (eventually_atTop.2 ⟨1, fun k hk => bound _ ?_ ?_⟩)
    · exact div_pos hR (by exact_mod_cast hk)
    · exact div_le_self hR.le (by exact_mod_cast hk)
  nlinarith [w603083 x, abs_nonneg B]
end Cut

private theorem w352156 {C : ℝ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} (mF : ∀ n, Measurable (F n))
    (mG : Measurable G) (w400965 : ∀ t > 0, 0 ≤ G t) (ev : ∀ t, ∀ᶠ n in atTop, F n t = G t)
    (hF : ∀ n, ∫⁻ t in Ioi 0, ENNReal.ofReal (F n t) ≤ ENNReal.ofReal C) :
    IntegrableOn G (Ioi 0) := by
  refine And.intro mG.aestronglyMeasurable ((hasFiniteIntegral_iff_ofReal
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ w400965))).2 (lt_of_le_of_lt ?_
    (ENNReal.ofReal_lt_top (r := C))))
  calc ∫⁻ t in Ioi 0, ENNReal.ofReal (G t)
      = ∫⁻ t in Ioi 0, liminf (fun n => ENNReal.ofReal (F n t)) atTop := lintegral_congr fun t => by
        rw [liminf_congr ((ev t).mono fun n h => congrArg ENNReal.ofReal h), liminf_const]
    _ ≤ _ := lintegral_liminf_le fun n => (mF n).ennreal_ofReal
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall hF)

theorem w447641 {s : ℝ → L} (anti : Antitone s) {C : ℝ} {x : ℕ → w560912 L}
    (hx : ∀ n, w225675 (x n) ≤ C)
    (mid : ∀ (n : ℕ) a, -(n + 1 : ℝ) < a → a ≤ n + 1 → (x n).step a = s a) :
    IntegrableOn (fun a => a * val (s a)) (Ioi 0) ∧
      IntegrableOn (fun a => a * (v296260 L - val (s a))) (Iio 0) := by
  have ev : ∀ t, ∀ᶠ n : ℕ in atTop, (x n).step t = s t := fun t =>
    (eventually_ge_atTop ⌈|t|⌉₊).mono fun n hn => by
      have := (Nat.le_ceil |t|).trans (Nat.cast_le.2 hn)
      exact mid n t (by linarith [neg_abs_le t]) (by linarith [le_abs_self t])
  have sq : ∀ n, ENNReal.ofReal (w225675 (x n) ^ 2) ≤ ENNReal.ofReal (C ^ 2) := fun n =>
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (w603083 _) (hx n) 2)
  have w573381 := w425643 anti
  refine ⟨w352156 (fun n => measurable_id.mul (w425643 (x n).anti).measurable)
    (measurable_id.mul w573381.measurable)
    (fun t ht => mul_nonneg ht.le (w919790 _)) (fun t => (ev t).mono fun n h => by simp [h])
    fun n => (w204363 _).trans (sq n), ?_⟩
  have hn := w352156 (G := fun t => t * (v296260 L - val (s (-t)))) (fun n => measurable_id.mul
    (measurable_const.sub ((w425643 (x n).anti).measurable.comp measurable_neg)))
    (measurable_id.mul (measurable_const.sub (w573381.measurable.comp measurable_neg)))
    (fun t ht => mul_nonneg ht.le (sub_nonneg.2 (w919496.w543731 le_top)))
    (fun t => (ev (-t)).mono fun n h => by simp [h]) fun n => (w836956 _).trans (sq n)
  rw [← integrable_indicator_iff measurableSet_Iio]
  convert ((integrable_indicator_iff measurableSet_Ioi).2 hn).comp_neg.neg using 1
  ext a
  by_cases ha : a < 0 <;> simp [indicator_apply, ha]

private theorem w826453 (S : L) (h : w560912 L) : Tendsto (fun n : ℕ => ∫ t in (-(n : ℝ))..n,
    (val (S ⊓ h.step t) - if t ≤ 0 then val S else 0)) atTop (𝓝 (w530770 (v777704 S) h)) := by
  rw [w881173]
  exact intervalIntegral_tendsto_integral (w164374 S h)
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop

section Max
variable (hd : w726447 P d) {h : w560912 L} (max : ∀ a, w426577 P d a (h.step a)) {B : ℝ}
  (hB : ∀ S ∈ P, d S ≤ B * √(val S))
include hd max hB

theorem w489966 {S : L} (hS : S ∈ P) : d S ≤ w530770 (v777704 S) h := by
  have hu := w294954 h S
  have mem : ∀ b, S ⊓ h.step b ∈ P := fun b => P.infClosed hS (max b).1
  have vS := w919790 S
  have comb : ∀ n : ℕ, d S ≤ (∫ t in (-(n : ℝ))..n,
      (val (S ⊓ h.step t) - if t ≤ 0 then val S else 0)) + |B| * √(val (h.step n)) := by
    intro n
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have w := w501225
      (V := fun t => -(d (S ⊓ h.step t) - t * val (S ⊓ h.step t))) hu (by linarith : -(n : ℝ) ≤ n)
      fun b c hbc => by
        have w942729 := hd.sup _ (mem b) _ (max c).1
        have w382937 := (max c).2 _ (P.supClosed (mem b) (max c).1)
        have e1 : S ⊓ h.step b ⊓ h.step c = S ⊓ h.step c := by
          rw [inf_assoc, inf_eq_right.2 (h.anti hbc)]
        have w097175 := w919496.w391512 (S ⊓ h.step b) (h.step c)
        rw [e1] at w942729 w097175
        linear_combination w942729 + w382937 + c * w097175
    have w942729 := hd.sup _ hS _ (max (-n)).1
    have w382937 := (max (-n)).2 _ (P.supClosed hS (max (-n)).1)
    have w097175 := congrArg ((-(n : ℝ)) * ·) (w919496.w391512 S (h.step (-n)))
    have h1 := hB _ (mem n)
    have h2 : B * √(val (S ⊓ h.step n)) ≤ |B| * √(val (h.step n)) := by
      gcongr <;> first | exact le_abs_self B | exact w919496.w543731 inf_le_right
    have h3 : 0 ≤ n * val (S ⊓ h.step n) := mul_nonneg hn (w919790 _)
    rw [intervalIntegral.integral_sub hu.intervalIntegrable (w037017 vS).intervalIntegrable,
      w607136 vS hn]
    linarith
  have T := (w826453 S h).add
    (((Real.continuous_sqrt.tendsto 0).comp (w221226 h)).const_mul |B|)
  rw [Real.sqrt_zero, mul_zero, add_zero] at T
  exact ge_of_tendsto T (Eventually.of_forall comb)

omit hB in
theorem w024006 (a : ℝ) : w530770 (v777704 (h.step a)) h ≤ d (h.step a) := by
  have vS := w919790 (h.step a)
  refine le_of_tendsto (w826453 _ h) (eventually_atTop.2 ⟨⌈|a|⌉₊, fun n hn => ?_⟩)
  have hn' : |a| ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have h1 : -(n : ℝ) ≤ a := by linarith [neg_abs_le a]
  have h2 : a ≤ n := by linarith [le_abs_self a]
  have ii := fun u v => (w294954 h (h.step a)).intervalIntegrable (μ := volume) (a := u) (b := v)
  rw [intervalIntegral.integral_sub (ii _ _) (w037017 vS).intervalIntegrable,
    w607136 vS (by linarith), ← intervalIntegral.integral_add_adjacent_intervals (ii _ a)
    (ii a _)]
  have S1 := w080978 h.anti max h2
  have w450000 := (max n).2 ⊥ hd.bot_mem
  rw [hd.bot, w694147.val_bot] at w450000
  rw [w675262 h1 (g := fun _ => val (h.step a)) fun t _ ht => by rw [inf_eq_left.2 (h.anti ht)],
    w675262 h2 (g := fun t => val (h.step t)) fun t ht _ => by rw [inf_eq_right.2 (h.anti ht.le)],
    intervalIntegral.integral_const, smul_eq_mul]
  linarith
end Max

theorem w798740 (h0 : d ⊥ = 0) (bot : ⊥ ∈ P) (top : ⊤ ∈ P) {B : ℝ}
    (hB : ∀ y : w560912 L, (range y.step).Finite → (∀ a, y.step a ∈ P) → w615686 d y ≤ B * w225675 y)
    {S : L} (hS : S ∈ P) :
    d S ≤ B * √(val S) := by
  have k := hB (v777704 S) (w925553.w647524 S) (fun a => by
    rw [w340612]
    split_ifs <;> assumption)
  rwa [w925553.w401945 h0, w932654] at k

theorem w726447.w501296 (hd : w726447 P d) {B : ℝ}
    (hB : ∀ y : w560912 L, (range y.step).Finite → (∀ a, y.step a ∈ P) → w615686 d y ≤ B * w225675 y) :
    ∃ h : w560912 L, (∀ S ∈ P, d S ≤ w530770 (v777704 S) h) ∧
      (∀ a, h.step a ∈ P ∧ d (h.step a) = w530770 (v777704 (h.step a)) h) ∧ w225675 h ≤ |B| := by
  obtain ⟨s, anti, left, top, bot, max⟩ := hd.v480167
  have hB' : ∀ S ∈ P, d S ≤ B * √(val S) := fun S hS =>
    w798740 hd.bot hd.bot_mem hd.top_mem hB hS
  let w972207 : ℕ → w560912 L := fun n => w560912.v376620 _ (w007730 anti left (R := (n : ℝ) + 1) (by positivity))
  have w364621 : ∀ n : ℕ, v804745 (w972207 n) ((n : ℝ) + 1) := fun n =>
    ⟨fun a ha => ite_eq_left ha,
      fun a ha => (ite_eq_right (by linarith)).trans (ite_eq_right (by linarith))⟩
  have cm : ∀ (n : ℕ) a, -((n : ℝ) + 1) < a → a ≤ (n : ℝ) + 1 → (w972207 n).step a = s a :=
    fun n a h1 h2 => (ite_eq_right (by linarith)).trans (ite_eq_left h2)
  have cn : ∀ n, w225675 (w972207 n) ≤ |B| := fun n =>
    w784068 hd anti max (w364621 n) (cm n) (by positivity) hB
  have sq := w447641 anti cn cm
  let h : w560912 L := ⟨s, anti, left, top, bot, sq.1, sq.2⟩
  refine ⟨h, fun S hS => w489966 hd max hB' hS, fun a => ⟨(max a).1,
    le_antisymm (w489966 hd max hB' (max a).1) (w024006 hd max a)⟩, ?_⟩
  have w936341 : ∀ (n : ℕ) a, -((n : ℝ≥0) : ℝ) < a → a ≤ ((n : ℝ≥0) : ℝ) →
      (h.v311397 n).step a = s a := fun n a h1 h2 => by
    rw [w664324]
    simp only [not_le.2 h1, h2, ↓reduceIte]
    try rfl
  have T := (w829514 h).const_add |B|
  rw [add_zero] at T
  refine ge_of_tendsto T (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  have w246440 : dist (h.v311397 n) 0 ≤ |B| := w784068 hd anti max (w750666 h n) (w936341 n)
    (by exact_mod_cast (show 0 < n by omega)) hB
  have t := dist_triangle h (h.v311397 n) 0
  show dist h 0 ≤ _
  linarith

end w925553
end w357961
