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

theorem w501225 {V r : ℝ → ℝ} (anti : Antitone r) {a c : ℝ} (hac : a ≤ c)
    (h : ∀ x y, x ≤ y → V y - V x ≤ (y - x) * r x) : V c - V a ≤ ∫ b in a..c, r b := by
  have step : ∀ δ, 0 ≤ δ → ∀ n : ℕ,
      V (a + n * δ) - V a - ∫ b in a..(a + n * δ), r b ≤ δ * (r a - r (a + n * δ)) := fun δ hδ n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have hy : a + n * δ ≤ a + n * δ + δ := le_add_of_nonneg_right hδ
      have h₁ := h _ _ hy
      have h₂ := w690284 anti hy
      rw [Nat.cast_succ, add_one_mul, ← add_assoc, ← intervalIntegral.integral_add_adjacent_intervals
        (b := a + n * δ) anti.intervalIntegrable anti.intervalIntegrable]
      rw [add_sub_cancel_left] at h₁ h₂
      linarith [h₂.1]
  have lim : Tendsto (fun n : ℕ => (c - a) / n * (r a - r c)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (c - a)).mul_const (r a - r c)
  rw [← sub_nonpos]
  refine ge_of_tendsto lim ((eventually_gt_atTop 0).mono fun n hn => ?_)
  have := step ((c - a) / n) (div_nonneg (sub_nonneg.2 hac) n.cast_nonneg) n
  rwa [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne'), add_sub_cancel] at this

theorem w080978 {s : ℝ → L} (anti : Antitone s) (max : ∀ a, w426577 P d a (s a)) {a c : ℝ} (h : a ≤ c) :
    d (s a) - a * val (s a) - (d (s c) - c * val (s c)) = ∫ b in a..c, val (s b) := by
  have := w658641 (V := fun b => b * val (s b) - d (s b)) (r := fun b => val (s b))
    (fun x y e => w472769 (anti e)) h fun x y _ _ =>
      ⟨by linarith [(max x).2 _ (max y).1], by linarith [(max y).2 _ (max x).1]⟩
  linarith

theorem w277100 (x : w560912 L) (a : ℝ) : w426577 ⊤ (fun S => w530770 (v777704 S) x) a (x.step a) :=
  ⟨trivial, fun S _ => (w383440 x a S).1⟩

theorem w510089 (x : w560912 L) : w530770 (v777704 ⊥) x = 0 := by rw [w390320, w468558]

theorem w466033 (S : L) (x : w560912 L) : w530770 (v777704 S) x ≤ w225675 x * √(val S) := by
  have := w335166 S ⊥ x
  rw [w510089, sub_zero, w919496.w640794, w919496.w217093 bot_le, w694147.val_bot, sub_zero] at this
  exact (le_abs_self _).trans this

theorem w007730 {s : ℝ → L} (anti : Antitone s) (left : ∀ a, s a = ⨅ b ∈ Iio a, s b) {R : ℝ} (hR : 0 ≤ R) :
    w023178 fun a => if a ≤ -R then ⊤ else if a ≤ R then s a else ⊥ := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ → L, t = fun a => if a ≤ -R then ⊤ else if a ≤ R then s a else ⊥ := ⟨_, rfl⟩
  have low : ∀ a ≤ -R, t a = ⊤ := fun a ha => by simp [ht, ha]
  have high : ∀ a > R, t a = ⊥ := fun a ha => by simp [ht, ha.not_ge, show ¬a ≤ -R by linarith]
  have mid : ∀ a, -R < a → a ≤ R → t a = s a := fun a h₁ h₂ => by simp [ht, h₁.not_ge, h₂]
  have w267311 : Antitone t := fun a b hab => by
    rcases le_or_gt a (-R) with h₁ | h₁
    · rw [low a h₁]; exact le_top
    rcases le_or_gt b R with h₂ | h₂
    · rw [mid a h₁ (hab.trans h₂), mid b (h₁.trans_le hab) h₂]; exact anti hab
    · rw [high b h₂]; exact bot_le
  rw [← ht]
  refine ⟨w267311, fun a => le_antisymm (le_iInf₂ fun b hb => w267311 (le_of_lt hb)) ?_,
    top_le_iff.1 (le_iSup_of_le (-R) (low _ le_rfl).ge), le_bot_iff.1 (iInf_le_of_le (R + 1) (high _ (by simp)).le),
    (w011977 w267311 low high).1, (w011977 w267311 low high).2⟩
  rcases le_or_gt a (-R) with h₁ | h₁
  · rw [low a h₁]; exact le_top
  rcases le_or_gt a R with h₂ | h₂
  · rw [mid a h₁ h₂, left a]
    refine le_iInf₂ fun b hb => ?_
    obtain ⟨c, hc, hca⟩ := exists_between (max_lt h₁ hb)
    exact iInf₂_le_of_le c hca ((mid c ((le_max_left _ _).trans_lt hc) (hca.le.trans h₂)).trans_le
      (anti ((le_max_right _ _).trans hc.le)))
  · obtain ⟨c, hc, hca⟩ := exists_between h₂
    exact iInf₂_le_of_le c hca ((high c hc).trans_le bot_le)

section Cut
variable {s : ℝ → L} (hd : w726447 P d) (anti : Antitone s) (max : ∀ a, w426577 P d a (s a)) {R : ℝ} {x : w560912 L}
  (hx : v804745 x R) (mid : ∀ a, -R < a → a ≤ R → x.step a = s a)
include hd anti max hx mid

theorem w040626 {a : ℝ} (h₁ : -R < a) (h₂ : a ≤ R) :
    w530770 (v777704 (s a)) x ≤ d (s a) ∧ w530770 (v777704 (s a)) x - w530770 (v777704 ⊤) x ≤ d (s a) - d ⊤ := by
  have w118672 : ∀ u v, -R ≤ u → u ≤ v → v ≤ R → ∫ b in u..v, val (x.step b) = ∫ b in u..v, val (s b) :=
    fun u v hu huv w573381 => by
      rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv]
      exact setIntegral_congr_fun measurableSet_Ioc fun b hb => by rw [mid b (hu.trans_lt hb.1) (hb.2.trans w573381)]
  constructor
  · have e₁ := w080978 anti max h₂
    have e₂ := w080978 x.anti (w277100 x) h₂
    have h₃ := (max R).2 ⊥ hd.bot_mem
    have h₄ : w530770 (v777704 (s R)) x ≤ R * val (s R) := by
      refine (w068042 _ (y := const R) fun b => ?_).trans_eq (by rw [w044525, w120078, w489059])
      rcases le_or_gt b R with h | h
      · rw [w747297 h]; exact le_top
      · rw [hx.high b h]; exact bot_le
    rw [w118672 a R h₁.le h₂ le_rfl, mid a h₁ h₂, mid R (h₁.trans_le h₂) le_rfl] at e₂
    rw [hd.bot, w694147.val_bot] at h₃
    linarith
  · have e₁ := w080978 anti max h₁.le
    have e₂ := w080978 x.anti (w277100 x) h₁.le
    rw [w118672 (-R) a le_rfl h₁.le h₂, mid a h₁ h₂, hx.low _ le_rfl] at e₂
    linarith [(max (-R)).2 ⊤ hd.top_mem]

theorem w784068 (hR : 0 < R) {B : ℝ}
    (hB : ∀ y : w560912 L, (range y.step).Finite → (∀ a, y.step a ∈ P) → w615686 d y ≤ B * w225675 y) : w225675 x ≤ |B| := by
  have mem : ∀ a, x.step a ∈ P := fun a => by
    rcases le_or_gt a (-R) with h₁ | h₁
    · rw [hx.low a h₁]; exact hd.top_mem
    rcases le_or_gt a R with h₂ | h₂
    · rw [mid a h₁ h₂]; exact (max a).1
    · rw [hx.high a h₂]; exact hd.bot_mem
  have pos : ∀ a > 0, w530770 (v777704 (x.step a)) x ≤ d (x.step a) := fun a ha => by
    rcases le_or_gt a R with h | h
    · rw [mid a (by linarith) h]; exact (w040626 hd anti max hx mid (by linarith) h).1
    · rw [hx.high a h, w510089, hd.bot]
  have neg : ∀ a ≤ 0, w530770 (v777704 (x.step a)) x - w530770 (v777704 ⊤) x ≤ d (x.step a) - d ⊤ := fun a ha => by
    rcases le_or_gt a (-R) with h | h
    · rw [hx.low a h, sub_self, sub_self]
    · rw [mid a h (by linarith)]; exact (w040626 hd anti max hx mid h (by linarith)).2
  have key : ∀ δ (hδ : 0 < δ), w530770 (x.v189190 δ 0 hδ) x ≤ B * w225675 (x.v189190 δ 0 hδ) := fun δ hδ => by
    rw [w911232]
    refine (w416546 (w510089 x) hd.bot (hx.w375817 hδ) (fun a ha => pos _ ?_)
      fun a ha => neg _ ?_).trans (hB _ (hx.w375817 hδ) fun a => mem _)
    · have : 0 < ⌈(a - 0) / δ⌉ := Int.ceil_pos.2 (by rw [sub_zero]; positivity)
      rw [zero_add]; positivity
    · have : ⌈(a - 0) / δ⌉ ≤ 0 := Int.ceil_nonpos.2 (by rw [sub_zero]; exact div_nonpos_of_nonpos_of_nonneg ha hδ.le)
      rw [zero_add]; exact mul_nonpos_of_nonneg_of_nonpos hδ.le (by exact_mod_cast this)
  have lim : Tendsto (fun n : ℕ => x.v189190 (1 / (n + 1)) 0 Nat.one_div_pos_of_nat) atTop (𝓝 x) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (dist_comm _ _).trans_le (w756577 _ x)) ?_)
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const √(v296260 L)
  have sq : w530770 x x ≤ B * w225675 x := le_of_tendsto_of_tendsto'
    (((w491093.comp (Continuous.prodMk_left x)).tendsto x).comp lim) ((lim.dist tendsto_const_nhds).const_mul B)
    fun n => key _ _
  rw [w206583] at sq
  nlinarith [le_abs_self B, w603083 x, abs_nonneg B]
end Cut

theorem w447641 {s : ℝ → L} (anti : Antitone s) {C : ℝ} {x : ℕ → w560912 L} (hx : ∀ n, w225675 (x n) ≤ C)
    (mid : ∀ (n : ℕ) a, -(n + 1 : ℝ) < a → a ≤ n + 1 → (x n).step a = s a) :
    IntegrableOn (fun a => a * val (s a)) (Ioi 0) ∧ IntegrableOn (fun a => a * (v296260 L - val (s a))) (Iio 0) := by
  have ev : ∀ a, ∀ᶠ n in atTop, (x n).step a = s a := fun a => by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |a|] with n hn
    exact mid n a (by linarith [neg_abs_le a]) (by linarith [le_abs_self a])
  have w766448 : ∀ t : ℝ → L, Antitone t → Measurable fun a => val (t a) := fun t ht =>
    Antitone.measurable fun a b h => w472769 (ht h)
  have w352156 : ∀ (F : ℕ → ℝ → ℝ) (G : ℝ → ℝ), (∀ n, Measurable (F n)) → Measurable G → (∀ a > 0, 0 ≤ G a) →
      (∀ a, ∀ᶠ n in atTop, F n a = G a) →
      (∀ n, ∫⁻ a in Ioi 0, ENNReal.ofReal (F n a) ≤ ENNReal.ofReal (w225675 (x n) ^ 2)) → IntegrableOn G (Ioi 0) :=
    fun F G hF hG pos ev bound => by
      refine ⟨hG.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
        (ae_restrict_of_forall_mem measurableSet_Ioi pos)).2 (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := C ^ 2)))⟩
      calc ∫⁻ a in Ioi 0, ENNReal.ofReal (G a) = ∫⁻ a in Ioi 0, liminf (fun n => ENNReal.ofReal (F n a)) atTop :=
            lintegral_congr fun a => ((tendsto_const_nhds.congr' ((ev a).mono fun n hn => by rw [hn])).liminf_eq).symm
        _ ≤ liminf (fun n => ∫⁻ a in Ioi 0, ENNReal.ofReal (F n a)) atTop :=
            lintegral_liminf_le fun n => (hF n).ennreal_ofReal
        _ ≤ ENNReal.ofReal (C ^ 2) := liminf_le_of_frequently_le' (.of_forall fun n => (bound n).trans
            (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (w603083 _) (hx n) 2)))
  refine ⟨w352156 (fun n a => a * val ((x n).step a)) _ (fun n => measurable_id.mul (w766448 _ (x n).anti))
    (measurable_id.mul (w766448 _ anti)) (fun a ha => mul_nonneg ha.le (w919790 _))
    (fun a => (ev a).mono fun n hn => by rw [hn]) fun n => w204363 _, ?_⟩
  have neg := w352156 (fun n a => a * (v296260 L - val ((x n).step (-a)))) (fun a => a * (v296260 L - val (s (-a))))
    (fun n => measurable_id.mul (((w766448 _ (x n).anti).comp measurable_neg).const_sub _))
    (measurable_id.mul (((w766448 _ anti).comp measurable_neg).const_sub _))
    (fun a ha => mul_nonneg ha.le (sub_nonneg.2 (w021539 _)))
    (fun a => (ev (-a)).mono fun n hn => by rw [hn]) fun n => w836956 _
  rw [← neg_zero] at neg
  simpa using neg.comp_neg_Iio.neg

section Max
variable (hd : w726447 P d) {h : w560912 L} (max : ∀ a, w426577 P d a (h.step a)) {B : ℝ}
  (hB : ∀ S ∈ P, d S ≤ B * √(val S))
include hd max hB

theorem w489966 {S : L} (hS : S ∈ P) : d S ≤ w530770 (v777704 S) h := by
  have mem : ∀ b, S ⊓ h.step b ∈ P := fun b => P.inf_mem hS (max b).1
  have anti : Antitone fun b => val (S ⊓ h.step b) := fun a b e => w472769 (inf_le_inf_left S (h.anti e))
  have w028214 : ∀ x y, x ≤ y → y * val (S ⊓ h.step y) - d (S ⊓ h.step y) - (x * val (S ⊓ h.step x) - d (S ⊓ h.step x)) ≤
      (y - x) * val (S ⊓ h.step x) := fun x y hxy => by
    have h₁ := hd.sup _ (mem x) _ (max y).1
    have h₂ := (max y).2 _ (P.sup_mem (mem x) (max y).1)
    have h₃ := w919496.w391512 (S ⊓ h.step x) (h.step y)
    rw [inf_assoc, inf_eq_right.2 (h.anti hxy)] at h₁ h₃
    rw [eq_sub_of_add_eq h₃] at h₂
    linarith
  have bound : ∀ n : ℕ, d S ≤ |B| * √(val (h.step n)) +
      ∫ b in (-n : ℝ)..n, (val (S ⊓ h.step b) - if b ≤ 0 then val S else 0) := fun n => by
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have h₁ := w501225 (V := fun b => b * val (S ⊓ h.step b) - d (S ⊓ h.step b)) anti
      (show (-n : ℝ) ≤ n by linarith) w028214
    have h₂ := hd.sup _ hS _ (max (-n)).1
    have h₃ := (max (-n)).2 _ (P.sup_mem hS (max (-n)).1)
    have h₄ : d (S ⊓ h.step n) ≤ |B| * √(val (h.step n)) := (hB _ (mem n)).trans (mul_le_mul (le_abs_self B)
      (Real.sqrt_le_sqrt (w472769 inf_le_right)) (Real.sqrt_nonneg _) (abs_nonneg B))
    have h₅ := mul_nonneg hn (w919790 (S ⊓ h.step n))
    have w267311 : Antitone fun b : ℝ => if b ≤ 0 then val S else 0 := fun a b e => by
      dsimp only
      split_ifs with hb ha ha
      exacts [le_rfl, absurd (e.trans hb) ha, w919790 S, le_rfl]
    have h₆ : ∫ b in (-n : ℝ)..n, (if b ≤ 0 then val S else 0) = n * val S := by
      have e : (fun b : ℝ => if b ≤ 0 then val S else 0) = (Iic 0).indicator fun _ => val S := by
        ext b; simp [indicator]
      rw [intervalIntegral.integral_of_le (by linarith), e, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic,
        min_eq_right hn, setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
      ring
    rw [eq_sub_of_add_eq (w919496.w391512 S (h.step (-n)))] at h₃
    rw [intervalIntegral.integral_sub anti.intervalIntegrable w267311.intervalIntegrable, h₆]
    linarith
  have lim := (((w221226 h).sqrt).const_mul |B|).add (intervalIntegral_tendsto_integral
    (w164374 S h) (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    tendsto_natCast_atTop_atTop)
  rw [Real.sqrt_zero, mul_zero, zero_add, ← w881173] at lim
  exact ge_of_tendsto' lim bound

omit hB in
theorem w024006 (a : ℝ) : w530770 (v777704 (h.step a)) h ≤ d (h.step a) := by
  have lim := (((w221226 h).sqrt).const_mul (w225675 h)).const_add (d (h.step a))
  rw [Real.sqrt_zero, mul_zero, add_zero] at lim
  refine ge_of_tendsto lim ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop a] with n hn
  have e₁ := w080978 h.anti max hn
  have e₂ := w080978 h.anti (w277100 h) hn
  have h₃ := (max n).2 ⊥ hd.bot_mem
  have h₄ := w466033 (h.step n) h
  have h₅ := mul_nonneg (n.cast_nonneg (α := ℝ)) (w919790 (h.step n))
  rw [hd.bot, w694147.val_bot] at h₃
  linarith
end Max

theorem w798740 (h0 : d ⊥ = 0) (bot : ⊥ ∈ P) (top : ⊤ ∈ P) {B : ℝ}
    (hB : ∀ y : w560912 L, (range y.step).Finite → (∀ a, y.step a ∈ P) → w615686 d y ≤ B * w225675 y) {S : L} (hS : S ∈ P) :
    d S ≤ B * √(val S) := by
  have := hB (v777704 S) (w647524 S) fun a => by rw [w340612]; split_ifs <;> assumption
  rwa [w401945 h0, ← Real.sqrt_sq (w603083 _), w626534] at this

theorem w726447.w501296 (hd : w726447 P d) {B : ℝ}
    (hB : ∀ y : w560912 L, (range y.step).Finite → (∀ a, y.step a ∈ P) → w615686 d y ≤ B * w225675 y) :
    ∃ h : w560912 L, (∀ S ∈ P, d S ≤ w530770 (v777704 S) h) ∧ (∀ a, h.step a ∈ P ∧ d (h.step a) = w530770 (v777704 (h.step a)) h) ∧
      w225675 h ≤ |B| := by
  obtain ⟨s, anti, left, top, bot, max⟩ := hd.v480167
  have pos : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  let x : ℕ → w560912 L := fun n => .v376620 _ (w007730 anti left (pos n).le)
  have w694196 : ∀ n, v804745 (x n) (n + 1) := fun n => ⟨fun a ha => ite_eq_left ha, fun a ha =>
    (ite_eq_right (by linarith [pos n])).trans (ite_eq_right ha.not_ge)⟩
  have mid : ∀ (n : ℕ) a, -(n + 1 : ℝ) < a → a ≤ n + 1 → (x n).step a = s a := fun n a h₁ h₂ =>
    (ite_eq_right h₁.not_ge).trans (ite_eq_left h₂)
  have norm : ∀ n, w225675 (x n) ≤ |B| := fun n => w784068 hd anti max (w694196 n) (mid n) (pos n) hB
  have int := w447641 anti norm mid
  let h : w560912 L := ⟨s, anti, left, top, bot, int.1, int.2⟩
  have le : ∀ S ∈ P, d S ≤ w530770 (v777704 S) h := fun S hS =>
    w489966 (h := h) hd max (fun _ => w798740 hd.bot hd.bot_mem hd.top_mem hB) hS
  refine ⟨h, le, fun a => ⟨(max a).1, (le _ (max a).1).antisymm (w024006 (h := h) hd max a)⟩, ?_⟩
  have cut : ∀ n : ℕ, h.v311397 (n + 1 : ℕ) = x n := fun n => by
    ext a
    rw [w664324, NNReal.coe_natCast, Nat.cast_succ]
  have lim := ((w829514 h).comp (tendsto_add_atTop_nat 1)).add_const |B|
  rw [zero_add] at lim
  refine ge_of_tendsto' lim fun n => ?_
  rw [Function.comp_apply, cut]
  exact (dist_triangle h (x n) 0).trans (add_le_add le_rfl (norm n))

end w925553
end w357961
