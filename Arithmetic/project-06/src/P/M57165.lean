module

public import P.M26905

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 w560912 w919496

variable {L : Type*} [w694147 L]

structure w445086 (D : L → ℝ≥0∞) : Prop where
  bot : D ⊥ = 0
  top : D ⊤ = 0
  sub : ∀ x y, D (x ⊔ y) + D (x ⊓ y) ≤ D x + D y
  w241212 : ∀ (x : ℕ → L) (y : L) (c : ℝ≥0∞), Tendsto (fun i => v560712 (x i) y) atTop (𝓝 0) → (∀ i, D (x i) ≤ c) → D y ≤ c

structure w047873 (N : ℝ) (f : L → ℝ) : Prop where
  bot : f ⊥ = 0
  top : f ⊤ = 0
  sub : ∀ x y, f (x ⊔ y) + f (x ⊓ y) ≤ f x + f y
  w994276 : ∀ x y, f x - f y ≤ N * v560712 x y

namespace w047873
variable {N : ℝ} {f : L → ℝ} {x y : w560912 L} {R : ℝ}

private theorem w697421 (hf : w047873 N f) (x : w560912 L) : Antitone fun a => f (x.step a) + N * val (x.step a) := by
  intro a b hab
  have h := hf.w994276 (x.step b) (x.step a)
  rw [w217093 (x.anti hab)] at h
  dsimp only
  linarith

private theorem w593257 (x : w560912 L) : Antitone fun a => val (x.step a) := fun _ _ h =>
  w919496.w472769 (x.anti h)

theorem w307784 (hf : w047873 N f) (x : w560912 L) : Measurable fun a => f (x.step a) := by
  simpa using (hf.w697421 x).measurable.fun_sub ((w593257 x).measurable.const_mul N)

theorem w545179 (hf : w047873 N f) (x : w560912 L) (a b : ℝ) :
    IntervalIntegrable (fun c => f (x.step c)) volume a b := by
  simpa using (hf.w697421 x).intervalIntegrable.sub ((w881596 x a b).const_mul N)

theorem w465328 (hf : w047873 N f) (hx : w032032 x R) : (Function.support fun a => f (x.step a)) ⊆ Ioc (-R) R := by
  intro a ha
  refine ⟨lt_of_not_ge fun h => ha ?_, le_of_not_gt fun h => ha ?_⟩
  · simp only [hx.w818837 h, hf.top]
  · simp only [hx.2 a h, hf.bot]

theorem w855786 (hf : w047873 N f) (hx : w032032 x R) : Integrable fun a => f (x.step a) :=
  (integrableOn_iff_integrable_of_support_subset (hf.w465328 hx)).1 (hf.w545179 x (-R) R).1

private theorem w101797 (hf : w047873 N f) (hx : w032032 x R) :
    w615686 (fun S => -f S) x = -∫ a, f (x.step a) := by
  simp only [w615686, hf.top, neg_zero, sub_zero, integral_neg]
  rw [← neg_add, add_comm, intervalIntegral.integral_Iic_add_Ioi (hf.w855786 hx).integrableOn
    (hf.w855786 hx).integrableOn]

private theorem w800564 (hf : w047873 N f) (hN : 0 ≤ N) (hm : v296260 L = 1) (hx : w032032 x R)
    (hy : w032032 y R) (h : ∀ a, x.step a ≤ y.step a) :
    |(∫ a, f (x.step a)) - ∫ a, f (y.step a)| ≤ N * dist y x := by
  have hR : -R ≤ R := by linarith [hx.v479103 hm]
  have hi := (w881596 y (-R) R).sub (w881596 x (-R) R)
  rw [← intervalIntegral.integral_eq_integral_of_support_subset (hf.w465328 hx),
    ← intervalIntegral.integral_eq_integral_of_support_subset (hf.w465328 hy),
    ← intervalIntegral.integral_sub (hf.w545179 x _ _) (hf.w545179 y _ _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (w729323 hm (hx.v479103 hm) hx hy) hN)
  rw [← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le hR (ae_of_all _ fun a _ => ?_) (hi.const_mul N)
  have h₁ := hf.w994276 (x.step a) (y.step a)
  have h₂ := hf.w994276 (y.step a) (x.step a)
  rw [w640794] at h₂
  rw [w217093 (h a)] at h₁ h₂
  exact abs_le.2 ⟨by linarith, h₁⟩

theorem w763912 (hf : w047873 N f) (hN : 0 ≤ N) (hm : v296260 L = 1) (hx : w032032 x R) (hy : w032032 y R) :
    ∫ a, f ((x ⊞₂ y).step a) ≤ (∫ a, f (x.step a)) + ∫ a, f (y.step a) := by
  have hR := hx.v479103 hm
  have key : ∀ δ > 0, ∫ a, f ((x ⊞₂ y).step a) ≤ (∫ a, f (x.step a)) + (∫ a, f (y.step a)) + 4 * N * δ := by
    intro δ hδ
    have hx' := hx.v189190 hδ
    have hy' := hy.v189190 hδ
    have fin := w927244 (fun S => -f S) (by simp [hf.bot]) (fun a b => by linarith [hf.sub a b])
      (hx.w375817 hδ) (hy.w375817 hδ)
    rw [hf.w101797 hx', hf.w101797 hy', hf.w101797 (hx'.w984114 hy')] at fin
    have w287158 : dist x (x.v189190 δ 0 hδ) ≤ δ := by simpa [hm] using w756577 (θ := 0) hδ x
    have w738747 : dist y (y.v189190 δ 0 hδ) ≤ δ := by simpa [hm] using w756577 (θ := 0) hδ y
    have w271599 := (w933315 x y _ _).trans (add_le_add w287158 w738747)
    have ex := hf.w800564 hN hm hx' (hx.w124723 (by linarith)) (w299680 hδ x)
    have w445233 := hf.w800564 hN hm hy' (hy.w124723 (by linarith)) (w299680 hδ y)
    have w779527 := hf.w800564 hN hm (hx'.w984114 hy') ((hx.w984114 hy).w124723 (by linarith))
      (w901970 (w299680 hδ x) (w299680 hδ y))
    linarith [(abs_le.1 ex).2, (abs_le.1 w445233).2, (abs_le.1 w779527).1, mul_le_mul_of_nonneg_left w287158 hN,
      mul_le_mul_of_nonneg_left w738747 hN, mul_le_mul_of_nonneg_left w271599 hN]
  refine le_of_forall_pos_le_add fun ε hε => (key (ε / (4 * N + 1)) (by positivity)).trans ?_
  gcongr
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith

end w047873

def w762341 (D : L → ℝ≥0∞) (N : ℕ) (x : L) : ℝ≥0∞ := ⨅ y, D y + ENNReal.ofReal (N * v560712 x y)

theorem w108362 (D : L → ℝ≥0∞) (N : ℕ) (x : L) : w762341 D N x ≤ D x :=
  iInf_le_of_le x (by simp [w445792])

theorem w845942 (D : L → ℝ≥0∞) (x : L) : Monotone fun N => w762341 D N x := fun _ _ h =>
  iInf_mono fun y => by gcongr; exact w477133 x y

private theorem w038315 (N : ℕ) (x y x' y' : L) : ENNReal.ofReal (N * v560712 x y + N * v560712 x' y') =
    ENNReal.ofReal (N * v560712 x y) + ENNReal.ofReal (N * v560712 x' y') :=
  ENNReal.ofReal_add (mul_nonneg N.cast_nonneg (w477133 _ _)) (mul_nonneg N.cast_nonneg (w477133 _ _))

theorem w109987 (D : L → ℝ≥0∞) (N : ℕ) (x x' : L) :
    w762341 D N x ≤ w762341 D N x' + ENNReal.ofReal (N * v560712 x x') := by
  rw [w762341, w762341, ENNReal.iInf_add]
  refine iInf_mono fun y => ?_
  rw [add_assoc, ← w038315, ← mul_add, add_comm (v560712 x' y)]
  gcongr
  exact w654087 x x' y

namespace w445086
variable {D : L → ℝ≥0∞}

theorem w115616 (hD : w445086 D) (N : ℕ) (x : L) : w762341 D N x ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [hD.bot, zero_add]; exact ENNReal.ofReal_ne_top)
    (iInf_le (fun y => D y + ENNReal.ofReal (N * v560712 x y)) ⊥)

private theorem w453418 (hD : w445086 D) (N : ℕ) (x x' : L) :
    w762341 D N (x ⊔ x') + w762341 D N (x ⊓ x') ≤ w762341 D N x + w762341 D N x' := by
  refine ENNReal.le_iInf_add_iInf fun y y' => ?_
  refine (add_le_add (iInf_le _ (y ⊔ y')) (iInf_le _ (y ⊓ y'))).trans ?_
  rw [add_add_add_comm, add_add_add_comm (D y), ← w038315, ← w038315, ← mul_add, ← mul_add]
  exact add_le_add (hD.sub y y') (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (w452387 x y x' y') N.cast_nonneg))

theorem w519464 (hD : w445086 D) (N : ℕ) : w047873 N fun x => (w762341 D N x).toReal where
  bot := by rw [le_zero_iff.1 ((w108362 D N ⊥).trans hD.bot.le), ENNReal.toReal_zero]
  top := by rw [le_zero_iff.1 ((w108362 D N ⊤).trans hD.top.le), ENNReal.toReal_zero]
  sub x y := by
    rw [← ENNReal.toReal_add (hD.w115616 N _) (hD.w115616 N _),
      ← ENNReal.toReal_add (hD.w115616 N _) (hD.w115616 N _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hD.w115616 N _, hD.w115616 N _⟩) (hD.w453418 N x y)
  w994276 x y := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hD.w115616 N _, ENNReal.ofReal_ne_top⟩)
      (w109987 D N x y)
    rw [ENNReal.toReal_add (hD.w115616 N _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg N.cast_nonneg (w477133 _ _))] at h
    linarith

theorem w278952 (hD : w445086 D) (x : L) : ⨆ N, w762341 D N x = D x := by
  refine le_antisymm (iSup_le fun N => w108362 D N x) (le_of_forall_gt_imp_ge_of_dense fun c hc => ?_)
  rcases eq_or_ne c ∞ with rfl | hc'
  · exact le_top
  choose y hy using fun N => iInf_lt_iff.1 ((le_iSup (fun N => w762341 D N x) N).trans_lt hc)
  refine hD.w241212 y x c ?_ fun N => le_self_add.trans (hy N).le
  refine squeeze_zero' (Eventually.of_forall fun N => w477133 _ _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat c.toReal)
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [le_div_iff₀ (Nat.cast_pos.2 hN), mul_comm, w640794]
  exact (ENNReal.ofReal_le_iff_le_toReal hc').1 (le_add_self.trans (hy N).le)

private theorem w310645 (hD : w445086 D) (N : ℕ) (x : w560912 L) :
    Measurable fun a => w762341 D N (x.step a) := by
  simpa [ENNReal.ofReal_toReal (hD.w115616 N _)] using ((hD.w519464 N).w307784 x).ennreal_ofReal

theorem w307784 (hD : w445086 D) (x : w560912 L) : Measurable fun a => D (x.step a) := by
  simpa [hD.w278952] using Measurable.iSup fun N => hD.w310645 N x

private theorem w339218 (hD : w445086 D) (N : ℕ) {x : w560912 L} {R : ℝ} (hx : w032032 x R) :
    ∫⁻ a, w762341 D N (x.step a) = ENNReal.ofReal (∫ a, (w762341 D N (x.step a)).toReal) := by
  rw [ofReal_integral_eq_lintegral_ofReal ((hD.w519464 N).w855786 hx)
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
  simp only [ENNReal.ofReal_toReal (hD.w115616 N _)]

theorem w430105 (hD : w445086 D) (hm : v296260 L = 1) {x y : w560912 L} {R : ℝ} (hx : w032032 x R)
    (hy : w032032 y R) : ∫⁻ a, D ((x ⊞₂ y).step a) ≤ (∫⁻ a, D (x.step a)) + ∫⁻ a, D (y.step a) := by
  have sup : ∫⁻ a, D ((x ⊞₂ y).step a) = ⨆ N, ∫⁻ a, w762341 D N ((x ⊞₂ y).step a) := by
    rw [← lintegral_iSup (fun N => hD.w310645 N _) fun _ _ h a => w845942 D _ h]
    simp only [hD.w278952]
  rw [sup]
  refine iSup_le fun N => le_trans ?_
    (add_le_add (lintegral_mono fun a => w108362 D N _) (lintegral_mono fun a => w108362 D N _))
  rw [hD.w339218 N hx, hD.w339218 N hy, hD.w339218 N (hx.w984114 hy)]
  exact (ENNReal.ofReal_le_ofReal ((hD.w519464 N).w763912 N.cast_nonneg hm hx hy)).trans
    ENNReal.ofReal_add_le

end w445086

end w357961.w080701
