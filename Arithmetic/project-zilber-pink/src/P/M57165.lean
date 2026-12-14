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
  w241212 : ∀ (x : ℕ → L) (y : L) (c : ℝ≥0∞), Tendsto (fun i => v560712 (x i) y) atTop (𝓝 0) →
    (∀ i, D (x i) ≤ c) → D y ≤ c
structure w047873 (N : ℝ) (f : L → ℝ) : Prop where
  bot : f ⊥ = 0
  top : f ⊤ = 0
  sub : ∀ x y, f (x ⊔ y) + f (x ⊓ y) ≤ f x + f y
  w994276 : ∀ x y, f x - f y ≤ N * v560712 x y
namespace w047873
variable {N : ℝ} {f : L → ℝ} {x y : w560912 L} {R : ℝ}
private theorem w697421 (hf : w047873 N f) (x : w560912 L) :
    Antitone fun a => f (x.step a) + N * val (x.step a) := fun a b h => by
  have := hf.w994276 (x.step b) (x.step a)
  rw [w217093 (x.anti h)] at this
  linarith
theorem w307784 (hf : w047873 N f) (x : w560912 L) : Measurable fun a => f (x.step a) := by
  convert (hf.w697421 x).measurable.sub
    ((Antitone.measurable fun _ _ h => w919496.w472769 (x.anti h)).const_mul N) using 1
  ext; simp
theorem w545179 (hf : w047873 N f) (x : w560912 L) (a b : ℝ) :
    IntervalIntegrable (fun c => f (x.step c)) volume a b := by
  convert ((hf.w697421 x).intervalIntegrable (a := a) (b := b)).sub
    ((w881596 x a b).const_mul N) using 1
  ext; simp
theorem w465328 (hf : w047873 N f) (hx : w032032 x R) :
    (Function.support fun a => f (x.step a)) ⊆ Ioc (-R) R := fun a ha =>
  ⟨lt_of_not_ge fun h => ha (by simp [hx.w818837 h, hf.top]),
    le_of_not_gt fun h => ha (by simp [hx.2 a h, hf.bot])⟩
theorem w855786 (hf : w047873 N f) (hx : w032032 x R) : Integrable fun a => f (x.step a) :=
  (integrableOn_iff_integrable_of_support_subset (hf.w465328 hx)).1
    (hf.w545179 x (-R) R).1
private theorem w101797 (hf : w047873 N f) (hx : w032032 x R) :
    w615686 (fun S => -f S) x = -∫ a, f (x.step a) := by
  have hi := hf.w855786 hx
  rw [w615686, ← intervalIntegral.integral_Iic_add_Ioi (b := 0) hi.integrableOn hi.integrableOn]
  simp [hf.top, integral_neg, add_comm]
private theorem w800564 (hf : w047873 N f) (hN : 0 ≤ N) (hm : v296260 L = 1)
    (hx : w032032 x R) (hy : w032032 y R) (h : ∀ a, x.step a ≤ y.step a) :
    |(∫ a, f (x.step a)) - ∫ a, f (y.step a)| ≤ N * dist y x := by
  have hR := hx.v479103 hm
  have e : ∀ z : w560912 L, w032032 z R → ∫ a, f (z.step a) = ∫ a in -R..R, f (z.step a) := by
    intro z hz
    rw [intervalIntegral.integral_of_le (by linarith),
      setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha =>
        Function.notMem_support.1 fun h' => ha (hf.w465328 hz h')]
  rw [e x hx, e y hy, ← intervalIntegral.integral_sub (hf.w545179 x _ _)
    (hf.w545179 y _ _)]
  have hI := (hf.w545179 x (-R) R).sub (hf.w545179 y (-R) R)
  have hV := ((w881596 y (-R) R).sub
    (w881596 x _ _)).const_mul N
  calc _ ≤ ∫ a in -R..R, N * (val (y.step a) - val (x.step a)) := by
        refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans
          (intervalIntegral.integral_mono_on (by linarith) hI.abs hV fun a _ => ?_)
        have h₂ := hf.w994276 (y.step a) (x.step a)
        rw [w640794] at h₂
        rw [← w217093 (h a), abs_le]
        constructor <;> linarith [hf.w994276 (x.step a) (y.step a)]
    _ ≤ N * dist y x := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (w729323 hm hR hx hy) hN
theorem w763912 (hf : w047873 N f) (hN : 0 ≤ N) (hm : v296260 L = 1) (hx : w032032 x R)
    (hy : w032032 y R) :
    ∫ a, f ((x ⊞₂ y).step a) ≤ (∫ a, f (x.step a)) + ∫ a, f (y.step a) := by
  have hR := hx.v479103 hm
  have key : ∀ δ (hδ : 0 < δ), ∫ a, f ((x ⊞₂ y).step a) ≤
      (∫ a, f (x.step a)) + (∫ a, f (y.step a)) + 4 * N * δ := fun δ hδ => by
    have w355409 := hx.v189190 hδ; have w961203 := hy.v189190 hδ
    have hc := w927244 (fun S => -f S) (by simp [hf.bot])
      (fun a b => by linarith [hf.sub a b]) (hx.w375817 hδ) (hy.w375817 hδ)
    rw [w101797 hf w355409, w101797 hf w961203, w101797 hf (w355409.w984114 w961203)] at hc
    have d : ∀ z : w560912 L, N * dist z (z.v189190 δ 0 hδ) ≤ N * δ := fun z =>
      mul_le_mul_of_nonneg_left (by simpa [hm] using w756577 hδ z) hN
    have e₁ := hf.w800564 hN hm w355409 (hx.w124723 (by linarith)) (w299680 hδ x)
    have e₂ := hf.w800564 hN hm w961203 (hy.w124723 (by linarith)) (w299680 hδ y)
    have e₃ := hf.w800564 hN hm (w355409.w984114 w961203) ((hx.w984114 hy).w124723 (by linarith))
      (w901970 (w299680 hδ x) (w299680 hδ y))
    have d₃ := mul_le_mul_of_nonneg_left (w933315 x y (x.v189190 δ 0 hδ) (y.v189190 δ 0 hδ)) hN
    rw [abs_le] at e₁ e₂ e₃
    linarith [d x, d y]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := exists_pos_mul_lt hε (4 * N)
  linarith [key δ hδ]
end w047873
def w762341 (D : L → ℝ≥0∞) (N : ℕ) (x : L) : ℝ≥0∞ := ⨅ y, D y + ENNReal.ofReal (N * v560712 x y)
theorem w108362 (D : L → ℝ≥0∞) (N : ℕ) (x : L) : w762341 D N x ≤ D x :=
  (iInf_le (fun y => D y + ENNReal.ofReal (N * v560712 x y)) x).trans (by simp [w445792])
theorem w845942 (D : L → ℝ≥0∞) (x : L) : Monotone fun N => w762341 D N x := fun _ _ h =>
  iInf_mono fun y => add_le_add le_rfl
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) (w678893 x y)))
theorem w109987 (D : L → ℝ≥0∞) (N : ℕ) (x x' : L) :
    w762341 D N x ≤ w762341 D N x' + ENNReal.ofReal (N * v560712 x x') := by
  rw [w762341, w762341, ENNReal.iInf_add]
  refine iInf_mono fun y => ?_
  rw [add_assoc]
  refine add_le_add le_rfl ((ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le)
  rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith [w654087 x x' y]) N.cast_nonneg
namespace w445086
variable {D : L → ℝ≥0∞}
theorem w115616 (hD : w445086 D) (N : ℕ) (x : L) : w762341 D N x ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [hD.bot, zero_add]; exact ENNReal.ofReal_ne_top)
    (iInf_le (fun y => D y + ENNReal.ofReal (N * v560712 x y)) ⊥)
private theorem w453418 (hD : w445086 D) (N : ℕ) (x x' : L) :
    w762341 D N (x ⊔ x') + w762341 D N (x ⊓ x') ≤ w762341 D N x + w762341 D N x' := by
  refine ENNReal.le_iInf_add_iInf fun y y' =>
    (add_le_add (iInf_le _ (y ⊔ y')) (iInf_le _ (y ⊓ y'))).trans ?_
  rw [add_add_add_comm, add_add_add_comm (D y), ← ENNReal.ofReal_add
    (mul_nonneg N.cast_nonneg (w678893 _ _)) (mul_nonneg N.cast_nonneg (w678893 _ _)),
    ← mul_add]
  refine add_le_add (hD.sub y y') ((ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (w452387 x y x' y') N.cast_nonneg)).trans ?_)
  rw [mul_add]; exact ENNReal.ofReal_add_le
theorem w519464 (hD : w445086 D) (N : ℕ) : w047873 N fun x => (w762341 D N x).toReal where
  bot := by simp only [le_zero_iff.1 ((w108362 D N ⊥).trans_eq hD.bot), ENNReal.toReal_zero]
  top := by simp only [le_zero_iff.1 ((w108362 D N ⊤).trans_eq hD.top), ENNReal.toReal_zero]
  sub a b := by
    have t := hD.w115616 N
    rw [← ENNReal.toReal_add (t _) (t _)]
    exact ENNReal.toReal_le_add (hD.w453418 N a b) (t _) (t _)
  w994276 a b := by
    have h := ENNReal.toReal_le_add (w109987 D N a b) (hD.w115616 N b)
      ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (mul_nonneg N.cast_nonneg (w678893 a b))] at h
    linarith
theorem w278952 (hD : w445086 D) (x : L) : ⨆ N, w762341 D N x = D x := by
  set c := ⨆ N, w762341 D N x
  refine le_antisymm (iSup_le fun N => w108362 D N x)
    (ENNReal.le_of_forall_pos_le_add fun ε hε hc => ?_)
  have := fun N : ℕ => iInf_lt_iff.1 ((le_iSup (fun N => w762341 D N x) N).trans_lt
    (ENNReal.lt_add_right hc.ne (ENNReal.coe_ne_zero.2 hε.ne')))
  choose y hy using this
  refine hD.w241212 y x _ ?_ fun N => le_self_add.trans (hy N).le
  refine squeeze_zero' (Eventually.of_forall fun N => w678893 _ _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (c + ε).toReal)
  filter_upwards [eventually_gt_atTop 0] with N hN
  have h := (ENNReal.ofReal_lt_iff_lt_toReal (mul_nonneg N.cast_nonneg (w678893 _ _))
    (ENNReal.add_ne_top.2 ⟨hc.ne, ENNReal.coe_ne_top⟩)).1
    (le_add_self.trans_lt (hy N))
  rw [w640794, le_div_iff₀ (by positivity)]
  linarith
private theorem w310645 (hD : w445086 D) (N : ℕ) (x : w560912 L) :
    Measurable fun a => w762341 D N (x.step a) := by
  simpa [ENNReal.ofReal_toReal, hD.w115616] using
    ((hD.w519464 N).w307784 x).ennreal_ofReal
theorem w307784 (hD : w445086 D) (x : w560912 L) : Measurable fun a => D (x.step a) := by
  simpa only [hD.w278952] using Measurable.iSup fun N => hD.w310645 N x
private theorem w339218 (hD : w445086 D) (N : ℕ) {x : w560912 L} {R : ℝ} (hx : w032032 x R) :
    ∫⁻ a, w762341 D N (x.step a) = ENNReal.ofReal (∫ a, (w762341 D N (x.step a)).toReal) := by
  rw [ofReal_integral_eq_lintegral_ofReal ((hD.w519464 N).w855786 hx)
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
  simp [ENNReal.ofReal_toReal, hD.w115616]
theorem w430105 (hD : w445086 D) (hm : v296260 L = 1) {x y : w560912 L} {R : ℝ}
    (hx : w032032 x R) (hy : w032032 y R) :
    ∫⁻ a, D ((x ⊞₂ y).step a) ≤ (∫⁻ a, D (x.step a)) + ∫⁻ a, D (y.step a) := by
  have e : ∀ z : w560912 L, ∫⁻ a, D (z.step a) = ⨆ N, ∫⁻ a, w762341 D N (z.step a) := fun z => by
    simp_rw [← hD.w278952]
    exact lintegral_iSup (fun N => hD.w310645 N z) fun N M h a => w845942 D _ h
  rw [e, e, e]
  refine iSup_le fun N => le_trans ?_ (add_le_add (le_iSup _ N) (le_iSup _ N))
  rw [hD.w339218 N (hx.w984114 hy), hD.w339218 N hx, hD.w339218 N hy]
  exact (ENNReal.ofReal_le_ofReal
    ((hD.w519464 N).w763912 (Nat.cast_nonneg N) hm hx hy)).trans ENNReal.ofReal_add_le
end w445086

end w357961.w080701
