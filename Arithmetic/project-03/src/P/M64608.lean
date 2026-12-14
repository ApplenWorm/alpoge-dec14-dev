module

public import P.M24274
public import P.M98918
public import P.M41972

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace w357961
open w903466 v767560 w560912
namespace v556251
namespace w286355
variable {T : v556251}

theorem w303674 {ι : Type} [Fintype ι] {A B : T.Sub ι} (hA : A ∈ T.L ι) (hB : B ∈ T.L ι) :
    T.tow738040.w907786 (A ⊔ B) + T.tow738040.w907786 (A ⊓ B) = T.tow738040.w907786 A + T.tow738040.w907786 B :=
  w738040.w384816 (N := T.tow738040) ⟨A, hA⟩ ⟨B, hB⟩

theorem w962672 (F G : T.tow738040.X) : |T.tow738040.w907786 F.pt.1 - T.tow738040.w907786 G.pt.1| ≤ dist F G := by
  have h := (w919496.w318761 F.pt G.pt).trans (v887503.w836243 F G)
  rwa [w548129, Real.sqrt_one, one_mul] at h

theorem w018650 {S : T.Sub Unit} (hS : T.v229830 S) (F G : T.tow738040.X) :
    |T.w605439 S F.pt.1 - T.w605439 S G.pt.1| ≤ dist F G := by
  have h₁ := w674723 hS F.pt.2 G.pt.2
  have h₂ := w674723 hS G.pt.2 F.pt.2
  have h₃ := w075919 F G
  have h₄ := w075919 G F
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h₁ h₂
  rw [dist_comm] at h₄
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem w389573 {n : T.Sub Unit} (hn : n ∈ T.L Unit) : T.w605439 T.o n = T.tow738040.w907786 n := by
  simpa [w972527] using w034898 (ι := Unit) hn

theorem w664154 {φ : ℝ} (hφ : 0 ≤ φ) : T.v992012 T.o φ :=
  ⟨T.w181628 φ hφ _ w323218, (w033000 w323218).ge.trans (w884251 (neg_nonpos.2 hφ) w323218)⟩

theorem w116615 {S : T.Sub Unit} (hS : T.v229830 S) {φ M : ℝ} (h : φ ≤ M) :
    T.w857491 (-M) S ⊓ T.w857491 (-φ) T.o = T.w857491 (-φ) S := by
  have pure := hS.2.2 (M - φ) (sub_nonneg.2 h)
  rw [w972527] at pure
  rw [show -φ = -M + (M - φ) by ring, w571527 _ _ w323218, w571527 _ _ hS.1,
    ← w328765 _ hS.1 (T.w647272 _ _ w323218), pure]

private theorem w113324 {S G n : T.Sub Unit} {φ M : ℝ} (hS : T.v229830 S) (hG : G ∈ T.L Unit) (hn : n ∈ T.L Unit)
    (hb : T.v992012 n φ) (hM : φ ≤ M) (low : T.w857491 (-φ) S ≤ G) (high : G ≤ T.w857491 (-M) S ⊔ T.w857491 φ T.o) :
    T.tow738040.w907786 (n ⊓ G) = T.w605439 S n + (T.tow738040.w907786 (G ⊓ T.w857491 φ T.o) - T.tow738040.w907786 (T.w857491 φ T.o) +
      T.tow738040.w907786 (T.w857491 (-φ) S ⊔ T.w857491 φ T.o) - φ * T.v857391 S) := by
  have hE : T.w857491 φ T.o ∈ T.L Unit := w366062 φ w847797
  have hW : T.w857491 (-φ) S ⊔ T.w857491 φ T.o ∈ T.L Unit := by
    simpa only [w972527] using T.w830435 φ _ (T.w647272 (-φ) S hS.1)
  have meet : n ⊓ G ⊔ T.w857491 φ T.o = n ⊓ (T.w857491 (-φ) S ⊔ T.w857491 φ T.o) := by
    rw [inf_sup_assoc_of_le _ hb.1]
    refine le_antisymm (le_inf inf_le_left ?_) (inf_le_inf_left n (sup_le_sup_right low _))
    calc n ⊓ (G ⊔ T.w857491 φ T.o) ≤ T.w857491 (-φ) T.o ⊓ (T.w857491 (-M) S ⊔ T.w857491 φ T.o) :=
          inf_le_inf hb.2 (sup_le high le_sup_right)
      _ = T.w857491 (-φ) S ⊔ T.w857491 φ T.o := by
          rw [← inf_sup_assoc_of_le _ (hb.1.trans hb.2), inf_comm, w116615 hS hM]
  have h₁ := w303674 ((T.L Unit).inf_mem hn hG) hE
  have h₂ := w303674 hn hW
  have h₃ := (w388845 hS hn φ).2
  rw [← w519197 hS hn hb.2, w972527] at h₃
  rw [meet, inf_right_comm, inf_eq_right.2 hb.1, inf_comm _ G] at h₁
  rw [← sup_assoc, sup_right_comm, sup_eq_left.2 hb.1] at h₂
  linarith

variable {𝔏 : Type} [w694147 𝔏] {P : T.w286355 𝔏} {s : ℝ → 𝔏} {G n : T.Sub Unit}

theorem w945424.w676577 (h : P.w945424 s G) (hs : w181190 s) (hn : n ∈ T.L Unit) {φ : ℝ} (hφ : 0 ≤ φ)
    (hb : T.v992012 n φ) (e : s (-φ) = s φ) :
    T.tow738040.w907786 (n ⊓ G) - T.tow738040.w907786 (T.o ⊓ G) = T.w605439 (P.w199037 (s φ)) n := by
  obtain ⟨R, hR, -, top⟩ := hs.w447613
  have high : G ≤ T.w857491 (-(R + φ)) (P.w199037 (s φ)) ⊔ T.w857491 φ T.o := h.w741303 fun β => by
    rcases le_total β (-φ) with h₁ | h₁
    · exact (((w369498 _ (P.w479518 _) w323218).2 (P.w347604 _)).trans
        (w884251 (by linarith) w323218)).trans le_sup_right
    rcases le_total β R with h₂ | h₂
    · exact (((w369498 _ (P.w479518 _) (P.w479518 _)).2 (P.w199037.monotone (e ▸ hs.anti h₁))).trans
        (w884251 (by linarith) (P.w479518 _))).trans le_sup_left
    · rw [top β h₂, P.w422231, w831405]
      exact bot_le
  have hM : φ ≤ R + φ := le_add_of_nonneg_left hR
  rw [w113324 (P.pure _) (h.w863430 hs) hn hb hM (h.le φ) high,
    w113324 (P.pure _) (h.w863430 hs) w847797 (w664154 hφ) hM (h.le φ) high, w362334 (P.pure _)]
  ring

variable (P) in
def w941489 (y : w560912 𝔏) (n : T.Sub Unit) (β : ℝ) : ℝ :=
  T.w605439 (P.w199037 (y.step β)) n - if β < 0 then T.tow738040.w907786 n else 0

theorem w344259 {y : w560912 𝔏} (hn : n ∈ T.L Unit) {β : ℝ} (h : β < 0 ∧ y.step β = ⊤ ∨ 0 ≤ β ∧ y.step β = ⊥) :
    P.w941489 y n β = 0 := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [w941489, h₂, P.w557385, w389573 hn, ite_eq_left h₁, sub_self]
  · rw [w941489, h₂, P.w422231, w753899 hn, ite_eq_right h₁.not_gt, sub_self]

private def w965619 (F : T.tow738040.X) (n : T.Sub Unit) (ξ : ℝ≥0) (a : ℝ) : ℝ :=
  T.tow738040.w907786 (n ⊓ T.w857491 (ξ * a) F.pt.1) - T.tow738040.w907786 (T.o ⊓ T.w857491 (ξ * a) F.pt.1) -
    if a < 0 then T.tow738040.w907786 n else 0

private theorem w877352 (F H : T.tow738040.X) {ξ : ℝ≥0} (hξ : 0 < ξ) :
    (dist v887503.o F ^ 2 - dist H F ^ 2) / (2 * ξ) = ∫ a, w965619 F H.pt.1 ξ a := by
  have w474137 : (0 : ℝ) < ξ := hξ
  have comp := Measure.integral_comp_mul_left (fun β => val (H.pt ⊓ w529494.shift β F.pt) -
    val ((v887503.o : T.tow738040.X).pt ⊓ w529494.shift β F.pt) -
      if 0 < β then val H.pt - val (v887503.o : T.tow738040.X).pt else 0) (-ξ)
  rw [← v887503.w676761, inv_neg, abs_neg, abs_of_pos (inv_pos.2 w474137), smul_eq_mul] at comp
  rw [dist_comm _ F, dist_comm _ F, ← div_div, div_eq_inv_mul, ← comp]
  refine integral_congr_ae (.of_forall fun a => ?_)
  have sign : 0 < -(ξ : ℝ) * a ↔ a < 0 := by
    rw [neg_mul, neg_pos]
    exact ⟨fun h => neg_of_mul_neg_right h w474137.le, mul_neg_of_pos_of_neg w474137⟩
  have base : val (v887503.o : T.tow738040.X).pt = 0 := w529494.w823633
  have shift : T.w857491 (ξ * a) F.pt.1 = (w529494.shift (-ξ * a) F.pt).1 := by rw [w380054, neg_mul, neg_neg]
  simp only [w965619, sign, base, sub_zero, shift, ← w848476]
  rfl

private theorem w977219 (F : T.tow738040.X) (hn : n ∈ T.L Unit) (ξ : ℝ≥0) :
    Measurable (w965619 F n ξ) := by
  have anti : ∀ m ∈ T.L Unit, Antitone fun a : ℝ => T.tow738040.w907786 (m ⊓ T.w857491 (ξ * a) F.pt.1) := fun m hm a b h =>
    w600942 ((T.L Unit).inf_mem hm (w366062 _ F.pt.2)) ((T.L Unit).inf_mem hm (w366062 _ F.pt.2))
      (inf_le_inf_left m (w884251 (mul_le_mul_of_nonneg_left h ξ.coe_nonneg) (T.w455080 _ F.pt.2)))
  exact ((anti n hn).measurable.sub (anti _ w847797).measurable).sub
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

private theorem w895315 (F H : T.tow738040.X) (ξ : ℝ≥0) (a : ℝ) :
    |w965619 F H.pt.1 ξ a| ≤ 2 * dist H v887503.o := by
  have h₁ := (w919496.w318761 _ _).trans ((w919496.w899867 H.pt (v887503.o : T.tow738040.X).pt
    ⟨_, w366062 (ξ * a) F.pt.2⟩).trans (v887503.w836243 H v887503.o))
  have h₂ := w962672 H v887503.o
  rw [w548129, Real.sqrt_one, one_mul] at h₁
  rw [show T.tow738040.w907786 (v887503.o : T.tow738040.X).pt.1 = 0 from T.tow738040.w464316 Unit, sub_zero] at h₂
  have h₃ : |if a < 0 then T.tow738040.w907786 H.pt.1 else 0| ≤ dist H v887503.o := by
    split_ifs
    exacts [h₂, by simp]
  rw [w965619, ← w848476, two_mul]
  exact (abs_sub _ _).trans (add_le_add h₁ h₃)

variable {y : w560912 𝔏} {F : T.tow738040.X} {ξ : ℝ≥0} {φ : ℝ}

private theorem w773665 (hy : (range y.step).Finite) (h : P.w945424 (ξ • y).step F.pt.1) (hξ : 0 < ξ)
    (hn : n ∈ T.L Unit) (hφ : 0 ≤ φ) (hb : T.v992012 n φ) {a : ℝ} (e₁ : y.step (a - φ / ξ) = y.step a)
    (e₂ : y.step (a + φ / ξ) = y.step a) : w965619 F n ξ a = P.w941489 y n a := by
  have w474137 : (ξ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hξ.ne'
  have hs := w408578 (w534226 hy ξ)
  have step : ∀ c, (ξ • y).step (c - -(ξ * a)) = y.step (a + c / ξ) := fun c => by
    rw [w927538 hξ.ne']
    congr 1
    field_simp
    ring
  have := (h.w857491 hs (-(ξ * a))).w676577 (hs.v121055 _) hn hφ hb (by rw [step, step, e₂, neg_div, ← sub_eq_add_neg, e₁])
  rw [neg_neg, step, e₂] at this
  rw [w965619, this, w941489]

variable {γ : ℝ≥0 → T.tow738040.X} {c : ℝ}

private theorem w060514 (hy : (range y.step).Finite) (h : ∀ ξ, P.w945424 (ξ • y).step (γ ξ).pt.1)
    (h₀ : γ 0 = v887503.o) (H : T.tow738040.X) (hφ : 0 ≤ φ) (hb : T.v992012 H.pt.1 φ) :
    w427330 γ H = ∫ β, P.w941489 y H.pt.1 β := by
  obtain ⟨R, hR, low, high⟩ := (w408578 hy).w447613
  have small : Tendsto (fun ξ : ℝ≥0 => φ / ξ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id)
  refine w098658 (Tendsto.congr' ?_ (tendsto_integral_filter_of_dominated_convergence
    (F := fun ξ => w965619 (γ ξ) H.pt.1 ξ) ((Icc (-(R + φ)) (R + φ)).indicator fun _ => 2 * dist H v887503.o)
    (.of_forall fun ξ => (w977219 _ H.pt.2 ξ).aestronglyMeasurable) ?_
    ((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc) ?_))
  · filter_upwards [eventually_gt_atTop 0] with ξ hξ
    rw [w333742, h₀, w877352 _ _ hξ]
  · filter_upwards [eventually_ge_atTop 1] with ξ hξ
    refine .of_forall fun a => ?_
    by_cases ha : a ∈ Icc (-(R + φ)) (R + φ)
    · rw [indicator_of_mem ha]
      exact w895315 _ _ _ _
    have h₁ : φ / ξ ≤ φ := div_le_self hφ hξ
    have h₂ : 0 ≤ φ / ξ := by positivity
    rw [indicator_of_notMem ha, norm_le_zero_iff]
    rcases not_and_or.1 ha with ha | ha <;> rw [not_le] at ha
    · rw [w773665 hy (h ξ) (one_pos.trans_le hξ) H.pt.2 hφ hb (by rw [low, low] <;> linarith)
        (by rw [low, low] <;> linarith), w344259 H.pt.2 (.inl ⟨by linarith, low a (by linarith)⟩)]
    · rw [w773665 hy (h ξ) (one_pos.trans_le hξ) H.pt.2 hφ hb (by rw [high, high] <;> linarith)
        (by rw [high, high] <;> linarith), w344259 H.pt.2 (.inr ⟨by linarith, high a (by linarith)⟩)]
  · filter_upwards [w841984 hy] with a ha
    have l₁ : Tendsto (fun ξ : ℝ≥0 => a - φ / ξ) atTop (𝓝 a) := by simpa using small.const_sub a
    have l₂ : Tendsto (fun ξ : ℝ≥0 => a + φ / ξ) atTop (𝓝 a) := by simpa using small.const_add a
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [l₁.eventually ha, l₂.eventually ha, eventually_gt_atTop 0] with ξ e₁ e₂ hξ
    exact (w773665 hy (h ξ) hξ H.pt.2 hφ hb e₁ e₂).symm

theorem w845940 (hy : (range y.step).Finite) (hn : n ∈ T.L Unit) : Integrable (P.w941489 y n) := by
  have int := w517048 hy (fun S => T.w605439 (P.w199037 S) n - val S * T.tow738040.w907786 n)
    (by rw [P.w422231, w753899 hn, w694147.val_bot, zero_mul, sub_self])
    (by rw [P.w557385, w389573 hn, ← v296260, P.w136977, one_mul, sub_self])
  refine (int.add ((w408578 hy).w306626.mul_const (T.tow738040.w907786 n))).congr (.of_forall fun β => ?_)
  simp only [Pi.add_apply, w499190, w941489, P.w136977]
  split_ifs <;> ring

private theorem w802524 (hy : (range y.step).Finite) :
    Continuous fun H : T.tow738040.X => ∫ β, P.w941489 y H.pt.1 β := by
  obtain ⟨R, hR, low, high⟩ := (w408578 hy).w447613
  refine (LipschitzWith.of_dist_le' (K := 2 * R * 2) fun H H' => ?_).continuous
  rw [dist_eq_norm, ← integral_sub (w845940 hy H.pt.2) (w845940 hy H'.pt.2)]
  refine (norm_integral_le_of_norm_le (g := (Icc (-R) R).indicator fun _ => 2 * dist H H')
    ((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc)
    (.of_forall fun β => ?_)).trans_eq ?_
  · by_cases hβ : β ∈ Icc (-R) R
    · have h₁ := abs_le.1 (w018650 (P.pure (y.step β)) H H')
      have h₂ := abs_le.1 (w962672 H H')
      rw [indicator_of_mem hβ, w941489, w941489, Real.norm_eq_abs, abs_le]
      split_ifs <;> constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, dist_nonneg (x := H) (y := H')]
    · have off : β < 0 ∧ y.step β = ⊤ ∨ 0 ≤ β ∧ y.step β = ⊥ := by
        rcases not_and_or.1 hβ with h | h <;> rw [not_le] at h
        exacts [.inl ⟨by linarith, low β h.le⟩, .inr ⟨by linarith, high β h.le⟩]
      rw [indicator_of_notMem hβ, w344259 H.pt.2 off, w344259 H'.pt.2 off, sub_self, norm_zero]
  · rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    ring

theorem w725332 (hy : (range y.step).Finite) (h : ∀ ξ, P.w945424 (ξ • y).step (γ ξ).pt.1)
    (w617739 : w375085 γ c) (h₀ : γ 0 = v887503.o) (H : T.tow738040.X) : w427330 γ H = ∫ β, P.w941489 y H.pt.1 β := by
  obtain ⟨tr, e, lim, -⟩ := w921459 H
  refine tendsto_nhds_unique ((w617739.w139259.tendsto H).comp lim)
    ((((w802524 hy).tendsto H).comp lim).congr fun φ => ?_)
  have hb := w664154 (T := T) (Nat.cast_nonneg φ)
  refine (w060514 hy h h₀ (tr φ) (Nat.cast_nonneg φ) ?_).symm
  rw [e]
  exact ⟨le_sup_right, sup_le inf_le_right (hb.1.trans hb.2)⟩

end w286355
end v556251
end w357961
