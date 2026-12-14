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
  T.tow738040.w384816 ⟨A, hA⟩ ⟨B, hB⟩

theorem w962672 (F G : T.tow738040.X) : |T.tow738040.w907786 F.pt.1 - T.tow738040.w907786 G.pt.1| ≤ dist F G := by
  have h := (w919496.w318761 F.pt G.pt).trans (v887503.w836243 F G)
  rwa [w548129, Real.sqrt_one, one_mul] at h

theorem w018650 {S : T.Sub Unit} (hS : T.v229830 S) (F G : T.tow738040.X) :
    |T.w605439 S F.pt.1 - T.w605439 S G.pt.1| ≤ dist F G := by
  have h₁ := T.w674723 hS F.pt.2 G.pt.2
  have h₂ := T.w674723 hS G.pt.2 F.pt.2
  have d₁ := T.w075919 F G
  have d₂ := T.w075919 G F
  rw [dist_comm] at d₂
  simp only [Fintype.card_unit, Nat.cast_one, one_mul] at h₁ h₂
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem w389573 {n : T.Sub Unit} (hn : n ∈ T.L Unit) : T.w605439 T.o n = T.tow738040.w907786 n := by
  simpa [w972527] using T.w034898 (ι := Unit) hn

theorem w664154 {φ : ℝ} (hφ : 0 ≤ φ) : T.v992012 T.o φ := by
  refine ⟨T.w181628 φ hφ _ w323218, ?_⟩
  have h := T.w181628 φ hφ _ (T.w647272 (-φ) _ w323218)
  have e := w798218 (T := T) w323218 (-φ)
  rw [neg_neg] at e
  rwa [e] at h

theorem w116615 {S : T.Sub Unit} (hS : T.v229830 S) {φ M : ℝ} (h : φ ≤ M) :
    T.w857491 (-M) S ⊓ T.w857491 (-φ) T.o = T.w857491 (-φ) S := by
  have e := hS.2.2 (M - φ) (sub_nonneg.2 h)
  rw [w972527] at e
  have e' := congrArg (T.w857491 (-M)) e
  rwa [w328765 _ hS.1 (T.w647272 _ _ w323218), ← w571527 _ _ w323218, ← w571527 _ _ hS.1,
    show -M + (M - φ) = -φ by ring] at e'

private theorem w113324 {S G n : T.Sub Unit} {φ M : ℝ} (hS : T.v229830 S) (hG : G ∈ T.L Unit)
    (hn : n ∈ T.L Unit) (hb : T.v992012 n φ) (hM : φ ≤ M) (low : T.w857491 (-φ) S ≤ G)
    (high : G ≤ T.w857491 (-M) S ⊔ T.w857491 φ T.o) :
    T.tow738040.w907786 (n ⊓ G) = T.w605439 S n + (T.tow738040.w907786 (T.w857491 (-φ) S ⊔ G ⊓ T.w857491 φ T.o) - φ * T.v857391 S) := by
  obtain ⟨hL, hidx⟩ := T.w388845 hS hn φ
  have hb' := T.w519197 hS hn hb.2
  rw [w972527] at hL hidx hb'
  have hD : n ⊓ T.w857491 (-M) S ≤ T.w857491 (-φ) S :=
    (inf_le_inf_right _ hb.2).trans (by rw [inf_comm, w116615 hS hM])
  have key : (n ⊔ T.w857491 (-φ) S) ⊓ G = T.w857491 (-φ) S ⊔ G ⊓ T.w857491 φ T.o := by
    refine le_antisymm ?_ (sup_le (le_inf le_sup_right low)
      (le_inf (inf_le_right.trans (hb.1.trans le_sup_left)) inf_le_left))
    rw [sup_comm, sup_inf_assoc_of_le n low]
    refine sup_le le_sup_left ?_
    have h₁ : n ⊓ G ≤ T.w857491 (-φ) S ⊔ T.w857491 φ T.o :=
      (inf_le_inf_left n high).trans (by rw [← inf_sup_assoc_of_le _ hb.1]; exact sup_le_sup_right hD _)
    calc n ⊓ G ≤ (T.w857491 (-φ) S ⊔ T.w857491 φ T.o) ⊓ G := le_inf h₁ inf_le_right
      _ = T.w857491 (-φ) S ⊔ G ⊓ T.w857491 φ T.o := by rw [sup_inf_assoc_of_le _ low, inf_comm]
  have m₁ := w303674 hn hG
  have m₂ := w303674 hL hG
  rw [key, sup_assoc, sup_eq_right.2 low] at m₂
  rw [hb', hidx]
  linarith

variable {𝔏 : Type} [w694147 𝔏] {P : T.w286355 𝔏} {s : ℝ → 𝔏} {G n : T.Sub Unit}

theorem w945424.w676577 (h : P.w945424 s G) (hs : w181190 s) (hn : n ∈ T.L Unit) {φ : ℝ} (hφ : 0 ≤ φ)
    (hb : T.v992012 n φ) (e : s (-φ) = s φ) :
    T.tow738040.w907786 (n ⊓ G) - T.tow738040.w907786 (T.o ⊓ G) = T.w605439 (P.w199037 (s φ)) n := by
  obtain ⟨R, hR, -, hi⟩ := hs.w447613
  have hS := P.pure (s φ)
  have up : G ≤ T.w857491 (-(φ + R)) (P.w199037 (s φ)) ⊔ T.w857491 φ T.o := h.w741303 fun β => by
    by_cases hβ : β < -φ
    · refine le_sup_of_le_right (((w369498 _ (P.w479518 _) w323218).2 (P.w347604 _)).trans ?_)
      exact w884251 (by linarith) w323218
    have le : P.w199037 (s β) ≤ P.w199037 (s φ) := P.w199037.monotone (e ▸ hs.anti (not_lt.1 hβ))
    by_cases hβ' : β ≤ φ + R
    · exact le_sup_of_le_left (((w369498 _ (P.w479518 _) hS.1).2 le).trans (w884251 (by linarith) hS.1))
    · rw [hi β (by linarith), P.w422231, w831405]
      exact bot_le
  have e₁ := w113324 hS (h.w863430 hs) hn hb (by linarith) (h.le φ) up
  have e₂ := w113324 hS (h.w863430 hs) w847797 (w664154 hφ) (by linarith) (h.le φ) up
  rw [T.w362334 hS] at e₂
  linarith

variable (P) in
def w941489 (y : w560912 𝔏) (n : T.Sub Unit) (β : ℝ) : ℝ :=
  T.w605439 (P.w199037 (y.step β)) n - if β < 0 then T.tow738040.w907786 n else 0

theorem w344259 {y : w560912 𝔏} (hn : n ∈ T.L Unit) {β : ℝ} (h : β < 0 ∧ y.step β = ⊤ ∨ 0 ≤ β ∧ y.step β = ⊥) :
    P.w941489 y n β = 0 := by
  rcases h with ⟨hβ, e⟩ | ⟨hβ, e⟩
  · rw [w941489, e, P.w557385, w389573 hn, ite_eq_left hβ, sub_self]
  · rw [w941489, e, P.w422231, T.w753899 hn, ite_eq_right (not_lt.2 hβ), sub_self]

variable {y : w560912 𝔏} {F : T.tow738040.X} {ξ : ℝ≥0} {φ : ℝ}

variable {γ : ℝ≥0 → T.tow738040.X} {c : ℝ}

private theorem w381808 (hy : (range y.step).Finite) (g : 𝔏 → ℝ) : Measurable fun β => g (y.step β) := by
  have e : (fun β => g (y.step β)) = fun β => ∑ v ∈ hy.toFinset, (y.step ⁻¹' {v}).indicator (fun _ => g v) β := by
    funext β
    rw [Finset.sum_eq_single (y.step β) (fun v _ w573381 => indicator_of_notMem (fun h => w573381 h.symm) _)
      (fun h => absurd (hy.mem_toFinset.2 (mem_range_self β)) h),
      indicator_of_mem (show β ∈ y.step ⁻¹' {y.step β} from rfl)]
  rw [e]
  refine Finset.measurable_sum _ fun v _ => measurable_const.indicator (Set.OrdConnected.measurableSet ⟨?_⟩)
  intro a (ha : y.step a = v) b (hb : y.step b = v) c hc
  exact le_antisymm ((y.anti hc.1).trans_eq ha) (hb.symm.trans_le (y.anti hc.2))

theorem w845940 (hy : (range y.step).Finite) (hn : n ∈ T.L Unit) : Integrable (P.w941489 y n) := by
  obtain ⟨R, hR, lo, hi⟩ := (w408578 hy).w447613
  have w766448 : Measurable (P.w941489 y n) := (w381808 hy fun v => T.w605439 (P.w199037 v) n).sub
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  have w236842 : ∀ β, ‖P.w941489 y n β‖ ≤ ∑ v ∈ hy.toFinset, |T.w605439 (P.w199037 v) n| + |T.tow738040.w907786 n| := fun β => by
    have h₁ := Finset.single_le_sum (f := fun v => |T.w605439 (P.w199037 v) n|) (fun _ _ => abs_nonneg _)
      (hy.mem_toFinset.2 (mem_range_self β))
    have h₂ : |(if β < 0 then T.tow738040.w907786 n else 0)| ≤ |T.tow738040.w907786 n| := by
      split_ifs <;> simp
    exact (abs_sub _ _).trans (add_le_add h₁ h₂)
  refine (Measure.integrableOn_of_bounded (s := Icc (-R) R) measure_Icc_lt_top.ne w766448.aestronglyMeasurable
    (Eventually.of_forall w236842)).integrable_of_forall_notMem_eq_zero fun β hβ => ?_
  rcases not_and_or.1 hβ with h | h
  · exact w344259 hn (.inl ⟨by linarith, lo β (by linarith)⟩)
  · exact w344259 hn (.inr ⟨by linarith, hi β (by linarith)⟩)

private def w396367 (F H : T.tow738040.X) (β : ℝ) : ℝ :=
  val (H.pt ⊓ w529494.shift β F.pt) - val ((v887503.o : T.tow738040.X).pt ⊓ w529494.shift β F.pt) -
    if 0 < β then val H.pt - val (v887503.o : T.tow738040.X).pt else 0

private theorem w694015 (F H : T.tow738040.X) : Measurable (w396367 F H) := by
  have m : ∀ A : T.tow738040.X, Measurable fun β => val (A.pt ⊓ w529494.shift β F.pt) := fun A =>
    (show Monotone fun β => val (A.pt ⊓ w529494.shift β F.pt) from
      fun a b h => w919496.w472769 (inf_le_inf_left _ (F.w728060 h))).measurable
  exact ((m H).sub (m _)).sub (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

private theorem w179834 (F H : T.tow738040.X) (β : ℝ) : |w396367 F H β| ≤ 2 * dist H v887503.o := by
  have d := v887503.w836243 H v887503.o
  rw [w548129, Real.sqrt_one, one_mul] at d
  have a₁ := abs_le.1 (((w919496.w318761 _ _).trans (w919496.w899867 _ _ _)).trans d :
    |val (H.pt ⊓ w529494.shift β F.pt) - val ((v887503.o : T.tow738040.X).pt ⊓ w529494.shift β F.pt)| ≤ _)
  have a₂ := abs_le.1 ((w919496.w318761 H.pt (v887503.o : T.tow738040.X).pt).trans d)
  rw [w396367]
  split_ifs <;> exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem w076579 (h₀ : γ 0 = v887503.o) (H : T.tow738040.X) {t : ℝ≥0} (ht : 0 < t) :
    v767560.w333742 γ H t = ∫ a, w396367 (γ t) H (-t * a) := by
  have e : (dist (γ t) v887503.o ^ 2 - dist (γ t) H ^ 2) / 2 = ∫ β, w396367 (γ t) H β :=
    v887503.w676761 (γ t) H v887503.o
  have ht' : (0 : ℝ) < t := ht
  rw [Measure.integral_comp_mul_left (w396367 (γ t) H), ← e, v767560.w333742, h₀, dist_comm v887503.o, dist_comm H,
    smul_eq_mul, abs_inv, abs_neg, abs_of_pos ht']
  field_simp

private theorem w049008 (A F : T.tow738040.X) (r : ℝ) :
    val (A.pt ⊓ w529494.shift r F.pt) = T.tow738040.w907786 (A.pt.1 ⊓ T.w857491 (-r) F.pt.1) := by
  rw [← w380054]
  rfl

private theorem w563924 (hy : (range y.step).Finite) (h : P.w945424 (ξ • y).step F.pt.1) (hξ : 0 < ξ)
    {H : T.tow738040.X} (hφ : 0 ≤ φ) (hb : T.v992012 H.pt.1 φ) {a : ℝ}
    (e₁ : y.step (a - φ / ξ) = y.step a) (e₂ : y.step (a + φ / ξ) = y.step a) :
    w396367 F H (-ξ * a) = P.w941489 y H.pt.1 a := by
  have hs : w181190 (ξ • y).step := w408578 (w534226 hy ξ)
  have w474137 : (0 : ℝ) < ξ := hξ
  have st : ∀ c, (ξ • y).step (c - -(ξ * a)) = y.step (a + c / ξ) := fun c => by
    rw [w927538 hξ.ne' y]
    congr 1
    field_simp
    ring
  have key := (h.w857491 hs (-(ξ * a))).w676577 (hs.v121055 _) H.pt.2 hφ hb
    (by rw [st, st, neg_div, ← sub_eq_add_neg, e₁, e₂])
  rw [st, e₂, neg_neg] at key
  have w573381 : val (v887503.o : T.tow738040.X).pt = 0 := w529494.w823633
  rw [w396367, w941489, w049008, w049008, w848476, w573381, neg_mul, neg_neg, ← key, sub_zero]
  congr 1
  exact if_congr ⟨fun h => by nlinarith, fun h => by nlinarith⟩ rfl rfl

private theorem w060514 (hy : (range y.step).Finite) (h : ∀ ξ, P.w945424 (ξ • y).step (γ ξ).pt.1)
    (h₀ : γ 0 = v887503.o) (H : T.tow738040.X) (hφ : 0 ≤ φ) (hb : T.v992012 H.pt.1 φ) :
    w427330 γ H = ∫ β, P.w941489 y H.pt.1 β := by
  obtain ⟨R, hR, lo, hi⟩ := (w408578 hy).w447613
  refine v767560.w098658 (Tendsto.congr' ?_ (tendsto_integral_filter_of_dominated_convergence
    (F := fun t : ℝ≥0 => fun a => w396367 (γ t) H (-t * a)) ((Icc (-(R + φ)) (R + φ)).indicator fun _ => 2 * dist H v887503.o)
    (.of_forall fun t => ((w694015 (γ t) H).comp (measurable_id.const_mul (-(t : ℝ)))).aestronglyMeasurable) ?_
    ((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc) ?_))
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact (w076579 h₀ H ht).symm
  · filter_upwards [eventually_ge_atTop 1] with t ht
    refine .of_forall fun a => ?_
    have small : φ / t ≤ φ := div_le_self hφ (by exact_mod_cast ht)
    have pos : 0 ≤ φ / t := by positivity
    by_cases ha : a ∈ Icc (-(R + φ)) (R + φ)
    · rw [indicator_of_mem ha, Real.norm_eq_abs]
      exact w179834 _ _ _
    rw [indicator_of_notMem ha]
    rcases not_and_or.1 ha with ha | ha
    · rw [w563924 hy (h t) (by positivity) hφ hb (by rw [lo _ (by linarith), lo a (by linarith)])
        (by rw [lo _ (by linarith), lo a (by linarith)]), w344259 H.pt.2 (.inl ⟨by linarith, lo a (by linarith)⟩),
        norm_zero]
    · rw [w563924 hy (h t) (by positivity) hφ hb (by rw [hi _ (by linarith), hi a (by linarith)])
        (by rw [hi _ (by linarith), hi a (by linarith)]), w344259 H.pt.2 (.inr ⟨by linarith, hi a (by linarith)⟩),
        norm_zero]
  · filter_upwards [w841984 hy] with a ha
    have lim : Tendsto (fun t : ℝ≥0 => φ / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id)
    have l₁ : Tendsto (fun t : ℝ≥0 => a - φ / t) atTop (𝓝 a) := by simpa using tendsto_const_nhds.sub lim
    have l₂ : Tendsto (fun t : ℝ≥0 => a + φ / t) atTop (𝓝 a) := by simpa using tendsto_const_nhds.add lim
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [l₁.eventually ha, l₂.eventually ha, eventually_gt_atTop 0] with t h₁ h₂ ht
    exact (w563924 hy (h t) ht hφ hb h₁ h₂).symm

private theorem w802524 (hy : (range y.step).Finite) :
    Continuous fun H : T.tow738040.X => ∫ β, P.w941489 y H.pt.1 β := by
  obtain ⟨R, hR, lo, hi⟩ := (w408578 hy).w447613
  refine (LipschitzWith.of_dist_le' (K := 4 * R) fun H H' => ?_).continuous
  rw [Real.dist_eq, ← integral_sub (w845940 hy H.pt.2) (w845940 hy H'.pt.2)]
  refine (norm_integral_le_of_norm_le (f := fun β => P.w941489 y H.pt.1 β - P.w941489 y H'.pt.1 β)
    (g := (Icc (-R) R).indicator fun _ => 2 * dist H H')
    ((integrableOn_const (μ := volume) measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc)
    (.of_forall fun β => ?_)).trans_eq ?_
  · by_cases hβ : β ∈ Icc (-R) R
    · rw [indicator_of_mem hβ, Real.norm_eq_abs, w941489, w941489]
      have a₁ := abs_le.1 (w018650 (P.pure (y.step β)) H H')
      have a₂ := abs_le.1 (w962672 H H')
      split_ifs <;> exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [indicator_of_notMem hβ]
    rcases not_and_or.1 hβ with h | h
    · rw [w344259 H.pt.2 (.inl ⟨by linarith, lo β (by linarith)⟩),
        w344259 H'.pt.2 (.inl ⟨by linarith, lo β (by linarith)⟩), sub_zero, norm_zero]
    · rw [w344259 H.pt.2 (.inr ⟨by linarith, hi β (by linarith)⟩),
        w344259 H'.pt.2 (.inr ⟨by linarith, hi β (by linarith)⟩), sub_zero, norm_zero]
  · rw [integral_indicator_const _ measurableSet_Icc, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    ring

theorem w725332 (hy : (range y.step).Finite) (h : ∀ ξ, P.w945424 (ξ • y).step (γ ξ).pt.1)
    (w617739 : w375085 γ c) (h₀ : γ 0 = v887503.o) (H : T.tow738040.X) : w427330 γ H = ∫ β, P.w941489 y H.pt.1 β := by
  obtain ⟨tr, w592256, lim, -⟩ := T.w921459 H
  have w375114 : ∀ k : ℕ, T.v992012 (tr k).pt.1 k := fun k => by
    rw [w592256 k]
    exact ⟨le_sup_right, sup_le inf_le_right (w884251 (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) w323218)⟩
  exact tendsto_nhds_unique (((w617739.w139259.tendsto H).comp lim).congr fun k =>
    w060514 hy h h₀ (tr k) (Nat.cast_nonneg k) (w375114 k)) (((w802524 hy).tendsto H).comp lim)

end w286355
end v556251
end w357961
