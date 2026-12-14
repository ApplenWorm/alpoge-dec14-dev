module
public import P.M81603

@[expose] public section

open MeasureTheory Set
noncomputable section
namespace w357961.w889567

structure v515806 (E : ℝ) (e : ℝ → ℝ) : Prop where
  anti : Antitone e
  left : ∀ t, ∃ ε > 0, ∀ s ∈ Ioc (t - ε) t, e s = e t
  low : ∃ a, ∀ t ≤ a, e t = E
  high : ∃ b, ∀ t, b ≤ t → e t = 0

def w994507 (e : ℝ → ℝ) (h : ℝ) : ℝ := sSup {t | h ≤ e t}

theorem w078757 {e : ℝ → ℝ} {h a : ℝ} (ha : ∀ t, h ≤ e t ↔ t ≤ a) : w994507 e h = a := by
  rw [w994507, show {t | h ≤ e t} = Iic a from Set.ext ha, csSup_Iic]

namespace v515806
variable {E F G : ℝ} {e e' f f' g g' : ℝ → ℝ}

theorem le (p : v515806 E e) (t : ℝ) : e t ≤ E :=
  p.low.elim fun a ha => (p.anti (min_le_left t a)).trans_eq (ha _ (min_le_right t a))

theorem v479103 (p : v515806 E e) (t : ℝ) : 0 ≤ e t :=
  p.high.elim fun b hb => (hb _ (le_max_right t b)).symm.le.trans (p.anti (le_max_left t b))

theorem w780473 (p : v515806 E e) : 0 ≤ E :=
  p.low.elim fun a ha => (p.v479103 a).trans_eq (ha a le_rfl)

theorem w999018 (p : v515806 E e) {h : ℝ} (hh : h ∈ Ioc 0 E) (t : ℝ) : t ≤ w994507 e h ↔ h ≤ e t := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := And.intro p.low p.high
  have ne : {s | h ≤ e s}.Nonempty := ⟨a, hh.2.trans_eq (ha a le_rfl).symm⟩
  have bdd : BddAbove {s | h ≤ e s} :=
    ⟨b, fun s (hs : h ≤ e s) => not_lt.1 fun hbs => by linarith [hb s hbs.le, hh.1]⟩
  have mem : h ≤ e (w994507 e h) := by
    obtain ⟨ε, hε, hc⟩ := p.left (w994507 e h)
    obtain ⟨s, hs, lt⟩ := exists_lt_of_lt_csSup ne (sub_lt_self (w994507 e h) hε)
    exact (hc s ⟨lt, le_csSup bdd hs⟩) ▸ hs
  exact ⟨fun ht => mem.trans (p.anti ht), fun ht => le_csSup bdd ht⟩

theorem w336318 (p : v515806 E e) : AntitoneOn (w994507 e) (Ioc 0 E) := fun _ hh _ hh' le =>
  (p.w999018 hh _).2 (le.trans ((p.w999018 hh' _).1 le_rfl))

theorem w030641 (p : v515806 E e) : AEMeasurable (w994507 e) (volume.restrict (Ioc 0 E)) :=
  aemeasurable_restrict_of_antitoneOn measurableSet_Ioc p.w336318

theorem v983619 (p : v515806 E e) : ∃ C, ∀ h ∈ Ioc 0 E, |w994507 e h| ≤ C := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := And.intro p.low p.high
  refine ⟨max |a| |b|, fun h hh => abs_le.2 ⟨?_, ?_⟩⟩
  · linarith [(p.w999018 hh a).2 (hh.2.trans_eq (ha a le_rfl).symm), neg_abs_le a, le_max_left |a| |b|]
  · have : w994507 e h < b := not_le.1 fun hbq => by linarith [hb _ hbq, hh.1, (p.w999018 hh _).1 le_rfl]
    linarith [le_abs_self b, le_max_right |a| |b|]

theorem w052369 (p : v515806 E e) (p' : v515806 E e') :
    IntegrableOn (fun h => w994507 e h * w994507 e' h) (Ioc 0 E) := by
  obtain ⟨⟨C, hC⟩, ⟨C', hC'⟩⟩ := And.intro p.v983619 p'.v983619
  refine Integrable.of_bound (p.w030641.mul p'.w030641).aestronglyMeasurable (C * C')
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun h hh => ?_))
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hC h hh) (hC' h hh) (abs_nonneg _) ((abs_nonneg _).trans (hC h hh))

theorem w277577 (p : v515806 E e) (p' : v515806 E e') :
    IntervalIntegrable (fun h => w994507 e h * w994507 e' h) volume 0 E :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le p.w780473).2 (p.w052369 p')

def v008408 (E : ℝ) (e e' : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc 0 E)).map fun h => (w994507 e h, w994507 e' h)

instance : IsFiniteMeasure (v008408 E e e') := by unfold v008408; infer_instance
private theorem w799964 (p : v515806 E e) (p' : v515806 E e') :
    AEMeasurable (fun h => (w994507 e h, w994507 e' h)) (volume.restrict (Ioc 0 E)) :=
  p.w030641.prodMk p'.w030641

theorem w761188 (p : v515806 E e) (p' : v515806 E e') (s t : ℝ) :
    (v008408 E e e').real (Ici s ×ˢ Ici t) = min (e s) (e' t) := by
  have w181343 : (fun h => (w994507 e h, w994507 e' h)) ⁻¹' (Ici s ×ˢ Ici t) ∩ Ioc 0 E = Ioc 0 (min (e s) (e' t)) := by
    ext h
    simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Ici, mem_Ioc, le_min_iff]
    exact ⟨fun ⟨⟨hs, ht⟩, h0, hE⟩ =>
        ⟨h0, (p.w999018 ⟨h0, hE⟩ s).1 hs, (p'.w999018 ⟨h0, hE⟩ t).1 ht⟩,
      fun ⟨h0, hs, ht⟩ => have hE := hs.trans (p.le s)
        ⟨⟨(p.w999018 ⟨h0, hE⟩ s).2 hs, (p'.w999018 ⟨h0, hE⟩ t).2 ht⟩, h0, hE⟩⟩
  rw [v008408, measureReal_def, Measure.map_apply_of_aemeasurable (w799964 p p')
    (measurableSet_Ici.prod measurableSet_Ici), Measure.restrict_apply' measurableSet_Ioc, w181343,
    Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (le_min (p.v479103 s) (p'.v479103 t))]

theorem w664658 (p : v515806 E e) (p' : v515806 E e') :
    Integrable (fun z : ℝ × ℝ => z.1 * z.2) (v008408 E e e') :=
  (integrable_map_measure (by fun_prop : Continuous fun z : ℝ × ℝ => z.1 * z.2).aestronglyMeasurable
    (w799964 p p')).2 (p.w052369 p')

theorem w358507 (p : v515806 E e) (p' : v515806 E e') :
    ∫ z, z.1 * z.2 ∂v008408 E e e' = ∫ h in (0 : ℝ)..E, w994507 e h * w994507 e' h := by
  rw [v008408, integral_map (w799964 p p')
    (by fun_prop : Continuous fun z : ℝ × ℝ => z.1 * z.2).aestronglyMeasurable,
    intervalIntegral.integral_of_le p.w780473]

theorem v524633 (w855738 : v515806 E e) (pe' : v515806 E e') (pf : v515806 F f) (pf' : v515806 F f')
    (w605533 : v515806 G g) (w863533 : v515806 G g') (h : ∀ s t, min (g s) (g' t) = min (e s) (e' t) + min (f s) (f' t)) :
    ∫ h in (0 : ℝ)..G, w994507 g h * w994507 g' h =
      (∫ h in (0 : ℝ)..E, w994507 e h * w994507 e' h) + ∫ h in (0 : ℝ)..F, w994507 f h * w994507 f' h := by
  have hl : v008408 G g g' = v008408 E e e' + v008408 F f f' := w560912.w547726 fun s t => by
    rw [measureReal_add_apply, w605533.w761188 w863533, w855738.w761188 pe', pf.w761188 pf', h]
  rw [← w605533.w358507 w863533, ← w855738.w358507 pe', ← pf.w358507 pf', hl,
    integral_add_measure (w855738.w664658 pe') (pf.w664658 pf')]

theorem w355136 (w855738 : v515806 E e) (pf : v515806 F f) (w605533 : v515806 G g) (h : ∀ t, g t = e t + f t) :
    ∫ h in (0 : ℝ)..G, w994507 g h * w994507 g h =
      (∫ h in (0 : ℝ)..E, w994507 e h * w994507 e h) + ∫ h in (0 : ℝ)..F, w994507 f h * w994507 f h :=
  v524633 w855738 w855738 pf pf w605533 w605533 fun s t => by
    rcases le_total s t with st | st
    · rw [min_eq_right (w605533.anti st), min_eq_right (w855738.anti st), min_eq_right (pf.anti st), h]
    · rw [min_eq_left (w605533.anti st), min_eq_left (w855738.anti st), min_eq_left (pf.anti st), h]

theorem w155085 (p : v515806 E e) (h : ∫ h in (0 : ℝ)..E, w994507 e h * w994507 e h = 0) :
    (∀ t, 0 < t → e t = 0) ∧ ∀ t ≤ 0, e t = E := by
  rw [intervalIntegral.integral_of_le p.w780473,
    integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg _) (p.w052369 p)] at h
  have h := (ae_restrict_iff' measurableSet_Ioc).1 h
  have key : ∀ c d, 0 ≤ c → c < d → d ≤ E → ∃ x ∈ Ioc c d, w994507 e x = 0 := fun c d hc hcd hd => by
    by_contra! w713276
    refine (ENNReal.ofReal_pos.2 (sub_pos.2 hcd)).ne' ((Real.volume_Ioc (a := c) (b := d)).symm.trans <|
      measure_mono_null (fun x hx => ?_) (ae_iff.1 h))
    simp only [mem_ofPred_eq, Pi.zero_apply, mul_self_eq_zero, not_imp]
    exact ⟨⟨hc.trans_lt hx.1, hx.2.trans hd⟩, w713276 x hx⟩
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · by_contra w713276
    obtain ⟨x, hx, hq⟩ := key 0 (e t) le_rfl ((p.v479103 t).lt_of_ne' w713276) (p.le t)
    linarith [(p.w999018 ⟨hx.1, hx.2.trans (p.le t)⟩ t).2 hx.2]
  · by_contra w713276
    obtain ⟨x, hx, hq⟩ := key (e t) E (p.v479103 t) ((p.le t).lt_of_ne w713276) le_rfl
    linarith [not_le.1 ((p.w999018 ⟨(p.v479103 t).trans_lt hx.1, hx.2⟩ t).not.2 (not_le.2 hx.1))]

theorem w451501 (p : v515806 E e) (p' : v515806 E e') (c : ℝ) :
    ∫ h in (0 : ℝ)..E, (c * w994507 e h - w994507 e' h) ^ 2 = c ^ 2 * (∫ h in (0 : ℝ)..E, w994507 e h * w994507 e h) +
      (∫ h in (0 : ℝ)..E, w994507 e' h * w994507 e' h) - 2 * c * ∫ h in (0 : ℝ)..E, w994507 e h * w994507 e' h := by
  have hq : (fun h => (c * w994507 e h - w994507 e' h) ^ 2) = fun h =>
      c ^ 2 * (w994507 e h * w994507 e h) + w994507 e' h * w994507 e' h - 2 * c * (w994507 e h * w994507 e' h) := by
    funext h
    ring
  have w674330 := (p.w277577 p).const_mul (c ^ 2)
  rw [hq, intervalIntegral.integral_sub (w674330.add (p'.w277577 p'))
    ((p.w277577 p').const_mul _), intervalIntegral.integral_add w674330 (p'.w277577 p'),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

theorem w229454 (p : v515806 E e) (p' : v515806 E e') :
    (∫ h in (0 : ℝ)..E, w994507 e h * w994507 e' h) ^ 2 ≤
      (∫ h in (0 : ℝ)..E, w994507 e h * w994507 e h) * ∫ h in (0 : ℝ)..E, w994507 e' h * w994507 e' h := by
  have hd := discrim_le_zero (K := ℝ) (a := ∫ h in (0 : ℝ)..E, w994507 e h * w994507 e h)
    (b := -2 * ∫ h in (0 : ℝ)..E, w994507 e h * w994507 e' h) (c := ∫ h in (0 : ℝ)..E, w994507 e' h * w994507 e' h)
    fun c => by
      have := intervalIntegral.integral_nonneg (μ := volume) p.w780473
        fun h _ => sq_nonneg (c * w994507 e h - w994507 e' h)
      rw [p.w451501 p' c] at this
      nlinarith [this]
  rw [discrim] at hd
  nlinarith [hd]

end v515806
end w357961.w889567
