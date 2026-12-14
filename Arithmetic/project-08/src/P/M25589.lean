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
  let ⟨a, ha⟩ := p.low
  (p.anti (min_le_left t a)).trans_eq (ha _ (min_le_right t a))

theorem v479103 (p : v515806 E e) (t : ℝ) : 0 ≤ e t :=
  let ⟨b, hb⟩ := p.high
  (hb _ (le_max_right t b)).ge.trans (p.anti (le_max_left t b))

theorem w780473 (p : v515806 E e) : 0 ≤ E := (p.v479103 0).trans (p.le 0)

theorem w999018 (p : v515806 E e) {h : ℝ} (hh : h ∈ Ioc 0 E) (t : ℝ) : t ≤ w994507 e h ↔ h ≤ e t := by
  obtain ⟨a, ha⟩ := p.low
  obtain ⟨b, hb⟩ := p.high
  have bdd : BddAbove {t | h ≤ e t} := ⟨b, fun s hs => le_of_not_gt fun hbs =>
    hh.1.not_ge (le_of_le_of_eq hs (hb s hbs.le))⟩
  have ne : {t | h ≤ e t}.Nonempty := ⟨a, hh.2.trans_eq (ha a le_rfl).symm⟩
  refine ⟨fun ht => ?_, fun ht => le_csSup bdd ht⟩
  obtain ⟨ε, hε, w305471⟩ := p.left (w994507 e h)
  obtain ⟨s, hs, lt⟩ := exists_lt_of_lt_csSup ne (sub_lt_self (w994507 e h) hε)
  exact (le_of_le_of_eq hs (w305471 s ⟨lt, le_csSup bdd hs⟩)).trans (p.anti ht)

theorem w336318 (p : v515806 E e) : AntitoneOn (w994507 e) (Ioc 0 E) := fun _ h₁ _ h₂ le =>
  (p.w999018 h₁ _).2 (le.trans ((p.w999018 h₂ _).1 le_rfl))

theorem w030641 (p : v515806 E e) : AEMeasurable (w994507 e) (volume.restrict (Ioc 0 E)) :=
  aemeasurable_restrict_of_antitoneOn measurableSet_Ioc p.w336318

theorem v983619 (p : v515806 E e) : ∃ C, ∀ h ∈ Ioc 0 E, |w994507 e h| ≤ C := by
  obtain ⟨a, ha⟩ := p.low
  obtain ⟨b, hb⟩ := p.high
  refine ⟨max |a| |b|, fun h hh => abs_le_max_abs_abs ?_ ?_⟩
  · exact (p.w999018 hh a).2 (hh.2.trans_eq (ha a le_rfl).symm)
  · exact le_of_not_ge fun le => hh.1.not_ge (((p.w999018 hh b).1 le).trans_eq (hb b le_rfl))

theorem w052369 (p : v515806 E e) (p' : v515806 E e') :
    IntegrableOn (fun h => w994507 e h * w994507 e' h) (Ioc 0 E) := by
  obtain ⟨C, hC⟩ := p.v983619
  obtain ⟨C', hC'⟩ := p'.v983619
  refine (integrable_const (C * C')).mono' (p.w030641.mul p'.w030641).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun h hh => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hC h hh) (hC' h hh) (abs_nonneg _) ((abs_nonneg _).trans (hC h hh))

theorem w277577 (p : v515806 E e) (p' : v515806 E e') :
    IntervalIntegrable (fun h => w994507 e h * w994507 e' h) volume 0 E :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le p.w780473).2 (p.w052369 p')

def v008408 (E : ℝ) (e e' : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc 0 E)).map fun h => (w994507 e h, w994507 e' h)

instance : IsFiniteMeasure (v008408 E e e') := by unfold v008408; infer_instance

theorem w761188 (p : v515806 E e) (p' : v515806 E e') (s t : ℝ) :
    (v008408 E e e').real (Ici s ×ˢ Ici t) = min (e s) (e' t) := by
  have w098123 : MeasurableSet (Ici s ×ˢ Ici t) := measurableSet_Ici.prod measurableSet_Ici
  have pre : (fun h => (w994507 e h, w994507 e' h)) ⁻¹' (Ici s ×ˢ Ici t) ∩ Ioc 0 E = Ioc 0 (min (e s) (e' t)) := by
    ext h
    simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Ici, mem_Ioc, le_min_iff]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, hh⟩
      exact ⟨hh.1, (p.w999018 hh s).1 h₁, (p'.w999018 hh t).1 h₂⟩
    · rintro ⟨h₀, h₁, h₂⟩
      have hh : h ∈ Ioc 0 E := ⟨h₀, h₁.trans (p.le s)⟩
      exact ⟨⟨(p.w999018 hh s).2 h₁, (p'.w999018 hh t).2 h₂⟩, hh⟩
  rw [measureReal_def, v008408, Measure.map_apply_of_aemeasurable (p.w030641.prodMk p'.w030641) w098123,
    Measure.restrict_apply' measurableSet_Ioc, pre, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal (le_min (p.v479103 s) (p'.v479103 t))]

theorem w664658 (p : v515806 E e) (p' : v515806 E e') :
    Integrable (fun z : ℝ × ℝ => z.1 * z.2) (v008408 E e e') :=
  (integrable_map_measure (by fun_prop) (p.w030641.prodMk p'.w030641)).2 (p.w052369 p')

theorem w358507 (p : v515806 E e) (p' : v515806 E e') :
    ∫ z, z.1 * z.2 ∂v008408 E e e' = ∫ h in (0 : ℝ)..E, w994507 e h * w994507 e' h := by
  rw [v008408, integral_map (p.w030641.prodMk p'.w030641) (by fun_prop),
    intervalIntegral.integral_of_le p.w780473]

theorem v524633 (w855738 : v515806 E e) (pe' : v515806 E e') (pf : v515806 F f) (pf' : v515806 F f')
    (w605533 : v515806 G g) (w863533 : v515806 G g') (h : ∀ s t, min (g s) (g' t) = min (e s) (e' t) + min (f s) (f' t)) :
    ∫ h in (0 : ℝ)..G, w994507 g h * w994507 g' h =
      (∫ h in (0 : ℝ)..E, w994507 e h * w994507 e' h) + ∫ h in (0 : ℝ)..F, w994507 f h * w994507 f' h := by
  have sum : v008408 G g g' = v008408 E e e' + v008408 F f f' := w560912.w547726 fun s t => by
    rw [measureReal_add_apply, w605533.w761188 w863533, w855738.w761188 pe', pf.w761188 pf', h]
  rw [← w605533.w358507 w863533, ← w855738.w358507 pe', ← pf.w358507 pf', sum,
    integral_add_measure (w855738.w664658 pe') (pf.w664658 pf')]

theorem w355136 (w855738 : v515806 E e) (pf : v515806 F f) (w605533 : v515806 G g) (h : ∀ t, g t = e t + f t) :
    ∫ h in (0 : ℝ)..G, w994507 g h * w994507 g h =
      (∫ h in (0 : ℝ)..E, w994507 e h * w994507 e h) + ∫ h in (0 : ℝ)..F, w994507 f h * w994507 f h := by
  refine v524633 w855738 w855738 pf pf w605533 w605533 fun s t => ?_
  rcases le_total s t with st | st
  · rw [min_eq_right (w605533.anti st), min_eq_right (w855738.anti st), min_eq_right (pf.anti st), h]
  · rw [min_eq_left (w605533.anti st), min_eq_left (w855738.anti st), min_eq_left (pf.anti st), h]

theorem w155085 (p : v515806 E e) (h : ∫ h in (0 : ℝ)..E, w994507 e h * w994507 e h = 0) :
    (∀ t, 0 < t → e t = 0) ∧ ∀ t ≤ 0, e t = E := by
  rw [intervalIntegral.integral_of_le p.w780473, setIntegral_eq_zero_iff_of_nonneg_ae
    (.of_forall fun _ => mul_self_nonneg _) (p.w052369 p)] at h
  have null : ∀ a b, 0 ≤ a → b ≤ E → (∀ r ∈ Ioc a b, w994507 e r ≠ 0) → b ≤ a := fun a b ha hb ne => by
    have : volume (Ioc a b) = 0 := by
      refine measure_mono_null (fun r hr => ?_) ((ae_restrict_iff' measurableSet_Ioc).1 h)
      exact fun zero => ne r hr (mul_self_eq_zero.1 (zero ⟨ha.trans_lt hr.1, hr.2.trans hb⟩))
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at this
    linarith
  refine ⟨fun t ht => le_antisymm (null 0 _ le_rfl (p.le t) fun r hr => ?_) (p.v479103 t), fun t ht => ?_⟩
  · exact (ht.trans_le ((p.w999018 ⟨hr.1, hr.2.trans (p.le t)⟩ t).2 hr.2)).ne'
  · obtain ⟨ε, hε, w305471⟩ := p.left t
    rw [← w305471 (t - ε / 2) ⟨by linarith, by linarith⟩]
    refine le_antisymm (p.le _) (null _ _ (p.v479103 _) le_rfl fun r hr zero => hr.1.not_ge ?_)
    exact (p.w999018 ⟨(p.v479103 _).trans_lt hr.1, hr.2⟩ _).1 (by rw [zero]; linarith)

theorem w451501 (p : v515806 E e) (p' : v515806 E e') (c : ℝ) :
    ∫ h in (0 : ℝ)..E, (c * w994507 e h - w994507 e' h) ^ 2 = c ^ 2 * (∫ h in (0 : ℝ)..E, w994507 e h * w994507 e h) +
      (∫ h in (0 : ℝ)..E, w994507 e' h * w994507 e' h) - 2 * c * ∫ h in (0 : ℝ)..E, w994507 e h * w994507 e' h := by
  have i₁ := (p.w277577 p).const_mul (c ^ 2)
  have i₂ := p'.w277577 p'
  have i₃ := (p.w277577 p').const_mul (2 * c)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add i₁ i₂, ← intervalIntegral.integral_sub (i₁.add i₂) i₃]
  exact intervalIntegral.integral_congr fun h _ => by ring

theorem w229454 (p : v515806 E e) (p' : v515806 E e') :
    (∫ h in (0 : ℝ)..E, w994507 e h * w994507 e' h) ^ 2 ≤
      (∫ h in (0 : ℝ)..E, w994507 e h * w994507 e h) * ∫ h in (0 : ℝ)..E, w994507 e' h * w994507 e' h := by
  have := discrim_le_zero (a := ∫ h in (0 : ℝ)..E, w994507 e h * w994507 e h)
    (b := -2 * ∫ h in (0 : ℝ)..E, w994507 e h * w994507 e' h) (c := ∫ h in (0 : ℝ)..E, w994507 e' h * w994507 e' h)
    fun c => by
      have nonneg : 0 ≤ ∫ h in (0 : ℝ)..E, (c * w994507 e h - w994507 e' h) ^ 2 :=
        intervalIntegral.integral_nonneg p.w780473 fun _ _ => sq_nonneg _
      rw [p.w451501 p'] at nonneg
      linarith
  rw [discrim] at this
  linarith

end v515806
end w357961.w889567
