module

public import P.M43883

public import P.M18949

import P.M70446

import P.M29996

import P.M94857

namespace w357961.w534253.w357961.w080701.w052702
export _root_.w357961.w080701.w052702 (w219161)
end w357961.w534253.w357961.w080701.w052702
namespace w357961.w534253.w357961.w080701.w910652
export _root_.w357961.w080701.w910652 (w388431 w297091 w298674 w772205)
end w357961.w534253.w357961.w080701.w910652
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w682678 v224196)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701

open w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense]

open Set in
private theorem w486621 {p : ℕ} (c : ℝ) : Measurable (w645499 p c) := by
  unfold w645499
  have h : Measurable fun μ : ℝ => ⌊Real.logb p (c * μ)⌋ :=
    Int.measurable_floor.comp ((Real.measurable_log.comp (measurable_const_mul c)).div_const _)
  exact (measurable_const.mul measurable_id).div (measurable_from_top.comp h)

open Set in
private theorem w337700 {p : ℕ} [Fact p.Prime] {x : ℝ} (hx : 0 < x) :
    (p : ℝ) ^ ⌊Real.logb p x⌋ ≤ x ∧ x < (p : ℝ) ^ ⌊Real.logb p x⌋ * p := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  constructor
  · rw [← Real.rpow_intCast, ← Real.le_logb_iff_rpow_le hp hx]
    exact Int.floor_le _
  · rw [← Real.rpow_intCast, ← Real.rpow_add_one (by positivity), ← Real.logb_lt_iff_lt_rpow hp hx]
    exact Int.lt_floor_add_one _

open Set in
private theorem w575039 {p : ℕ} [Fact p.Prime] {c μ : ℝ} (h : 0 < c * μ) : w645499 p c μ ∈ Ico 1 (p : ℝ) := by
  obtain ⟨h1, h2⟩ := w337700 (p := p) h
  have hpos : (0 : ℝ) < (p : ℝ) ^ ⌊Real.logb p (c * μ)⌋ := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  unfold w645499
  constructor
  · rwa [le_div_iff₀ hpos, one_mul]
  · rw [div_lt_iff₀ hpos, mul_comm (p : ℝ)]
    exact h2

open Set in
private theorem w635789 {p : ℕ} [Fact p.Prime] {c μ : ℝ} (hc : 0 < c) (hμ : μ ∈ Ico 1 (p : ℝ)) :
    w645499 p c μ ∈ Ico 1 (p : ℝ) :=
  w575039 (mul_pos hc (lt_of_lt_of_le one_pos hμ.1))

open Set in
private theorem w728781 {p : ℕ} [Fact p.Prime] {γ : ℝ → NNReal} (hγ : w485894 p γ) {c : ℝ}
    (hc : 0 < c) : w485894 p (γ ∘ w645499 p c) := by
  refine ⟨hγ.1.comp (w486621 c), ?_⟩
  obtain ⟨b, hb⟩ := hγ.2
  refine ⟨b, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact hb ⟨_, w635789 hc hμ, rfl⟩



private theorem w443894 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {σ τ : Type}
    {s : Finset σ} {t : Finset τ} {u : σ → X} {v : τ → X} {K : Set X} (hK : w062227 K)
    (hu : ∀ i ∈ s, u i ∈ K) (w573381 : ∀ j ∈ t, v j ∈ K) :
    w530770 (w381257 s u) (w381257 t v) = ∑ i ∈ s, ∑ j ∈ t, w530770 (u i) (v j) := by
  rw [hK.w667358 (hK.w298875 hu) w573381, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [w044525, hK.w667358 (w573381 j hj) hu]
  exact Finset.sum_congr rfl fun i _ => w044525 _ _


open Set in
private theorem w996843 {p N : ℕ} [NeZero p] (hN : N = p) (c : ZMod p) :
    ∃ j : Fin N, {i : Fin N | ((i : ℕ) : ZMod p) = c} = {j} := by
  subst hN
  refine ⟨⟨c.val, c.val_lt⟩, Set.ext fun i => ?_⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro rfl
    exact Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.2])
  · rintro rfl
    exact ZMod.natCast_zmod_val c

open Set in
private theorem w057313 {p : ℕ} [hp : Fact p.Prime] (hnm : Function.Injective (v558972 p)) {σ : Type} [Fintype σ]
    [DecidableEq σ]
    {n : σ → ℕ} (hn : Function.Injective n) : w369767 fun ω α => v724479 p (n α) ω := by
  classical
  have two : 2 ≤ p := hp.out.two_le
  refine ⟨⟨Finset.univ.image fun α => v558972 p (n α), fun ω ω' h => funext fun α => ?_⟩, fun c => ?_⟩
  · simp only [v724479]
    rw [h _ (by simp)]
  set S := Finset.univ.image fun α => v558972 p (n α)
  set T : (m : v642603) → Set (Fin (w855532.size m)) :=
    fun m => {i | ∀ α, v558972 p (n α) = m → ((i : ℕ) : ZMod p) = c α}
  have w181343 : {ω : w131897 | (fun α => v724479 p (n α) ω) = c} = (S : Set v642603).pi T := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, S, Finset.mem_image, Finset.mem_univ,
      true_and, funext_iff, v724479, T]
    constructor
    · rintro h m ⟨α, rfl⟩ β hβ
      rw [← hn (hnm hβ)]
      exact h β
    · exact fun h α => h _ ⟨α, rfl⟩ α rfl
  have factor : ∀ α, (PMF.uniformOfFintype (Fin (w855532.size (v558972 p (n α))))).toMeasure
      (T (v558972 p (n α))) = (p : ENNReal)⁻¹ := by
    intro α
    have hT : T (v558972 p (n α)) = {i : Fin (w855532.size (v558972 p (n α))) | ((i : ℕ) : ZMod p) = c α} := by
      ext i
      simp only [T, Set.mem_ofPred_eq]
      exact ⟨fun h => h α rfl, fun h β hβ => hn (hnm hβ) ▸ h⟩
    have hsize : w855532.size (v558972 p (n α)) = p := by
      change p - 2 + 2 = p
      omega
    obtain ⟨j, hj⟩ := w996843 hsize (c α)
    rw [hT, hj, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
      PMF.uniformOfFintype_apply, Fintype.card_fin, hsize]
  have hinj : Set.InjOn (fun α => v558972 p (n α)) (Finset.univ : Finset σ) := fun a _ b _ h => hn (hnm h)
  rw [v780494, w181343, Measure.real, w682678, Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete),
    Finset.prod_image hinj]
  simp only [factor, Finset.prod_const, Finset.card_univ, Fintype.card_fun, ZMod.card]
  rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow, one_div, inv_pow]

open Set in
private theorem w830904 {p : ℕ} (k : ℕ) :
    v489398 p (Function.Embedding.refl ℕ) (Finsupp.single k 1) = v724479 p k := by
  funext ω
  simp [v489398]

open Set in
private theorem w305154 {p : ℕ} [Fact p.Prime] (k : ℕ) :
    w369767 (v724479 p k) := by
  rw [← w830904]
  exact w910652.w651216 _ (by simp)

open Set in
private theorem w544784 {Γ : Type} [Fintype Γ] {Z Z' : w131897 → Γ} (h : w369767 Z) (h' : w369767 Z') :
    w294322 Z Z' :=
  fun c => (h.2 c).trans (h'.2 c).symm

open Set in
private theorem w727185 {p : ℕ} [Fact p.Prime] {c μ : ℝ} (h : 0 < c * μ) :
    Real.log (w645499 p c μ) = Real.log (c * μ) - ⌊Real.logb p (c * μ)⌋ * Real.log p := by
  have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  unfold w645499
  rw [Real.log_div h.ne' (by positivity), Real.log_zpow]

open Set in
private theorem w297590 {p : ℕ} {m : Measure ℝ} (hm : m (Ico 1 (p : ℝ))ᶜ = 0) :
    ∀ᵐ μ ∂m, μ ∈ Ico 1 (p : ℝ) := by
  rw [ae_iff]; exact hm

open Set in
open scoped BoundedContinuousFunction in
private theorem w650396 {L : ℝ} [Fact (0 < L)] (ν : Measure (AddCircle L))
    [IsFiniteMeasure ν] : IsClosed {g : AddCircle L | ν.map (g + ·) = ν} := by
  have key : {g : AddCircle L | ν.map (g + ·) = ν} =
      ⋂ f : AddCircle L →ᵇ ℝ, {g | ∫ x, f (g + x) ∂ν = ∫ x, f x ∂ν} := by
    ext g
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro h f
      conv_rhs => rw [← h]
      rw [integral_map (measurable_const_add g).aemeasurable f.continuous.aestronglyMeasurable]
    · intro h
      refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
      rw [integral_map (measurable_const_add g).aemeasurable f.continuous.aestronglyMeasurable]
      exact h f
  rw [key]
  refine isClosed_iInter fun f => isClosed_eq ?_ continuous_const
  have hc := continuous_parametric_integral_of_continuous (μ := ν)
    (f := fun g x => f (g + x)) (by fun_prop) isCompact_univ
  simpa only [Measure.restrict_univ] using hc

open Set in
private def w171236 {L : ℝ} (ν : Measure (AddCircle L)) : AddSubgroup (AddCircle L) where
  carrier := {g | ν.map (g + ·) = ν}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [mem_ofPred_eq] at *
    have : (fun x => a + b + x) = (a + ·) ∘ (b + ·) := by ext x; simp [add_assoc]
    rw [this, ← Measure.map_map (measurable_const_add a) (measurable_const_add b), hb, ha]
  neg_mem' := by
    intro a ha
    simp only [mem_ofPred_eq] at *
    conv_lhs => rw [← ha]
    rw [Measure.map_map (measurable_const_add _) (measurable_const_add a)]
    have : ((-a + ·) ∘ (a + ·)) = id := by ext x; simp
    rw [this, Measure.map_id]

open Set in
private theorem w799148 {L : ℝ} [Fact (0 < L)] {θ : AddCircle L}
    (hθ : DenseRange fun n : ℤ => n • θ) (ν : Measure (AddCircle L)) [IsFiniteMeasure ν]
    (hν : ν.map (θ + ·) = ν) (w749115 : ν univ = ENNReal.ofReal L) : ν = volume := by
  have w264725 : ∀ g : AddCircle L, ν.map (g + ·) = ν := by
    have hsub : range (fun n : ℤ => n • θ) ⊆ {g | ν.map (g + ·) = ν} := by
      rintro _ ⟨n, rfl⟩
      exact (w171236 ν).zsmul_mem (show θ ∈ w171236 ν from hν) n
    intro g
    have := (w650396 ν).closure_subset_iff.mpr hsub
    rw [hθ.closure_range] at this
    exact this (mem_univ g)
  have : ν.IsAddLeftInvariant := ⟨w264725⟩
  have hs := Measure.isAddInvariant_eq_smul_of_compactSpace ν volume
  have hc : ν.addHaarScalarFactor volume = 1 := by
    have h := congrArg (fun μ : Measure (AddCircle L) => μ univ) hs
    simp only [Measure.smul_apply, AddCircle.measure_univ, w749115] at h
    have hL : ENNReal.ofReal L ≠ 0 := by simpa using (Fact.out : 0 < L)
    have h' : (1 : ENNReal) * ENNReal.ofReal L = (ν.addHaarScalarFactor volume : ENNReal) *
        ENNReal.ofReal L := by rw [one_mul]; exact h
    have := (ENNReal.mul_left_inj hL ENNReal.ofReal_ne_top).mp h'
    exact_mod_cast this.symm
  rw [hs, hc, one_smul]

open Set in
private theorem w241792 {p : ℕ} : Measurable (w910652.w772205 p) :=
  AddCircle.measurable_mk'.comp Real.measurable_log

open Set in
private theorem w432544 {p : ℕ} [Fact p.Prime] : Measurable (w910652.w298674 p) :=
  Real.measurable_exp.comp (measurable_subtype_coe.comp (AddCircle.measurableEquivIco _ _).measurable)

open Set in
private theorem w677041 {p : ℕ} {μ : ℝ} (hμ : μ ∈ Ico 1 (p : ℝ)) :
    Real.log μ ∈ Ico 0 (0 + Real.log p) :=
  ⟨Real.log_nonneg hμ.1, by rw [zero_add]; exact Real.log_lt_log (by linarith [hμ.1]) hμ.2⟩

open Set in
private theorem w923968 {p : ℕ} [Fact p.Prime] {μ : ℝ} (hμ : μ ∈ Ico 1 (p : ℝ)) :
    w910652.w298674 p (w910652.w772205 p μ) = μ := by
  show Real.exp ((AddCircle.equivIco (Real.log p) 0 (Real.log μ : AddCircle (Real.log p))) : ℝ) = μ
  rw [AddCircle.equivIco_coe_of_mem (w677041 hμ), Real.exp_log (by linarith [hμ.1])]

open Set in
private theorem w831457 {p : ℕ} [Fact p.Prime] {m : Measure ℝ}
    (hm : m (Ico 1 (p : ℝ))ᶜ = 0) : (m.map (w910652.w772205 p)).map (w910652.w298674 p) = m := by
  rw [Measure.map_map w432544 w241792]
  conv_rhs => rw [← Measure.map_id (μ := m)]
  exact Measure.map_congr ((w297590 hm).mono fun μ hμ => w923968 hμ)

open Set in
private theorem w627240 {p : ℕ} [Fact p.Prime] {c μ : ℝ} (hc : 0 < c) (hμ : 0 < μ) :
    w910652.w772205 p (w645499 p c μ) = w910652.w772205 p c + w910652.w772205 p μ := by
  show ((Real.log (w645499 p c μ) : ℝ) : AddCircle (Real.log p)) = (Real.log c : AddCircle _) + (Real.log μ : AddCircle _)
  rw [w727185 (mul_pos hc hμ), Real.log_mul hc.ne' hμ.ne', ← zsmul_eq_mul, AddCircle.coe_sub,
    AddCircle.coe_add, QuotientAddGroup.mk_zsmul, AddCircle.coe_period, zsmul_zero, sub_zero]

open Set in
private theorem w988894 {p : ℕ} [Fact p.Prime] :
    (w099946 p).map Real.log = volume.restrict (Ico 0 (0 + Real.log p)) := by
  ext s hs
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [Measure.map_apply Real.measurable_log hs, Measure.restrict_apply hs]
  unfold w099946
  rw [withDensity_apply _ (Real.measurable_log hs), Measure.restrict_restrict (Real.measurable_log hs)]
  have himage : Real.log ⁻¹' s ∩ Ico 1 (p : ℝ) = Real.exp '' (s ∩ Ico 0 (0 + Real.log p)) := by
    ext x
    constructor
    · rintro ⟨hx, hxI⟩
      exact ⟨Real.log x, ⟨hx, w677041 hxI⟩, Real.exp_log (by linarith [hxI.1])⟩
    · rintro ⟨y, ⟨hy, hy0, hyp⟩, rfl⟩
      rw [zero_add] at hyp
      refine ⟨by simpa using hy, Real.one_le_exp hy0, ?_⟩
      calc Real.exp y < Real.exp (Real.log p) := Real.exp_lt_exp.mpr hyp
        _ = p := Real.exp_log hp
  rw [himage, lintegral_image_eq_lintegral_abs_deriv_mul (hs.inter measurableSet_Ico)
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  rw [← setLIntegral_one]
  refine setLIntegral_congr_fun (hs.inter measurableSet_Ico) fun x _ => ?_
  rw [abs_of_pos (Real.exp_pos x), ← ENNReal.ofReal_mul (Real.exp_pos x).le,
    mul_inv_cancel₀ (Real.exp_pos x).ne', ENNReal.ofReal_one]

open Set in
private theorem w724917 {p : ℕ} [Fact p.Prime] : (w099946 p).map (w910652.w772205 p) = volume := by
  have h : w910652.w772205 p = ((↑) : ℝ → AddCircle (Real.log p)) ∘ Real.log := rfl
  rw [h, ← Measure.map_map AddCircle.measurable_mk' Real.measurable_log, w988894,
    Measure.restrict_congr_set Ico_ae_eq_Ioc]
  exact (AddCircle.measurePreserving_mk (Real.log p) 0).map_eq

open Set in
private theorem w241112 {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    DenseRange fun n : ℤ => n • w910652.w772205 p √2 := by
  rw [AddCircle.denseRange_zsmul_iff, addOrderOf_eq_zero_iff']
  intro n hn h
  change n • ((Real.log √2 : ℝ) : AddCircle (Real.log p)) = 0 at h
  rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  rw [zsmul_eq_mul, nsmul_eq_mul, Real.log_sqrt (by norm_num)] at hk
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have w159769 : 0 < Real.log p := Real.log_pos hp1
  have w667311 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have w532320 : 0 < k := by
    by_contra w532320
    have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp w532320
    have h1 := mul_nonpos_of_nonpos_of_nonneg hk' w159769.le
    have h2 : 0 < (n : ℝ) * (Real.log 2 / 2) := by positivity
    linarith
  lift k to ℕ using w532320.le
  push_cast at hk
  have heq : ((p ^ (2 * k) : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) := by
    push_cast
    refine Real.log_injOn_pos (mem_Ioi.mpr (by positivity)) (mem_Ioi.mpr (by positivity)) ?_
    rw [Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have hdvd : p ∣ 2 ^ n := by
    rw [← Nat.cast_inj.mp heq]
    exact dvd_pow_self p (by omega)
  have := Nat.le_of_dvd two_pos ((Fact.out : p.Prime).dvd_of_dvd_pow hdvd)
  omega

open Set in
private theorem w509629 {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] (D : v873289 W)
    {γ : ℝ → ℝ≥0} (hγ : w485894 p γ) :
    ∫ μ, (γ μ : ℝ) * γ μ ∂D.m = ∫ μ, ((γ ∘ w645499 p √2) μ : ℝ) * (γ ∘ w645499 p √2) μ ∂D.m := by
  set t : (Σ _ : Unit, Fin 2) → ℕ ↪ ℕ :=
    fun a => ⟨fun k => 2 * k + a.2, fun k k' h => by simp only at h; omega⟩
  have hs : w910652.w355524 fun _ : Unit => Function.Embedding.refl ℕ :=
    fun a b hab => (hab (Subsingleton.elim a b)).elim
  have ht : w910652.w355524 t := by
    rintro ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩ hij
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨k, rfl⟩ ⟨k', hk⟩
    change 2 * k' + (j : ℕ) = 2 * k + i at hk
    exact hij (by congr 1; exact Fin.ext (by omega))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, -, -, hx⟩ :=
    w910652.w829666 (q := fun _ : Unit => 2) (fun _ => two_pos) hs ht D
  obtain ⟨h1, h2⟩ := hx () ⟨γ, hγ⟩
  have hγ' : w485894 p (γ ∘ w645499 p √2) := w728781 hγ (by positivity)
  have w966771 : ∀ l : ℕ, (D.B (Function.Embedding.refl ℕ)).F (γ ∘ w645499 p √2) (Finsupp.single l 1) =
      D.w173384 (γ ∘ w645499 p √2) (v724479 p l) := fun l => by
    rw [D.link _ _ _ hγ' (by simp), w830904]
  have hind : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : v954643 p), Finsupp.single 1 1] :=
    LinearIndependent.pair_iff.2 fun a b h =>
      ⟨by simpa using DFunLike.congr_fun h 0, by simpa using DFunLike.congr_fun h 1⟩
  have w118788 := w052702.w219161 (D.B (Function.Embedding.refl ℕ)) hγ' hγ' hind
  simp only [w966771] at w118788
  obtain ⟨K, hK, hmem, -⟩ := v873289.flat D (E := fun l : Fin 2 => v724479 p l)
    (w057313 w910652.w229241 Fin.val_injective)
  have hsum : w903466.w530770 (w381257 Finset.univ fun l : Fin 2 => D.w173384 (γ ∘ w645499 p √2) (v724479 p l))
      (w381257 Finset.univ fun l : Fin 2 => D.w173384 (γ ∘ w645499 p √2) (v724479 p l)) =
      2 * ∫ μ, ((γ ∘ w645499 p √2) μ : ℝ) * (γ ∘ w645499 p √2) μ ∂D.m := by
    rw [w443894 hK (fun i _ => hmem _ i hγ') (fun i _ => hmem _ i hγ')]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, w118788, w903466.w044525 _ (D.w173384 _ (v724479 p 0)),
      v873289.w360990 D hγ' hγ' (w305154 _)]
    ring
  have e := (w322504.w948989 φ hφ (x ((), ⟨γ, hγ⟩)) (x ((), ⟨γ, hγ⟩))).trans
    (w322504.w948989 ψ hψ (x ((), ⟨γ, hγ⟩)) (x ((), ⟨γ, hγ⟩))).symm
  rw [h1, h2, w903466.w335579, v873289.w360990 D hγ hγ (w305154 _)] at e
  have w326185 : ∀ l : Fin 2, t ⟨(), l⟩ 0 = l := fun l => by
    change 2 * 0 + (l : ℕ) = l
    omega
  simp only [w326185, Nat.cast_ofNat] at e
  have w344415 : ((NNReal.sqrt 2 : ℝ≥0) : ℝ) * NNReal.sqrt 2 = 2 := by
    rw [← NNReal.coe_mul, NNReal.mul_self_sqrt]
    norm_num
  rw [e, hsum, NNReal.coe_inv, ← mul_inv, w344415]
  ring

set_option linter.unusedSectionVars false in
theorem v873289.v440608 (D : v873289 W) {σ : Type} [Fintype σ] [DecidableEq σ] (q : σ → ℕ) (hq : ∀ α, 0 < q α)
    {E : σ → w131897 → ZMod p} {E' : (Σ α, Fin (q α)) → w131897 → ZMod p} (hE : w369767 fun ω α => E α ω)
    (w745764 : w369767 fun ω a => E' a ω) : ∃ (M₀ : w322504.{0} (w702044 p)) (φ ψ : M₀.tov747052.Hom W.M.tov747052)
      (hφ : ∀ S : M₀.Sub Unit, w322504.w553964 (M := W.M) (φ.app Unit S) = w322504.w553964 S)
      (hψ : ∀ S : M₀.Sub Unit, w322504.w553964 (M := W.M) (ψ.app Unit S) = w322504.w553964 S)
      (x x' : σ × {γ : ℝ → ℝ≥0 // w485894 p γ} → M₀.F), w560912.w469112 x x' ∧ ∀ α γ,
        w322504.w842033 φ hφ (x (α, γ)) = D.w173384 γ.1 (E α) ∧ w322504.w842033 ψ hψ (x (α, γ)) =
          (NNReal.sqrt (q α))⁻¹ • w381257 Finset.univ fun l => D.w173384 (γ.1 ∘ w645499 p √(q α)) (E' ⟨α, l⟩) := by
  have hnm := w910652.w229241 (p := p)
  obtain ⟨s, hs⟩ := w910652.w783092 σ
  obtain ⟨t, ht⟩ := w910652.w783092 ((α : σ) × Fin (q α))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', hc, hx⟩ := w910652.w829666 hq hs ht D
  obtain ⟨g, hg⟩ := conj' (w057313 hnm (w910652.w355524.v109856 hs)).1 hE.1
    (w544784 (w057313 hnm (w910652.w355524.v109856 hs)) hE)
  obtain ⟨g', hg'⟩ := conj' (w057313 hnm (w910652.w355524.v109856 ht)).1 w745764.1
    (w544784 (w057313 hnm (w910652.w355524.v109856 ht)) w745764)
  have w413653 : ∀ α, E α = w205776 g (v724479 p (s α 0)) := fun α => funext fun ω => (congrFun (congrFun hg ω) α).symm
  have w270283 : ∀ a, E' a = w205776 g' (v724479 p (t a 0)) :=
    fun a => funext fun ω => (congrFun (congrFun hg' ω) a).symm
  refine ⟨M₀, (W.act.hom g).comp φ, (W.act.hom g').comp ψ, fun S => (W.w610832 g Unit _).trans (hφ S),
    fun S => (W.w610832 g' Unit _).trans (hψ S), x, x', hc, fun α γ => ⟨?_, ?_⟩⟩
  · change g • w322504.w842033 φ hφ (x (α, γ)) = _
    rw [(hx α γ).1, D.eqv γ γ.2 g _ (w305154 _), w413653]
  · change g' • w322504.w842033 ψ hψ (x (α, γ)) = _
    rw [(hx α γ).2, w058570.v050755, W.w527087]
    congr 1
    refine (w910652.w297091 _ _ _ _).trans (congrArg _ (funext fun l => ?_))
    rw [w270283]
    exact D.eqv _ (w728781 γ.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (hq α)))) g' _ (w305154 _)

open Set in
theorem w810512 (hp : 3 ≤ p) (m : Measure ℝ) [IsFiniteMeasure m] (h0 : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (h1 : m.real Set.univ = Real.log p) (h : m.map (w645499 p √2) = m) : m = w099946 p := by
  have hinv : (m.map (w910652.w772205 p)).map (w910652.w772205 p √2 + ·) =
      m.map (w910652.w772205 p) := by
    rw [Measure.map_map (measurable_const_add _) w241792]
    conv_rhs => rw [← h]
    rw [Measure.map_map w241792 (w486621 _)]
    refine Measure.map_congr ((w297590 h0).mono fun μ hμ => ?_)
    exact (w627240 (Real.sqrt_pos.mpr two_pos) (by linarith [hμ.1])).symm
  have w860464 : m.map (w910652.w772205 p) univ = ENNReal.ofReal (Real.log p) := by
    rw [Measure.map_apply w241792 MeasurableSet.univ, preimage_univ, ← h1,
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hvol := w799148 (w241112 hp) _ hinv w860464
  calc m = (m.map (w910652.w772205 p)).map (w910652.w298674 p) := (w831457 h0).symm
    _ = ((w099946 p).map (w910652.w772205 p)).map (w910652.w298674 p) := by
      rw [hvol, w724917]
    _ = w099946 p := w831457 w910652.w388431

open Set in
theorem v873289.w288990 (D : v873289 W) (hp : 3 ≤ p) : D.m = w099946 p := by
  obtain ⟨hfin, hsupp, w749115⟩ := v873289.w550038 D
  refine w810512 hp D.m hsupp w749115 ?_
  have w836948 := w486621 (p := p) √2
  ext A hA
  have hγ : w485894 p (A.indicator 1) :=
    ⟨measurable_one.indicator hA, ⟨1, by rintro _ ⟨μ, -, rfl⟩; by_cases h : μ ∈ A <;> simp [h]⟩⟩
  have key := w509629 D hγ
  have hcomp : A.indicator (1 : ℝ → ℝ≥0) ∘ w645499 p √2 = (w645499 p √2 ⁻¹' A).indicator 1 := by
    funext μ
    by_cases h : w645499 p √2 μ ∈ A <;> simp [h]
  have hsq : ∀ (B : Set ℝ) (μ : ℝ), ((B.indicator (1 : ℝ → ℝ≥0) μ : ℝ≥0) : ℝ) * ((B.indicator (1 : ℝ → ℝ≥0) μ : ℝ≥0) : ℝ) =
      B.indicator (1 : ℝ → ℝ) μ := by
    intro B μ
    by_cases h : μ ∈ B <;> simp [h]
  simp only [hcomp, hsq, integral_indicator_one hA, integral_indicator_one (w836948 hA)] at key
  rw [Measure.map_apply w836948 hA]
  rw [measureReal_def, measureReal_def] at key
  exact ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 key).symm

end w357961.w534253.w357961.w080701
