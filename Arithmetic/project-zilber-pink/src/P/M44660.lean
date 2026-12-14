module

public import P.M10802
public import P.M56830
import P.M86432
import P.M47454
import P.M11041
import P.M47387

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w357961.w075803
open w903466 w919496

namespace v232698
variable {R : w913560} {S : v232698 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.w599178}
variable {V V' : S.w236753} {w : S.v286093}

private theorem w268264 (P : Nat.Primes) (U : S.A.M.Sub Unit) : val (S.A.red P U) = val U := by
  simpa only [w322504.w230914] using S.A.w884336 P U

private theorem w232561 (P : Nat.Primes) {U U' : S.A.M.Sub Unit}
    (h : S.A.v968609 U) (h' : S.A.v968609 U') :
    val (S.A.red P (U ⊔ U')) - val (S.A.red P U ⊔ S.A.red P U') ≤ S.A.w640768 P U U' := by
  have key := w357961.v746865.w933927 (A := S.A) P {true, false} fun b => cond b U U'
  simp only [Finset.sup_insert, Finset.sup_singleton, Bool.cond_true, Bool.cond_false] at key
  rw [w322504.w903916, w919496.w759258,
    sup_eq_left.mpr ((S.A.red P).mono.le_map_sup U U')] at key
  refine (ENNReal.ofReal_le_iff_le_toReal ?_).mp key
  rw [← w357961.v746865.w308687]
  exact w357961.v746865.w892656 P (S.d.summable _ _ (v747052.v968609.w530411 h h'))

theorem w900099 (P : Nat.Primes) {U U' : S.A.M.Sub Unit} (h : S.A.v968609 U) (h' : S.A.v968609 U') :
    v560712 (S.A.red P (U ⊔ U')) (S.A.red P U ⊔ S.A.red P U') ≤ S.A.w640768 P U U' ∧
    v560712 (S.A.red P (U ⊓ U')) (S.A.red P U ⊓ S.A.red P U') ≤ S.A.w640768 P U U' := by
  constructor
  · rw [w640794, w217093 ((S.A.red P).mono.le_map_sup U U')]
    exact w232561 P h h'
  · rw [w217093 ((S.A.red P).mono.map_inf_le U U')]
    linarith [w919496.w391512 (S.A.red P U) (S.A.red P U'), w919496.w391512 U U',
      w268264 P (U ⊓ U'), w268264 P (U ⊔ U'), w268264 P U, w268264 P U',
      w232561 P h h']

private theorem w193074.w901472 (h : S.w193074 T) (h' : S.w193074 T') : ∀ᶠ i in (R.U : Filter ℕ),
    ∀ s : Finset Nat.Primes, ∑ P ∈ s, S.A.w640768 P (T i) (T' i) * Real.log P ≤ R.J i ^ 4 := by
  filter_upwards [(h.w119779 h').eventually_lt_const (lt_add_one _), R.hU S.w084376,
    w352097.w388164 R, w352097.w582702 S,
    R.w508728.eventually_ge_atTop (S.v759745 T T' + 1)] with i hi hl w513829 h1 hι s
  rw [div_lt_iff₀ (by positivity)] at hi
  have w055339 := hl.trans (Real.rpow_le_self_of_one_le w513829 (by norm_num))
  have := mul_le_mul hι (mul_le_mul_of_nonneg_right w055339 (by linarith : (0 : ℝ) ≤ R.J i))
    (by positivity) (by linarith)
  simp only [mul_comm (S.A.w640768 _ _ _)]
  linarith [w637449 (h.word i) (h'.word i) s,
    pow_le_pow_right₀ w513829 (show 3 ≤ 4 by norm_num)]

private theorem w193074.w059400 (h : S.w193074 T) (h' : S.w193074 T') :
    Tendsto (fun p : ℕ × Nat.Primes => S.A.w640768 p.2 (T p.1) (T' p.1)) R.w113581 (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (.of_forall fun _ => ENNReal.toReal_nonneg)
    (R.w077154 _ (.of_forall fun _ _ => ENNReal.toReal_nonneg) (h.w901472 h'))
  simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
    ((tendsto_pow_atTop two_ne_zero).comp (R.w508728.comp R.w150986))

private theorem w665369 {L : Type*} [Lattice L] [w919496 L] (a a' b b' : L) :
    v560712 (a ⊔ a') (b ⊔ b') ≤ v560712 a b + v560712 a' b' := by
  refine (w654087 _ (b ⊔ a') _).trans (add_le_add (w886451 a b a') ?_)
  rw [sup_comm b a', sup_comm b b']
  exact w886451 a' b' b

private theorem w570256 {L : Type*} [Lattice L] [w919496 L] (a a' b b' : L) :
    v560712 (a ⊓ a') (b ⊓ b') ≤ v560712 a b + v560712 a' b' := by
  refine (w654087 _ (b ⊓ a') _).trans (add_le_add (w899867 a b a') ?_)
  rw [inf_comm b a', inf_comm b b']
  exact w899867 a' b' b

theorem w440246.v479243 (h : S.w440246 T V) (h' : S.w440246 T' V') : S.w440246 (T ⊔ T') (V ⊔ V') := by
  exact ⟨h.tm.v479243 h'.tm, squeeze_zero (fun _ => w678893 _ _) (fun p => (w654087 _ _ _).trans
    (add_le_add (w900099 p.2 (h.tm.word _) (h'.tm.word _)).1 (w665369 _ _ _ _)))
    (by simpa using (h.tm.w059400 h'.tm).add (h.w305471.add h'.w305471))⟩

theorem w440246.v467638 (h : S.w440246 T V) (h' : S.w440246 T' V') : S.w440246 (T ⊓ T') (V ⊓ V') := by
  exact ⟨h.tm.v467638 h'.tm, squeeze_zero (fun _ => w678893 _ _) (fun p => (w654087 _ _ _).trans
    (add_le_add (w900099 p.2 (h.tm.word _) (h'.tm.word _)).2 (w570256 _ _ _ _)))
    (by simpa using (h.tm.w059400 h'.tm).add (h.w305471.add h'.w305471))⟩

private theorem w162971 (T : S.w599178) :
    Tendsto (fun p : ℕ × Nat.Primes => val (S.A.red p.2 (T p.1))) R.w113581 (𝓝 (val (S.v500975 T))) := by
  exact ((S.w664113.w466224 T).comp R.w150986).congr fun p => (w268264 p.2 (T p.1)).symm

private theorem w440246.w466224 (h : S.w440246 T V) :
    Tendsto (fun p => val (V p)) R.w113581 (𝓝 (val (S.v500975 T))) := by
  exact (w162971 T).congr_dist
    (squeeze_zero (fun _ => dist_nonneg) (fun _ => w318761 _ _) h.w305471)

theorem w440246.w670453 (h : S.w440246 T V) (h' : S.w440246 T' V') :
    Tendsto (fun p => rel (V p) (V' p)) R.w113581 (𝓝 (rel (S.v500975 T) (S.v500975 T'))) := by
  have := h.w466224.sub (h.v467638 h').w466224
  rw [S.w341674] at this
  exact this

private theorem w885716 : ∀ᶠ p in R.w113581, (0 : ℝ) < S.lam p.1 := by
  exact R.w150986.eventually ((w352097.w582702 S).mono fun _ => zero_lt_one.trans_le)

private theorem w213975 (c : ℝ) :
    Tendsto (fun i => c * S.lam i / S.lam i) (R.U : Filter ℕ) (𝓝 c) := by
  refine tendsto_const_nhds.congr' ((w352097.w582702 S).mono fun i h => ?_)
  exact (mul_div_cancel_right₀ c (zero_lt_one.trans_le h).ne').symm

private theorem w623087.w043891 {w' : S.v286093} (e : S.w623087 w w') {a b : ℕ × Nat.Primes → ℝ}
    {α β : ℝ} (ha : Tendsto (fun p : ℕ × Nat.Primes => a p / S.lam p.1) R.w113581 (𝓝 α))
    (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.w113581 (𝓝 β)) (lt : β < α) :
    Tendsto (fun p => rel ((w p).step (a p)) ((w' p).step (b p))) R.w113581 (𝓝 0) := by
  have hq := (e.tendsto_div_nhds_zero.pow 2).div_const (((α - β) / 2) ^ 2)
  rw [zero_pow two_ne_zero, zero_div] at hq
  refine squeeze_zero' (.of_forall fun _ => w858848 _ _) ?_ hq
  filter_upwards [(ha.sub hb).eventually (lt_mem_nhds (by linarith : (α - β) / 2 < α - β)),
    w885716] with p hp hl
  rw [← sub_div, lt_div_iff₀ hl] at hp
  have hr : 0 < (S.lam p.1 : ℝ) * ((α - β) / 2) := mul_pos hl (by linarith)
  calc _ ≤ rel ((w p).step (a p)) ((w' p).step (a p - S.lam p.1 * ((α - β) / 2))) :=
        w895721 _ ((w' p).anti (by linarith))
    _ ≤ _ := by
      rw [div_pow, div_div, ← mul_pow, le_div_iff₀ (pow_pos hr 2)]
      linarith [w560912.w178012 (w p) (w' p) (a p) hr]

private theorem w800956 {ε : ℝ} (h : rel (S.v500975 T) (S.v500975 T') < ε)
    {e : ℕ × Nat.Primes → ℝ} (he : Tendsto e R.w113581 (𝓝 0)) :
    ∀ᶠ p in R.w113581, rel (S.A.red p.2 (T p.1)) (S.A.red p.2 (T' p.1)) + e p < ε := by
  have hT := ((w162971 T).sub (w162971 (T ⊓ T'))).add he
  filter_upwards [hT.eventually (gt_mem_nhds (by simpa [rel] using h))] with p hp
  have : val (S.A.red p.2 ((T ⊓ T') p.1)) ≤ _ :=
    w919496.strict.monotone ((S.A.red p.2).monotone.map_inf_le (T p.1) (T' p.1))
  unfold rel; linarith

section w699014
variable (h : S.v035323 x w) {β γ : ℝ} {b : ℕ × Nat.Primes → ℝ}
  (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.w113581 (𝓝 β))
include h hb

private theorem v035323.w507695 (lt : β < γ) (hT : S.v500975 T ≤ (S.v602423 x).step γ) :
    Tendsto (fun p => rel (S.A.red p.2 (T p.1)) ((w p).step (b p))) R.w113581 (𝓝 0) := by
  obtain ⟨y, hy, hn⟩ := h
  have hc := (w213975 (S := S) ((β + γ) / 2)).comp R.w150986
  have hle := hT.trans (v208099.w641944 (S := S) hy (w213975 ((β + γ) / 2)) (by linarith))
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun p => ha.trans_le (w858848 _ _),
    fun ε hε => ?_⟩
  refine (w800956 ((w644840 hle).trans_lt hε)
    (w623087.w043891 (a := fun p => (β + γ) / 2 * S.lam p.1) hn hc hb
      (by linarith))).mono
    fun p hp => (w668624 _ _ _).trans_lt hp

private theorem v035323.w717553 (lt : γ < β) (hT : (S.v602423 x).step γ ≤ S.v500975 T) :
    Tendsto (fun p => rel ((w p).step (b p)) (S.A.red p.2 (T p.1))) R.w113581 (𝓝 0) := by
  obtain ⟨y, hy, hn⟩ := h
  have hc := (w213975 (S := S) ((β + γ) / 2)).comp R.w150986
  have hle := (v208099.w239747 (S := S) hy (w213975 ((β + γ) / 2)) (by linarith)).trans hT
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun p => ha.trans_le (w858848 _ _),
    fun ε hε => ?_⟩
  refine (w800956 ((w644840 hle).trans_lt hε)
    (w623087.w043891 (b := fun p => (β + γ) / 2 * S.lam p.1) (w623087.symm hn) hb hc
      (by linarith))).mono fun p hp => ?_
  exact (w668624 _ _ _).trans_lt ((add_comm _ _).trans_lt hp)

private theorem v035323.w374046 (lt : β < γ) {G : ℝ}
    (hG : Tendsto (fun p => val ((w p).step (b p))) R.w113581 (𝓝 G)) :
    val ((S.v602423 x).step γ) ≤ G := by
  have e := h.w507695 hb lt (S.w718080 ((S.v602423 x).step γ)).le
  have := le_of_tendsto_of_tendsto ((w162971 (S.v651521 ((S.v602423 x).step γ))).sub e)
    hG (.of_forall fun p => by simp only [rel, sub_sub_cancel]; exact w472769 inf_le_right)
  rwa [sub_zero, S.w718080] at this

private theorem v035323.w617856 (lt : γ < β) {G : ℝ}
    (hG : Tendsto (fun p => val ((w p).step (b p))) R.w113581 (𝓝 G)) :
    G ≤ val ((S.v602423 x).step γ) := by
  have e := h.w717553 hb lt (S.w718080 ((S.v602423 x).step γ)).ge
  have := le_of_tendsto_of_tendsto hG ((w162971 (S.v651521 ((S.v602423 x).step γ))).add e)
    (.of_forall fun p => by
      dsimp only [rel]; rw [add_sub_left_comm]
      exact le_add_of_nonneg_right (sub_nonneg.2 (w472769 inf_le_right)))
  rwa [add_zero, S.w718080] at this

end w699014

theorem v035323.w160327 (h : S.v035323 x w) {β : ℝ}
    (hc : ContinuousAt (fun c => val ((S.v602423 x).step c)) β) (hT : S.w193074 T)
    (e : S.v500975 T = (S.v602423 x).step β) {b : ℕ × Nat.Primes → ℝ}
    (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.w113581 (𝓝 β)) :
    S.w440246 T fun p => (w p).step (b p) := by
  refine ⟨hT, tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun p => ha.trans_le
    (w678893 _ _), fun ε hε => ?_⟩⟩
  have w573381 := hc.eventually_mem (Metric.ball_mem_nhds _ (half_pos hε))
  obtain ⟨γ, lt, hγ⟩ := w573381.exists_gt
  obtain ⟨γ', w815567, hγ'⟩ := w573381.exists_lt
  simp only [Metric.mem_ball, Real.dist_eq] at hγ hγ'
  filter_upwards [w800956 (T' := S.v651521 ((S.v602423 x).step γ)) (ε := ε / 2) (by
      rw [e, S.w718080, w759258, sup_eq_left.2 ((S.v602423 x).anti lt.le)]
      linarith [(abs_lt.1 hγ).1]) (h.w507695 hb lt (S.w718080 _).le),
    w800956 (T := S.v651521 ((S.v602423 x).step γ')) (T' := T) (ε := ε / 2) (by
      rw [e, S.w718080, w759258, sup_eq_left.2 ((S.v602423 x).anti w815567.le)]
      linarith [(abs_lt.1 hγ').2]) (h.w717553 hb w815567 (S.w718080 _).ge)] with p p1 p2
  rw [w189959, ← add_halves ε]
  exact add_lt_add ((w668624 _ _ _).trans_lt p1)
    ((w668624 _ _ _).trans_lt ((add_comm _ _).trans_lt p2))

private theorem w197691 {L : Type*} [w694147 L] {y : w560912 L} {d t : ℝ} (pos : 0 < t)
    (law : y.v008408 = ProbabilityTheory.gaussianReal 0 (d ^ 2).toNNReal) (c : ℝ) :
    val (y.step (c * t)) = w228818 (d / t) c := by
  have hg : ProbabilityTheory.gaussianReal 0 (d ^ 2).toNNReal =
      (ProbabilityTheory.gaussianReal 0 1).map (d * ·) := by
    rw [ProbabilityTheory.gaussianReal_map_const_mul]; congr 1
    · simp
    · ext; simp [sq_nonneg]
  rw [← w560912.w212221, law, hg, map_measureReal_apply (measurable_const_mul d) measurableSet_Ici,
    w228818]
  congr 1; ext z
  simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, div_mul_eq_mul_div,
    le_div_iff₀ pos]

theorem v035323.w984663 (h : S.v035323 x w) (hx : x ≠ 0)
    (hw : ∀ᶠ p in R.w113581,
      (w p).v008408 = ProbabilityTheory.gaussianReal 0 (w903466.w225675 (w p) ^ 2).toNNReal) :
    Continuous fun c => val ((S.v602423 x).step c) := by
  have hN : Continuous fun c => w228818 (w225675 x) c := continuous_iff_continuousAt.2 fun c =>
    (w023195.w295865 (dist_ne_zero.2 hx) c).comp
      (continuousAt_const.prodMk continuousAt_id)
  have hG (c : ℝ) : Tendsto (fun p => val ((w p).step (c * S.lam p.1))) R.w113581
      (𝓝 (w228818 (w225675 x) c)) :=
    ((w023195.w295865 (dist_ne_zero.2 hx) c).tendsto.comp
      (h.w795797.prodMk_nhds tendsto_const_nhds)).congr'
      (by filter_upwards [hw, w885716] with p hp hl using (w197691 hl hp c).symm)
  convert hN using 1
  funext γ
  exact le_antisymm
    (ge_of_tendsto ((hN.tendsto γ).mono_left (nhdsWithin_le_nhds (s := Set.Iio γ)))
      (eventually_nhdsWithin_of_forall fun c hc =>
        h.w374046 ((w213975 c).comp R.w150986) hc (hG c)))
    (le_of_tendsto ((hN.tendsto γ).mono_left (nhdsWithin_le_nhds (s := Set.Ioi γ)))
      (eventually_nhdsWithin_of_forall fun c hc =>
        h.w617856 ((w213975 c).comp R.w150986) hc (hG c)))

end v232698
end w357961.w075803
