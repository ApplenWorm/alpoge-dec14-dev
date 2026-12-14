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

private theorem w268264 (P : Nat.Primes) (U : S.A.M.Sub Unit) : val (S.A.red P U) = val U := S.A.w884336 P U

private theorem w232561 (P : Nat.Primes) {U U' : S.A.M.Sub Unit} (h : S.A.v968609 U) (h' : S.A.v968609 U') :
    val (S.A.red P (U ⊔ U')) - val (S.A.red P U ⊔ S.A.red P U') ≤ S.A.w640768 P U U' := by
  have fin := v746865.w892656 P
    (S.d.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) _ (v746865.w999643 h h'))
  have cast : ∀ (K : Type) [CommRing K],
      w837720 K (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 :=
    fun K _ => by ext i (j | j) <;> simp
  obtain ⟨le, index⟩ := S.A.w738573 P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (v746865.w550236 U U')
  have bound := ENNReal.toReal_mono fin index
  rw [w322504.w462199 le, ← v746865.w868590, ← v746865.w241798] at bound
  simpa only [v746865.w550236, cast, S.A.w099784, v747052.Sub.w182493, v747052.Sub.v117787, w322504.w230914] using bound

theorem w900099 (P : Nat.Primes) {U U' : S.A.M.Sub Unit} (h : S.A.v968609 U) (h' : S.A.v968609 U') :
    v560712 (S.A.red P (U ⊔ U')) (S.A.red P U ⊔ S.A.red P U') ≤ S.A.w640768 P U U' ∧
    v560712 (S.A.red P (U ⊓ U')) (S.A.red P U ⊓ S.A.red P U') ≤ S.A.w640768 P U U' := by
  have bound := w232561 P h h'
  rw [w640794, w217093 ((S.A.red P).mono.le_map_sup U U'), w217093 ((S.A.red P).mono.map_inf_le U U')]
  refine ⟨bound, ?_⟩
  have above := w391512 U U'
  have below := w391512 (S.A.red P U) (S.A.red P U')
  simp only [w268264] at bound below ⊢
  linarith

private theorem w193074.w901472 (h : S.w193074 T) (h' : S.w193074 T') : ∀ᶠ i in (R.U : Filter ℕ),
    ∀ s : Finset Nat.Primes, ∑ P ∈ s, S.A.w640768 P (T i) (T' i) * Real.log P ≤ R.J i ^ 4 := by
  filter_upwards [(h.w119779 h').eventually_le_const (lt_add_one _), w352097.w582702 S, w352097.w388164 R,
    R.hU S.w084376, (R.w513829.mono_left R.hU).eventually_ge_atTop (S.v759745 T T' + 1)] with i hi one w513829 range w641148 s
  have lam : (S.lam i : ℝ) ≤ R.J i :=
    le_trans range ((Real.rpow_le_rpow_of_exponent_le w513829 (by norm_num)).trans_eq (Real.rpow_one _))
  rw [div_le_iff₀ (by positivity)] at hi
  calc ∑ P ∈ s, S.A.w640768 P (T i) (T' i) * Real.log P
      = ∑ P ∈ s, Real.log P * S.A.w640768 P (T i) (T' i) := Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ (S.v759745 T T' + 1) * (S.lam i * R.J i) := (w637449 (h.word i) (h'.word i) s).trans hi
    _ ≤ R.J i * (R.J i * R.J i) := by gcongr
    _ = R.J i ^ 3 := by ring
    _ ≤ R.J i ^ 4 := pow_le_pow_right₀ w513829 (by norm_num)

private theorem w193074.w059400 (h : S.w193074 T) (h' : S.w193074 T') :
    Tendsto (fun p : ℕ × Nat.Primes => S.A.w640768 p.2 (T p.1) (T' p.1)) R.w113581 (𝓝 0) := by
  have nonneg : ∀ i P, 0 ≤ S.A.w640768 P (T i) (T' i) := fun _ _ => ENNReal.toReal_nonneg
  have top := (tendsto_pow_atTop two_ne_zero).comp ((R.w513829.mono_left R.hU).comp R.w150986)
  exact squeeze_zero' (.of_forall fun _ => nonneg _ _)
    (R.w077154 _ (.of_forall nonneg) (h.w901472 h')) (tendsto_const_nhds.div_atTop top)

private theorem w665369 {L : Type*} [Lattice L] [w919496 L] (a a' b b' : L) :
    v560712 (a ⊔ a') (b ⊔ b') ≤ v560712 a b + v560712 a' b' := by
  have right := w886451 a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [w654087 (a ⊔ a') (b ⊔ a') (b ⊔ b'), w886451 a b a']

private theorem w570256 {L : Type*} [Lattice L] [w919496 L] (a a' b b' : L) :
    v560712 (a ⊓ a') (b ⊓ b') ≤ v560712 a b + v560712 a' b' := by
  have right := w899867 a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [w654087 (a ⊓ a') (b ⊓ a') (b ⊓ b'), w899867 a b a']

theorem w440246.v479243 (h : S.w440246 T V) (h' : S.w440246 T' V') : S.w440246 (T ⊔ T') (V ⊔ V') := by
  refine ⟨h.tm.v479243 h'.tm, squeeze_zero (fun _ => w678893 _ _) (fun p => ?_)
    (by simpa using (h.tm.w059400 h'.tm).add (h.w305471.add h'.w305471))⟩
  exact (w654087 _ _ _).trans
    (add_le_add (w900099 p.2 (h.tm.word p.1) (h'.tm.word p.1)).1 (w665369 _ _ _ _))

theorem w440246.v467638 (h : S.w440246 T V) (h' : S.w440246 T' V') : S.w440246 (T ⊓ T') (V ⊓ V') := by
  refine ⟨h.tm.v467638 h'.tm, squeeze_zero (fun _ => w678893 _ _) (fun p => ?_)
    (by simpa using (h.tm.w059400 h'.tm).add (h.w305471.add h'.w305471))⟩
  exact (w654087 _ _ _).trans
    (add_le_add (w900099 p.2 (h.tm.word p.1) (h'.tm.word p.1)).2 (w570256 _ _ _ _))

private theorem w162971 (T : S.w599178) :
    Tendsto (fun p : ℕ × Nat.Primes => val (S.A.red p.2 (T p.1))) R.w113581 (𝓝 (val (S.v500975 T))) :=
  ((S.w664113.w466224 T).comp R.w150986).congr fun p => (w268264 p.2 _).symm

private theorem w440246.w466224 (h : S.w440246 T V) : Tendsto (fun p => val (V p)) R.w113581 (𝓝 (val (S.v500975 T))) :=
  (w162971 T).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun _ => w318761 _ _) h.w305471)

theorem w440246.w670453 (h : S.w440246 T V) (h' : S.w440246 T' V') :
    Tendsto (fun p => rel (V p) (V' p)) R.w113581 (𝓝 (rel (S.v500975 T) (S.v500975 T'))) := by
  simp only [w759258, ← w620613]
  exact (h.v479243 h').w466224.sub h'.w466224

private theorem w885716 : ∀ᶠ p in R.w113581, (0 : ℝ) < S.lam p.1 :=
  R.w150986.eventually ((w352097.w838450 S).eventually_gt_atTop 0)

private theorem w213975 (c : ℝ) : Tendsto (fun i => c * S.lam i / S.lam i) (R.U : Filter ℕ) (𝓝 c) :=
  tendsto_const_nhds.congr' (((w352097.w838450 S).eventually_gt_atTop 0).mono fun _ pos =>
    (mul_div_cancel_right₀ c pos.ne').symm)

private theorem w623087.w043891 {w' : S.v286093} (e : S.w623087 w w') {a b : ℕ × Nat.Primes → ℝ} {α β : ℝ}
    (ha : Tendsto (fun p : ℕ × Nat.Primes => a p / S.lam p.1) R.w113581 (𝓝 α))
    (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.w113581 (𝓝 β)) (lt : β < α) :
    Tendsto (fun p => rel ((w p).step (a p)) ((w' p).step (b p))) R.w113581 (𝓝 0) := by
  have w938749 := ha.sub hb
  have lim := (e.tendsto_div_nhds_zero.div w938749 (sub_pos.2 lt).ne').pow 2
  rw [zero_div, zero_pow two_ne_zero] at lim
  refine squeeze_zero' (.of_forall fun _ => w858848 _ _) ?_ lim
  filter_upwards [w938749.eventually_const_lt (sub_pos.2 lt), w885716 (S := S)] with p hp pos
  rw [← sub_div, div_pos_iff_of_pos_right pos] at hp
  have w838497 := w560912.w178012 (w p) (w' p) (a p) hp
  rw [sub_sub_cancel, ← le_div_iff₀' (by positivity), ← div_pow] at w838497
  rwa [Pi.div_apply, ← sub_div, div_div_div_cancel_right₀ pos.ne']

section w699014
variable (h : S.v035323 x w) {β γ : ℝ} {b : ℕ × Nat.Primes → ℝ}
  (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.w113581 (𝓝 β))
include h hb

private theorem v035323.w507695 (lt : β < γ) (hT : S.v500975 T ≤ (S.v602423 x).step γ) :
    Tendsto (fun p => rel (S.A.red p.2 (T p.1)) ((w p).step (b p))) R.w113581 (𝓝 0) := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨c, low, high⟩ := exists_between lt
  have first := (S.w664113.w595163.1 (hT.trans (v208099.w641944 hy (w213975 c) high))).comp R.w150986
  have second := w623087.w043891 e ((w213975 c).comp R.w150986) hb low
  refine squeeze_zero (fun _ => w858848 _ _) (fun p => ?_) (by simpa using first.add second)
  exact (w668624 _ _ _).trans (add_le_add (w112482 (S.A.red p.2).mono (w268264 p.2) _ _) le_rfl)

private theorem v035323.w717553 (lt : γ < β) (hT : (S.v602423 x).step γ ≤ S.v500975 T) :
    Tendsto (fun p => rel ((w p).step (b p)) (S.A.red p.2 (T p.1))) R.w113581 (𝓝 0) := by
  obtain ⟨y, hy, e⟩ := h
  have first := w623087.w043891 (w623087.symm e) hb ((w213975 γ).comp R.w150986) lt
  have second := (S.w664113.w595163.1 ((v208099.w239747 hy (w213975 γ) le_rfl).trans hT)).comp R.w150986
  refine squeeze_zero (fun _ => w858848 _ _) (fun p => ?_) (by simpa using first.add second)
  exact (w668624 _ _ _).trans (add_le_add le_rfl (w112482 (S.A.red p.2).mono (w268264 p.2) _ _))

private theorem v035323.w374046 (lt : β < γ) {G : ℝ}
    (hG : Tendsto (fun p => val ((w p).step (b p))) R.w113581 (𝓝 G)) : val ((S.v602423 x).step γ) ≤ G := by
  have lim := hG.add (h.w507695 hb lt (S.w718080 _).le)
  rw [add_zero] at lim
  rw [← S.w718080 ((S.v602423 x).step γ)]
  refine le_of_tendsto_of_tendsto' (w162971 _) lim fun p => ?_
  exact sub_le_iff_le_add'.1 ((w557622 _ _).trans_le (sub_le_self _ (w858848 _ _)))

private theorem v035323.w617856 (lt : γ < β) {G : ℝ}
    (hG : Tendsto (fun p => val ((w p).step (b p))) R.w113581 (𝓝 G)) : G ≤ val ((S.v602423 x).step γ) := by
  have lim := (w162971 (S.v651521 ((S.v602423 x).step γ))).add (h.w717553 hb lt (S.w718080 _).ge)
  rw [add_zero, S.w718080] at lim
  refine le_of_tendsto_of_tendsto' hG lim fun p => ?_
  exact sub_le_iff_le_add'.1 ((w557622 _ _).trans_le (sub_le_self _ (w858848 _ _)))

end w699014

private theorem w800956 {ε : ℝ} (h : rel (S.v500975 T) (S.v500975 T') < ε) {e : ℕ × Nat.Primes → ℝ}
    (he : Tendsto e R.w113581 (𝓝 0)) :
    ∀ᶠ p in R.w113581, rel (S.A.red p.2 (T p.1)) (S.A.red p.2 (T' p.1)) + e p < ε := by
  have lim := ((S.w664113.w670453 T T').comp R.w150986).add he
  rw [add_zero] at lim
  exact (lim.eventually_lt_const h).mono fun p hp =>
    (add_le_add (w112482 (S.A.red p.2).mono (w268264 p.2) _ _) le_rfl).trans_lt hp

theorem v035323.w160327 (h : S.v035323 x w) {β : ℝ} (hc : ContinuousAt (fun c => val ((S.v602423 x).step c)) β) (hT : S.w193074 T)
    (e : S.v500975 T = (S.v602423 x).step β) {b : ℕ × Nat.Primes → ℝ}
    (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.w113581 (𝓝 β)) :
    S.w440246 T fun p => (w p).step (b p) := by
  have drop : ∀ {a c : ℝ}, c ≤ a → rel ((S.v602423 x).step c) ((S.v602423 x).step a) =
      val ((S.v602423 x).step c) - val ((S.v602423 x).step a) := fun le => by
    rw [rel, inf_eq_right.2 ((S.v602423 x).anti le)]
  refine ⟨hT, ?_⟩
  simp only [w189959]
  rw [← add_zero 0]
  refine Tendsto.add (tendsto_order.2 ⟨fun ε hε => .of_forall fun _ => hε.trans_le (w858848 _ _), fun ε hε => ?_⟩)
    (tendsto_order.2 ⟨fun ε hε => .of_forall fun _ => hε.trans_le (w858848 _ _), fun ε hε => ?_⟩)
  ·
    obtain ⟨γ, w305471, lt⟩ := (((hc.eventually (lt_mem_nhds (sub_lt_self _ hε))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi β))).exists
    have small : rel (S.v500975 T) (S.v500975 (S.v651521 ((S.v602423 x).step γ))) < ε := by
      rw [e, S.w718080, drop (le_of_lt lt)]
      linarith
    filter_upwards [w800956 small (h.w507695 hb lt (S.w718080 _).le)] with p hp
    exact (w668624 _ _ _).trans_lt hp
  ·
    obtain ⟨γ, w305471, lt⟩ := (((hc.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Iio β))).exists
    have small : rel (S.v500975 (S.v651521 ((S.v602423 x).step γ))) (S.v500975 T) < ε := by
      rw [e, S.w718080, drop (le_of_lt lt)]
      linarith
    filter_upwards [w800956 small (h.w717553 hb lt (S.w718080 _).ge)] with p hp
    exact (w668624 _ _ _).trans_lt ((add_comm _ _).trans_lt hp)

private theorem w197691 {L : Type*} [w694147 L] {y : w560912 L} {d t : ℝ} (pos : 0 < t)
    (law : y.v008408 = ProbabilityTheory.gaussianReal 0 (d ^ 2).toNNReal) (c : ℝ) :
    val (y.step (c * t)) = w228818 (d / t) c := by
  have scale := ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) d
  rw [mul_zero, mul_one, ← Real.toNNReal_of_nonneg (sq_nonneg d)] at scale
  rw [← w560912.w212221, law, ← scale, map_measureReal_apply (by fun_prop) measurableSet_Ici, w228818]
  congr 1
  ext a
  simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, div_mul_eq_mul_div, le_div_iff₀ pos]

theorem v035323.w984663 (h : S.v035323 x w) (hx : x ≠ 0)
    (hw : ∀ᶠ p in R.w113581, (w p).v008408 = ProbabilityTheory.gaussianReal 0 (w903466.w225675 (w p) ^ 2).toNNReal) :
    Continuous fun c => val ((S.v602423 x).step c) := by
  have ne : w225675 x ≠ 0 := fun e => hx (dist_eq_zero.1 e)
  have cont : Continuous (w228818 (w225675 x)) := continuous_iff_continuousAt.2 fun c =>
    (w023195.w295865 ne c).comp (f := fun c => (w225675 x, c)) (by fun_prop)
  have level : ∀ c : ℝ, Tendsto (fun p : ℕ × Nat.Primes => c * S.lam p.1 / S.lam p.1) R.w113581 (𝓝 c) :=
    fun c => (w213975 c).comp R.w150986
  have lim : ∀ c, Tendsto (fun p => val ((w p).step (c * S.lam p.1))) R.w113581 (𝓝 (w228818 (w225675 x) c)) := fun c => by
    refine ((w023195.w295865 ne c).tendsto.comp (h.w795797.prodMk_nhds tendsto_const_nhds)).congr' ?_
    filter_upwards [hw, w885716 (S := S)] with p law pos
    exact (w197691 pos law c).symm
  refine cont.congr fun γ => le_antisymm
    (le_of_tendsto ((cont.tendsto γ).mono_left (nhdsWithin_le_nhds (s := Set.Ioi γ))) ?_)
    (ge_of_tendsto ((cont.tendsto γ).mono_left (nhdsWithin_le_nhds (s := Set.Iio γ))) ?_)
  · filter_upwards [self_mem_nhdsWithin] with c hc
    exact h.w617856 (level c) hc (lim c)
  · filter_upwards [self_mem_nhdsWithin] with c hc
    exact h.w374046 (level c) hc (lim c)

end v232698
end w357961.w075803
