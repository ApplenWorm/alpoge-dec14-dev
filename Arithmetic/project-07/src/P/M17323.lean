module

public import P.M22195
import P.M09881
import P.M11041

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w357961.w075803
open w903466 w919496 w875043

namespace v232698
variable {R : w913560} {S : v232698 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.w599178}

theorem w544750 (x : S.X) (β : ℝ) {ϱ : ℝ} (w041845 : 0 < ϱ) : ∃ T, S.w193074 T ∧
    (S.v602423 x).step (β + 2 * ϱ) ≤ S.v500975 T ∧ S.v500975 T ≤ (S.v602423 x).step (β - ϱ) ∧
    ∀ z, S.v319415.Top (P₀ R) z → S.w469344 x z = S.D x →
      -(w225675 z * √(val ((S.v602423 x).step (β - ϱ)) - val ((S.v602423 x).step (β + 2 * ϱ)))) ≤ S.w760293 z T := by
  lift ϱ to ℝ≥0 using w041845.le
  obtain ⟨y, rep, least⟩ := S.w279149 x
  obtain ⟨ρ, w501155, -⟩ := rep.1.range
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℤ, ∀ i, |(a i : ℝ) - β * S.lam i| ≤ 1 :=
    ⟨fun i => ⌈β * S.lam i⌉, fun i => abs_le.2 ⟨by linarith [Int.le_ceil (β * S.lam i)],
      by linarith [Int.ceil_lt_add_one (β * S.lam i)]⟩⟩
  obtain ⟨k, pos, hk⟩ : ∃ k : ℕ → ℕ, (∀ i, 0 < k i) ∧ ∀ i, ϱ * S.lam i ≤ (k i : ℝ) ∧ (k i : ℝ) ≤ ϱ * S.lam i + 1 :=
    ⟨fun i => ⌊(ϱ : ℝ) * S.lam i⌋₊ + 1, fun _ => Nat.succ_pos _, fun i => by
      push_cast
      exact ⟨(Nat.lt_floor_add_one _).le, add_le_add (Nat.floor_le (by positivity)) le_rfl⟩⟩
  have hk' : ∀ i, |(k i : ℝ) - ϱ * S.lam i| ≤ 1 := fun i => abs_le.2 ⟨by linarith [(hk i).1], by linarith [(hk i).2]⟩
  have high := rep.w239747 (w213975 ha) (sub_le_self β w041845.le)
  have low := rep.w641944 (β := β + 2 * ϱ) (b := fun i => a i + k i)
    (by simpa only [add_div] using (w213975 ha).add (w213975 hk')) (by linarith)
  obtain ⟨w790841, hm, w983705⟩ := w266353 (k := k) (c := 2 * ϱ + 3) rep least a
    (S.w582702.mono fun i hi => by push_cast; linarith [(hk i).2])
  choose j hj hj' w814347 using fun i => w904800 (a i) (k i) (rep.1.fin i) (w501155 i) (pos i)
  have word := fun i => (rep.1.fin i).2 (j i)
  obtain ⟨tm, height⟩ := w385108 hm.1 w041845 word fun i =>
    (mul_le_mul_of_nonneg_right (hk i).1 (neg_nonneg.2 (S.d.nonpos _ (word i)))).trans (w814347 i)
  refine ⟨_, tm, low.trans (OrderHomClass.mono S.v500975 fun i => (y i).anti (by exact_mod_cast hj' i)),
    (OrderHomClass.mono S.v500975 fun i => (y i).anti (by exact_mod_cast (hj i).le)).trans high, fun z top e => ?_⟩
  have w305471 := (w467098 hm (fun i => ⟨hj i, hj' i⟩) hk' tm).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (sub_le_sub (w472769 high) (w472769 low))) w041845.le)
  have w994276 := (w135630 w790841 _ z).trans (mul_le_mul_of_nonneg_right w305471 dist_nonneg)
  rw [w669117] at w994276
  refine le_of_mul_le_mul_left ?_ w041845
  rw [w760293]
  linarith [w983705 z top e]

private theorem w193074.w972374 (h : S.w193074 T) (top : S.v319415.Top (P₀ R) z) : S.w760293 z T ≤ 0 := by
  have le : S.w469344 (S.v510590 T) z ≤ S.D (S.v510590 T) := top _
  rw [w760293]
  linarith [h.w316984]

private theorem w193074.w604317 (h : S.w193074 T) (z : S.X) : S.w760293 z T - w225675 z ≤ S.v201174 T := by
  have one : dist (S.v510590 T) 0 ≤ 1 := by
    refine (w626664.w225675 _).ge.trans (h.w243705 ▸ (w560912.w257955 w039234 _).trans ?_)
    exact (sq_le_one_iff₀ (w603083 _)).1 ((w560912.w626534 _).trans_le ((w560912.w021539 _).trans_eq w039234))
  have zero : S.w469344 0 z = 0 := by simpa only [w593988.zero_smul', NNReal.coe_zero, zero_mul] using w669117 0 0 z
  have w994276 := (w135630 (S.v510590 T) 0 z).trans (mul_le_of_le_one_left dist_nonneg one)
  rw [w760293]
  linarith

private theorem w831917 {T : ℕ → S.w599178} (tm : ∀ n, S.w193074 (T n)) {s : S.w226473}
    (lim : Tendsto (fun n => v560712 (S.v500975 (T n)) s) atTop (𝓝 0)) {C : ℝ} (bdd : ∀ n, -C ≤ S.v201174 (T n)) :
    ∃ V, S.w193074 V ∧ S.v500975 V = s ∧ ∀ δ, Tendsto (fun n => S.v201174 (T n)) atTop (𝓝 δ) → S.v201174 V = δ := by
  have small : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨m, top, hm⟩ := w859952 R.U R.hU (fun n i =>
      dist (S.v201174 (T n)) (S.d.deg (T n i) / (S.lam i * R.J i)) ≤ 1 / ((n : ℝ) + 1) ∧
      v560712 (T n i) (S.v651521 s i) ≤ v560712 (S.v500975 (T n)) s + 1 / ((n : ℝ) + 1)) fun n => by
    have pos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have w305471 := S.w664113.w953035 (T n) (S.v651521 s)
    rw [S.w718080] at w305471
    exact ((Metric.tendsto_nhds.1 (tm n).w239244 _ pos).mono fun i hi => (dist_comm _ _).trans_le hi.le).and
      (w305471.eventually_le_const (lt_add_of_pos_right _ pos))
  replace hm := hm.mono fun i hi => hi _ le_rfl
  have w882302 : S.w193074 fun i => T (m i) i := by
    refine ⟨fun i => (tm _).word i, C + 1, ?_⟩
    filter_upwards [hm, S.w582702, w352097.w388164 R] with i hi h₁ h₂
    have one : 1 / ((m i : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
    rw [← neg_mul, ← le_div_iff₀ (by positivity)]
    linarith [(abs_le.1 hi.1).2, bdd (m i)]
  refine ⟨_, w882302, ?_, fun δ hδ => tendsto_nhds_unique w882302.w239244 ((hδ.comp top).congr_dist ?_)⟩
  · refine (w015167 (tendsto_nhds_unique (S.w664113.w953035 _ (S.v651521 s)) ?_)).trans (S.w718080 s)
    exact squeeze_zero' (.of_forall fun _ => w678893 _ _) (hm.mono fun _ hi => hi.2)
      (by simpa only [add_zero, Function.comp_def] using (lim.add small).comp top)
  · exact squeeze_zero' (.of_forall fun _ => dist_nonneg) (hm.mono fun _ hi => hi.1) (small.comp top)

theorem w056366 (x : S.X) {β : ℝ} (hc : ContinuousAt (fun c => val ((S.v602423 x).step c)) β) {z₀ : S.X}
    (h₀ : S.v319415.Top (P₀ R) z₀) (e₀ : S.w469344 x z₀ = S.D x) : ∃ T, S.v500975 T = (S.v602423 x).step β ∧
    ∀ z, S.v319415.Top (P₀ R) z → S.w469344 x z = S.D x → S.v970510 z T := by
  have small : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have pos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose T tm low high bound using fun n => w544750 x β (pos n)
  set ε : ℕ → ℝ := fun n =>
    val ((S.v602423 x).step (β - 1 / ((n : ℝ) + 1))) - val ((S.v602423 x).step (β + 2 * (1 / ((n : ℝ) + 1))))
  have hε : Tendsto ε atTop (𝓝 0) := by
    have left := hc.tendsto.comp (by simpa only [sub_zero] using small.const_sub β)
    have right := hc.tendsto.comp (by simpa only [mul_zero, add_zero] using (small.const_mul 2).const_add β)
    simpa only [sub_self, Function.comp_def] using left.sub right
  have w305471 : ∀ n, v560712 (S.v500975 (T n)) ((S.v602423 x).step β) ≤ ε n := fun n =>
    sub_le_sub (w472769 (sup_le (high n) ((S.v602423 x).anti (by linarith [pos n]))))
      (w472769 (le_inf (low n) ((S.v602423 x).anti (by linarith [pos n]))))
  have one : ∀ n, √(ε n) ≤ 1 := fun n => Real.sqrt_le_one.2
    ((sub_le_self _ (w560912.w919790 _)).trans ((w560912.w021539 _).trans_eq w039234))
  obtain ⟨V, w882302, cls, deg⟩ := w831917 tm (squeeze_zero (fun _ => w678893 _ _) w305471 hε)
    (C := 2 * w225675 z₀) fun n => by
      linarith [(tm n).w604317 z₀, bound n z₀ h₀ e₀, mul_le_of_le_one_right (dist_nonneg : 0 ≤ w225675 z₀) (one n)]
  refine ⟨V, cls, fun z top e => ⟨w882302, ?_⟩⟩
  have root : Tendsto (fun n => √(ε n)) atTop (𝓝 0) := by simpa only [Real.sqrt_zero] using hε.sqrt
  have psi : Tendsto (fun n => S.w760293 z (T n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [mul_zero, neg_zero] using (root.const_mul (w225675 z)).neg)
      tendsto_const_nhds (fun n => bound n z top e) fun n => (tm n).w972374 top
  have w427330 : Tendsto (fun n => S.w469344 (S.v510590 (T n)) z) atTop (𝓝 (S.w469344 (S.v510590 V) z)) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (by simpa only [zero_mul] using root.mul_const (w225675 z)))
    have close : dist (S.v510590 (T n)) (S.v510590 V) ≤ √(ε n) :=
      Real.le_sqrt_of_sq_le (((tm n).w540737 w882302).trans (cls ▸ w305471 n))
    have := mul_le_mul_of_nonneg_right close (dist_nonneg : 0 ≤ w225675 z)
    exact abs_sub_le_iff.2 ⟨(w135630 _ _ z).trans this, (w135630 _ _ z).trans (dist_comm (S.v510590 V) _ ▸ this)⟩
  rw [w760293, deg _ (by simpa only [w760293, add_sub_cancel_right] using psi.sub w427330), zero_sub, neg_add_cancel]

end v232698
end w357961.w075803
