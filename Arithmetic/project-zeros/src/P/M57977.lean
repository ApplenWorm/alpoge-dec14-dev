module

public import P.M80717

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace w357961
namespace w560912
open w919496

private theorem w931939 {L : Type*} [w694147 L] (p q : L) : val p ≤ val q + rel p q := by
  have := w472769 (inf_le_right : p ⊓ q ≤ q); unfold rel; linarith

variable {L : Type*} [w694147 L] (hm : v296260 L = 1)
include hm

theorem w283517 (x y : w560912 L) {a b : ℝ} (h : b ≤ a) :
    (a - b) * rel (x.step a) (y.step b) ≤ dist x y := by
  have hi := w685910 x y
  have w167635 : ∀ c ∈ Icc b a, rel (x.step a) (y.step b) ≤ rel (x.step c) (y.step c) :=
    fun c hc => (w473026 (x.anti hc.2) _).trans (w895721 _ (y.anti hc.1))
  calc (a - b) * rel (x.step a) (y.step b) = ∫ _ in Icc b a, rel (x.step a) (y.step b) := by
        simp [Real.volume_real_Icc_of_le h]
    _ ≤ ∫ c in Icc b a, rel (x.step c) (y.step c) :=
        setIntegral_mono_on (integrableOn_const (by simp)) hi.integrableOn measurableSet_Icc w167635
    _ ≤ ∫ c, rel (x.step c) (y.step c) :=
        setIntegral_le_integral hi (Eventually.of_forall fun c => w858848 _ _)
    _ ≤ dist x y := w756970 hm x y

variable {I : Type*} {l : Filter I} {x : I → w560912 L} {y : w560912 L} (h : Tendsto x l (𝓝 y))
include h

theorem w043891 {a b : ℝ} (lt : b < a) :
    Tendsto (fun i => rel ((x i).step a) (y.step b)) l (𝓝 0) ∧
      Tendsto (fun i => rel (y.step a) ((x i).step b)) l (𝓝 0) := by
  have hd : Tendsto (fun i => dist (x i) y / (a - b)) l (𝓝 0) := by
    simpa using (tendsto_iff_dist_tendsto_zero.1 h).div_const (a - b)
  have hab : 0 < a - b := sub_pos.2 lt
  refine ⟨squeeze_zero (fun _ => w858848 _ _) (fun i => ?_) hd,
    squeeze_zero (fun _ => w858848 _ _) (fun i => ?_) hd⟩
  · rw [le_div_iff₀ hab, mul_comm]; exact w283517 hm _ _ lt.le
  · rw [le_div_iff₀ hab, mul_comm, dist_comm]; exact w283517 hm _ _ lt.le

theorem w222261 [l.NeBot] {G : ℝ → ℝ} (cont : Continuous G)
    (lim : ∀ b, Tendsto (fun i => val ((x i).step b)) l (𝓝 (G b))) (b : ℝ) :
    val (y.step b) = G b := by
  have up : ∀ c d, c < d → val (y.step d) ≤ G c := fun c d hcd =>
    le_of_tendsto_of_tendsto' tendsto_const_nhds
      (by simpa using (lim c).add (w043891 hm h hcd).2)
      fun i => w931939 _ _
  have w807418 : ∀ c d, c < d → G d ≤ val (y.step c) := fun c d hcd =>
    le_of_tendsto_of_tendsto' (lim d)
      (by simpa using tendsto_const_nhds.add (w043891 hm h hcd).1)
      fun i => w931939 _ _
  apply le_antisymm
  · exact ge_of_tendsto (cont.tendsto b |>.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall (s := Iio b) fun c hc => up c b hc)
  · exact le_of_tendsto (cont.tendsto b |>.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall (s := Ioi b) fun d hd => w807418 b d hd)

theorem w809860 {b : ℝ} (cont : ContinuousAt (fun c => val (y.step c)) b) :
    Tendsto (fun i => v560712 ((x i).step b) (y.step b)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, w943137⟩ := Metric.continuousAt_iff.1 cont (ε / 4) (by positivity)
  have w305471 : ∀ c, |c - b| < δ → |val (y.step c) - val (y.step b)| < ε / 4 := fun c hc => by
    simpa [Real.dist_eq] using w943137 (by simpa [Real.dist_eq] using hc)
  have h1 := w305471 (b - δ / 2) (by rw [abs_lt]; constructor <;> linarith)
  have h2 := w305471 (b + δ / 2) (by rw [abs_lt]; constructor <;> linarith)
  have e1 := (w043891 hm h (a := b) (b := b - δ / 2) (by linarith)).1
  have e2 := (w043891 hm h (a := b + δ / 2) (b := b) (by linarith)).2
  filter_upwards [(tendsto_order.1 e1).2 (ε / 4) (by positivity),
    (tendsto_order.1 e2).2 (ε / 4) (by positivity)] with i r1 r2
  have t1 := w668624 ((x i).step b) (y.step (b - δ / 2)) (y.step b)
  have t2 := w668624 (y.step b) (y.step (b + δ / 2)) ((x i).step b)
  have s1 : rel (y.step (b - δ / 2)) (y.step b) = val (y.step (b - δ / 2)) - val (y.step b) := by
    rw [w759258, sup_eq_left.2 (y.anti (by linarith))]
  have s2 : rel (y.step b) (y.step (b + δ / 2)) = val (y.step b) - val (y.step (b + δ / 2)) := by
    rw [w759258, sup_eq_left.2 (y.anti (by linarith))]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (w678893 _ _), w189959]
  rw [abs_lt] at h1 h2
  linarith

end w560912
end w357961
