module
public import P.M95702

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
namespace w359520
variable {K : Type} [Field K] [Infinite K] {Λ : w143928 K} {M : w322504.{0} K}

theorem w147965 (s : OnePoint K) (z z' : M.F) (ξ w005195 : w628217 Λ M) :
    w628217.v748064 s z ξ - w628217.v748064 s z' w005195 ≤ dist z z' * w225675 ξ + w225675 z' * dist ξ w005195 := by
  have h₁ := w628217.w887848 ξ s z z'
  have h₂ := w628217.w168996 ξ w005195 s z'
  linarith

theorem w596960 {α : Type*} {l : Filter α} (s : OnePoint K) {z : α → M.F} {y : M.F} {ξ : α → w628217 Λ M}
    {η : w628217 Λ M} (hz : Tendsto z l (𝓝 y)) (hξ : Tendsto ξ l (𝓝 η)) :
    Tendsto (fun i => w628217.v748064 s (z i) (ξ i)) l (𝓝 (w628217.v748064 s y η)) := by
  have w833574 : Tendsto (fun i => dist (z i) y) l (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 hz
  have w173161 : Tendsto (fun i => dist (ξ i) η) l (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 hξ
  have nz : Tendsto (fun i => w225675 (z i)) l (𝓝 (w225675 y)) := hz.dist tendsto_const_nhds
  have w844367 : Tendsto (fun i => w225675 (ξ i)) l (𝓝 (w225675 η)) := hξ.dist tendsto_const_nhds
  have hb : Tendsto (fun i => dist (z i) y * (w225675 (ξ i) + w225675 η) + (w225675 (z i) + w225675 y) * dist (ξ i) η) l
      (𝓝 0) := by
    simpa using (w833574.mul (w844367.add tendsto_const_nhds)).add ((nz.add tendsto_const_nhds).mul w173161)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hb)
  have a := w147965 s (z i) y (ξ i) η
  have b := w147965 s y (z i) η (ξ i)
  rw [dist_comm y, dist_comm η] at b
  have := w603083 (ξ i)
  have := w603083 η
  have := w603083 (z i)
  have := w603083 y
  have := dist_nonneg (x := z i) (y := y)
  have := dist_nonneg (x := ξ i) (y := η)
  rw [Real.dist_eq, abs_le]
  constructor <;> nlinarith

theorem w826453 {α X : Type*} [MetricSpace X] [w903466 X] {l : Filter α} {x y : α → X} {a b : X}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) : Tendsto (fun i => w530770 (x i) (y i)) l (𝓝 (w530770 a b)) :=
      by
  unfold w530770 w225675
  exact ((((hx.dist tendsto_const_nhds).pow 2).add ((hy.dist tendsto_const_nhds).pow 2)).sub
    ((hx.dist hy).pow 2)).div_const 2

variable {N : Finset (OnePoint K)} {z : ℕ → OnePoint K → M.F} {y : OnePoint K → M.F} {h : ℕ → w628217 Λ M}

theorem w342333 (H : ∀ n, w628217.w421156 N (z n) (h n)) (hz : ∀ v ∈ N, Tendsto (z · v) atTop (𝓝 (y v))) :
    CauchySeq h := by
  set F : ℕ → ℝ := fun n => ∑ v ∈ N, dist (z n v) (y v)
  have hF : Tendsto F atTop (𝓝 0) := by
    simpa using tendsto_finsetSum N fun v w573381 => tendsto_iff_dist_tendsto_zero.1 (hz v w573381)
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hF.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨n₀, fun n hn => ?_⟩
  have hd : dist (h n) (h n₀) ≤ F n + F n₀ := by
    refine ((H n).v591684 (H n₀)).trans ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => (dist_triangle _ _ _).trans (by rw [dist_comm (y v)])
  linarith [hn₀ n hn, hn₀ n₀ le_rfl]

theorem w551363 (H : ∀ n, w628217.w421156 N (z n) (h n)) (hz : ∀ v ∈ N, Tendsto (z · v) atTop (𝓝 (y v)))
    {g : w628217 Λ M} (hg : Tendsto h atTop (𝓝 g)) : w628217.w421156 N y g := by
  have hle : ∀ ξ : w628217 Λ M, ξ.w106031 → w628217.w943908 N y ξ ≤ w530770 ξ g := fun ξ hξ =>
    le_of_tendsto_of_tendsto'
      ((tendsto_finsetSum N fun v w573381 => w596960 v (hz v w573381) tendsto_const_nhds).sub_const ξ.v201174)
      (w826453 tendsto_const_nhds hg) fun n => (H n).le ξ hξ
  set L := ∑ v ∈ N, w628217.v748064 v (y v) g - w225675 g ^ 2
  have w375690 : Tendsto (fun n => (h n).v201174) atTop (𝓝 L) := by
    refine ((tendsto_finsetSum N fun v w573381 => w596960 v (hz v w573381) hg).sub
      ((hg.dist tendsto_const_nhds).pow 2)).congr fun n => ?_
    have := (H n).eq
    unfold w628217.w943908 w225675 at this
    linarith
  have hL : 0 ≤ L := ge_of_tendsto' w375690 fun n => ENNReal.toReal_nonneg
  have hD : Tendsto (fun n => (h n).v593690) atTop (𝓝 (ENNReal.ofReal L)) :=
    (ENNReal.tendsto_ofReal w375690).congr fun n => ENNReal.ofReal_toReal (H n).fin
  have w977443 : g.v593690 ≤ ENNReal.ofReal L := (w628217.w396319 g h hg).trans_eq hD.liminf_eq
  have fin : g.w106031 := ne_top_of_le_ne_top ENNReal.ofReal_ne_top w977443
  have hgd : g.v201174 ≤ L := ENNReal.toReal_le_of_le_ofReal hL w977443
  refine ⟨fin, hle, le_antisymm ((hle g fin).trans_eq (w206583 g)) ?_⟩
  delta w628217.w943908
  linarith

omit [Infinite K] in
theorem w749539 (f : ℕ) (s : OnePoint K) : Λ.up (f + 1) s = Λ.up f (Λ.up 1 s) := by
  cases s <;> rfl

omit [Infinite K] in
theorem w972818 (s : OnePoint K) : Λ.up 0 s = s := by
  cases s <;> rfl

omit [Infinite K] in
theorem w920938 (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by
  unfold w143928.Q
  push_cast
  ring

omit [Infinite K] in
theorem w594712 (f : ℕ) : Function.Injective (Λ.v485831 f) := fun a b hab => by
  rw [← Λ.w463702 f a, hab, Λ.w463702]

theorem w881330 (f : ℕ) (ξ : w628217 Λ M) (s : OnePoint K) : (w628217.v254319^[f] ξ).v892529 s = ξ.v892529 (Λ.up f s) :=
  by
  induction f generalizing s with
  | zero => rw [Function.iterate_zero_apply, w972818]
  | succ f ih => rw [Function.iterate_succ_apply', w628217.w654918, ih, w749539 f s]

theorem w590257 (f : ℕ) (ξ η : w628217 Λ M) (s : OnePoint K) (x : M.F) :
    w530770 (w628217.v254319^[f] ξ) (w628217.v254319^[f] η) = w530770 ξ η ∧ (w628217.v254319^[f] ξ).v593690 = Λ.Q f * ξ.v593690 ∧
      w628217.v748064 s (Λ.Q f • x) (w628217.v254319^[f] ξ) = Λ.Q f * w628217.v748064 (Λ.up f s) x ξ := by
  induction f generalizing s with
  | zero => simp [w143928.Q, w972818]
  | succ f ih =>
    obtain ⟨w674330, d1, c1⟩ := ih (Λ.up 1 s)
    obtain ⟨w399631, d2, c2⟩ := w628217.w577112 (w628217.v254319^[f] ξ) (w628217.v254319^[f] η) s (Λ.Q f • x)
    simp only [Function.iterate_succ_apply']
    refine ⟨w399631.trans w674330, ?_, ?_⟩
    · rw [d2, d1, w920938]
      push_cast
      ring
    · rw [w920938, mul_smul, c2, c1, w749539 f s]
      push_cast
      ring

variable [DecidableEq (OnePoint K)]

theorem w075389 {s : OnePoint K} (hs : s ∉ N) {y' : OnePoint K → M.F} (e : ∀ v ∈ N, y' v = y v) (ξ : w628217 Λ M) :
    w628217.w943908 (insert s N) y' ξ = w628217.v748064 s (y' s) ξ + w628217.w943908 N y ξ := by
  have : ∑ v ∈ N, w628217.v748064 v (y' v) ξ = ∑ v ∈ N, w628217.v748064 v (y v) ξ :=
    Finset.sum_congr rfl fun v w573381 => by rw [e v w573381]
  delta w628217.w943908
  rw [Finset.sum_insert hs, this]
  ring

theorem w730833 (f : ℕ) (N : Finset (OnePoint K)) (y : OnePoint K → M.F) (ξ : w628217 Λ M) :
    w628217.w943908 (N.image (Λ.v485831 f)) (fun v => Λ.Q f • y (Λ.up f v)) (w628217.v254319^[f] ξ) = Λ.Q f * w628217.w943908 N y ξ :=
      by
  have hc : ∀ v, w628217.v748064 (Λ.v485831 f v) (Λ.Q f • y (Λ.up f (Λ.v485831 f v))) (w628217.v254319^[f] ξ) =
      Λ.Q f * w628217.v748064 v (y v) ξ := fun v => by
    rw [(w590257 f ξ ξ _ _).2.2, Λ.w463702]
  have hd : (w628217.v254319^[f] ξ).v201174 = Λ.Q f * ξ.v201174 := by
    show ((w628217.v254319^[f] ξ).v593690).toReal = (Λ.Q f : ℝ) * ξ.v593690.toReal
    rw [(w590257 f ξ ξ OnePoint.infty 0).2.1, ENNReal.toReal_mul, ENNReal.coe_toReal]
  delta w628217.w943908
  simp only [Finset.sum_image fun a _ b _ hab => w594712 f hab, hc, hd, ← Finset.mul_sum]
  ring

theorem w181732 (f : ℕ) {g : w628217 Λ M}
    (H : w628217.w421156 (N.image (Λ.v485831 f)) (fun v => Λ.Q f • y (Λ.up f v)) (Λ.Q f • w628217.v254319^[f] g)) :
    w628217.w421156 N y g := by
  have hQ : (0 : ℝ) < Λ.Q f := by exact_mod_cast Λ.w955518 f
  have w105040 : ∀ ξ : w628217 Λ M, (w628217.v254319^[f] ξ).v593690 = Λ.Q f * ξ.v593690 :=
    fun ξ => (w590257 f ξ ξ OnePoint.infty 0).2.1
  have w254702 : ∀ ξ : w628217 Λ M, w225675 (w628217.v254319^[f] ξ) = w225675 ξ := fun ξ => by
    have := (w590257 f ξ ξ OnePoint.infty 0).1
    rw [w206583, w206583] at this
    exact (pow_left_inj₀ (w603083 _) (w603083 _) two_ne_zero).1 this
  have fin : g.w106031 := by
    intro htop
    have h1 : (Λ.Q f • w628217.v254319^[f] g).v593690 ≠ ∞ := H.fin
    simp [w628217.w366098, w105040, htop, (Λ.w955518 f).ne'] at h1
  refine ⟨fin, fun ξ hξ => ?_, ?_⟩
  · have h1 := H.le _ (by show _ ≠ ∞; rw [w105040]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top hξ)
    rw [w730833, w659468, (w590257 f ξ g OnePoint.infty 0).1] at h1
    exact le_of_mul_le_mul_left h1 hQ
  · have h1 := H.eq
    rw [w628217.w443476, w730833, w889675, w254702] at h1
    have h2 : (Λ.Q f : ℝ) * (Λ.Q f * w628217.w943908 N y g) = Λ.Q f * (Λ.Q f * w225675 g ^ 2) := by
      rw [h1]
      ring
    exact mul_left_cancel₀ hQ.ne' (mul_left_cancel₀ hQ.ne' h2)

end w359520
end w904492
end w357961
