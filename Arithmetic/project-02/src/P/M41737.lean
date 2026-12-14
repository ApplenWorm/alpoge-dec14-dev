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
  linarith [w628217.w887848 ξ s z z', w628217.w168996 ξ w005195 s z']

theorem w596960 {α : Type*} {l : Filter α} (s : OnePoint K) {z : α → M.F} {y : M.F} {ξ : α → w628217 Λ M}
    {η : w628217 Λ M} (hz : Tendsto z l (𝓝 y)) (hξ : Tendsto ξ l (𝓝 η)) :
    Tendsto (fun i => w628217.v748064 s (z i) (ξ i)) l (𝓝 (w628217.v748064 s y η)) := by
  have up : Tendsto (fun i => w628217.v748064 s y η + (dist (z i) y * w225675 (ξ i) + w225675 y * dist (ξ i) η)) l
      (𝓝 (w628217.v748064 s y η + (dist y y * w225675 η + w225675 y * dist η η))) := by
    unfold w225675
    exact (((hz.dist tendsto_const_nhds).mul (hξ.dist tendsto_const_nhds)).add
      ((hξ.dist tendsto_const_nhds).const_mul _)).const_add _
  have low : Tendsto (fun i => w628217.v748064 s y η - (dist y (z i) * w225675 η + w225675 (z i) * dist η (ξ i))) l
      (𝓝 (w628217.v748064 s y η - (dist y y * w225675 η + w225675 y * dist η η))) := by
    unfold w225675
    exact (((tendsto_const_nhds.dist hz).mul_const _).add
      ((hz.dist tendsto_const_nhds).mul (tendsto_const_nhds.dist hξ))).const_sub _
  simp only [dist_self, zero_mul, mul_zero, add_zero, sub_zero] at up low
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le low up
    (fun i => by linarith [w147965 s y (z i) η (ξ i)]) fun i => by linarith [w147965 s (z i) y (ξ i) η]

theorem w826453 {α X : Type*} [MetricSpace X] [w903466 X] {l : Filter α} {x y : α → X} {a b : X}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) : Tendsto (fun i => w530770 (x i) (y i)) l (𝓝 (w530770 a b)) := by
  unfold w530770 w225675
  exact ((((hx.dist tendsto_const_nhds).pow 2).add ((hy.dist tendsto_const_nhds).pow 2)).sub
    ((hx.dist hy).pow 2)).div_const 2

variable {N : Finset (OnePoint K)} {z : ℕ → OnePoint K → M.F} {y : OnePoint K → M.F} {h : ℕ → w628217 Λ M}

theorem w342333 (H : ∀ n, w628217.w421156 N (z n) (h n)) (hz : ∀ v ∈ N, Tendsto (z · v) atTop (𝓝 (y v))) :
    CauchySeq h := by
  have sum : Tendsto (fun m : ℕ × ℕ => ∑ v ∈ N, dist (z m.1 v) (z m.2 v)) atTop (𝓝 (∑ v ∈ N, dist (y v) (y v))) :=
    tendsto_finsetSum N fun v w573381 =>
      ((hz v w573381).comp (prod_atTop_atTop_eq (α := ℕ) (β := ℕ) ▸ tendsto_fst)).dist
        ((hz v w573381).comp (prod_atTop_atTop_eq (α := ℕ) (β := ℕ) ▸ tendsto_snd))
  simp only [dist_self, Finset.sum_const_zero] at sum
  exact cauchySeq_iff_tendsto_dist_atTop_0.2
    (squeeze_zero (fun _ => dist_nonneg) (fun m => (H m.1).v591684 (H m.2)) sum)

theorem w551363 (H : ∀ n, w628217.w421156 N (z n) (h n)) (hz : ∀ v ∈ N, Tendsto (z · v) atTop (𝓝 (y v)))
    {g : w628217 Λ M} (hg : Tendsto h atTop (𝓝 g)) : w628217.w421156 N y g := by
  have le : ∀ ξ : w628217 Λ M, ξ.w106031 → w628217.w943908 N y ξ ≤ w530770 ξ g := fun ξ hξ =>
    le_of_tendsto_of_tendsto' ((tendsto_finsetSum N fun v w573381 =>
      w596960 v (hz v w573381) tendsto_const_nhds).sub_const ξ.v201174) (w826453 tendsto_const_nhds hg)
      fun n => (H n).le ξ hξ
  have dg : Tendsto (fun n => (h n).v201174) atTop (𝓝 (∑ v ∈ N, w628217.v748064 v (y v) g - w530770 g g)) := by
    refine ((tendsto_finsetSum N fun v w573381 => w596960 v (hz v w573381) hg).sub (w826453 hg hg)).congr fun n => ?_
    have := (H n).eq
    rw [w628217.w943908] at this
    rw [w206583]
    linarith
  have Dg : Tendsto (fun n => (h n).v593690) atTop (𝓝 (ENNReal.ofReal (∑ v ∈ N, w628217.v748064 v (y v) g - w530770 g g))) :=
    (ENNReal.tendsto_ofReal dg).congr fun n => ENNReal.ofReal_toReal (H n).fin
  have w241212 := (g.w396319 h hg).trans_eq Dg.liminf_eq
  have fin : g.w106031 := ne_top_of_le_ne_top ENNReal.ofReal_ne_top w241212
  have w350803 : g.v201174 ≤ ∑ v ∈ N, w628217.v748064 v (y v) g - w530770 g g :=
    ENNReal.toReal_le_of_le_ofReal (ge_of_tendsto' dg fun n => ENNReal.toReal_nonneg) w241212
  refine ⟨fin, le, le_antisymm ((le g fin).trans_eq (w206583 g)) ?_⟩
  rw [w628217.w943908, ← w206583]
  linarith

omit [Infinite K] in
theorem w749539 (f : ℕ) (s : OnePoint K) : Λ.up (f + 1) s = Λ.up f (Λ.up 1 s) := by
  cases s <;> rfl

omit [Infinite K] in
theorem w972818 (s : OnePoint K) : Λ.up 0 s = s := by
  cases s <;> rfl

omit [Infinite K] in
theorem w920938 (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by simp [w143928.Q, pow_succ']

omit [Infinite K] in
theorem w594712 (f : ℕ) : Function.Injective (Λ.v485831 f) := Function.LeftInverse.injective (Λ.w463702 f)

theorem w881330 (f : ℕ) (ξ : w628217 Λ M) (s : OnePoint K) : (w628217.v254319^[f] ξ).v892529 s = ξ.v892529 (Λ.up f s) := by
  induction f generalizing s with
  | zero => rw [w972818, Function.iterate_zero_apply]
  | succ f ih => rw [Function.iterate_succ_apply', w628217.w654918, ih, w749539 f]

theorem w590257 (f : ℕ) (ξ η : w628217 Λ M) (s : OnePoint K) (x : M.F) :
    w530770 (w628217.v254319^[f] ξ) (w628217.v254319^[f] η) = w530770 ξ η ∧ (w628217.v254319^[f] ξ).v593690 = Λ.Q f * ξ.v593690 ∧
      w628217.v748064 s (Λ.Q f • x) (w628217.v254319^[f] ξ) = Λ.Q f * w628217.v748064 (Λ.up f s) x ξ := by
  induction f generalizing s with
  | zero => simp [w143928.Q, w972818]
  | succ f ih =>
    obtain ⟨h₁, h₂, h₃⟩ := w628217.w577112 (w628217.v254319^[f] ξ) (w628217.v254319^[f] η) s (Λ.Q f • x)
    obtain ⟨k₁, k₂, k₃⟩ := ih (Λ.up 1 s)
    simp only [Function.iterate_succ_apply', w920938, mul_smul, w749539 f]
    rw [h₁, h₂, h₃, k₁, k₂, k₃]
    push_cast
    exact ⟨rfl, (mul_assoc ..).symm, (mul_assoc ..).symm⟩

variable [DecidableEq (OnePoint K)]

theorem w075389 {s : OnePoint K} (hs : s ∉ N) {y' : OnePoint K → M.F} (e : ∀ v ∈ N, y' v = y v) (ξ : w628217 Λ M) :
    w628217.w943908 (insert s N) y' ξ = w628217.v748064 s (y' s) ξ + w628217.w943908 N y ξ := by
  rw [w628217.w943908, w628217.w943908, Finset.sum_insert hs, Finset.sum_congr rfl fun v w573381 => congrArg (w628217.v748064 v · ξ) (e v w573381),
    add_sub_assoc]

theorem w730833 (f : ℕ) (N : Finset (OnePoint K)) (y : OnePoint K → M.F) (ξ : w628217 Λ M) :
    w628217.w943908 (N.image (Λ.v485831 f)) (fun v => Λ.Q f • y (Λ.up f v)) (w628217.v254319^[f] ξ) = Λ.Q f * w628217.w943908 N y ξ := by
  have con := fun s x => (w590257 f ξ ξ s x).2.2
  simp only [w628217.w943908, w628217.v201174, (w590257 f ξ ξ OnePoint.infty 0).2.1, con, ENNReal.toReal_mul,
    ENNReal.coe_toReal, Finset.sum_image (w594712 f).injOn, w143928.w463702, mul_sub, Finset.mul_sum]

theorem w181732 (f : ℕ) {g : w628217 Λ M}
    (H : w628217.w421156 (N.image (Λ.v485831 f)) (fun v => Λ.Q f • y (Λ.up f v)) (Λ.Q f • w628217.v254319^[f] g)) :
    w628217.w421156 N y g := by
  have Q : (0 : ℝ) < Λ.Q f := Λ.w955518 f
  have spec := fun ξ η : w628217 Λ M => w590257 f ξ η OnePoint.infty 0
  have fin : ∀ ξ : w628217 Λ M, (w628217.v254319^[f] ξ).w106031 ↔ ξ.w106031 := fun ξ => by
    simp [w628217.w106031, (spec ξ ξ).2.1, ENNReal.mul_eq_top, (Λ.w955518 f).ne']
  refine ⟨(fin g).1 ?_, fun ξ hξ => ?_, ?_⟩
  · simpa [← mul_smul, (Λ.w955518 f).ne'] using H.fin.smul (Λ.Q f)⁻¹
  · have := H.le _ ((fin ξ).2 hξ)
    rw [w730833, w659468, (spec ξ g).1] at this
    exact le_of_mul_le_mul_left this Q
  · have := H.eq
    rw [w628217.w443476, w730833, ← w206583, w335579, (spec g g).1, w206583, mul_assoc] at this
    exact mul_left_cancel₀ Q.ne' (mul_left_cancel₀ Q.ne' this)

end w359520
end w904492
end w357961
