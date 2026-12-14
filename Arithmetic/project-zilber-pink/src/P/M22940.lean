module

public import P.M00617

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803
open w903466

structure w407354 {X Y : Type*} [w593988 X] [MetricSpace Y] [w903466 Y] (ι : X → Y) : Prop where
  w530770 : ∀ x z, w903466.w530770 (ι x) (ι z) = w530770 x z

namespace w407354
variable {X Y : Type*} [w593988 X] [MetricSpace Y] [w903466 Y] [v767560 Y] {ι : X → Y}
  (h : w407354 ι)
include h

omit [v767560 Y] in
theorem w803044 (x : X) : w903466.w225675 (ι x) ^ 2 = w593988.w530770 x x := by
  rw [← w903466.w206583, h.w530770]
omit [v767560 Y] in
theorem w225675 (x : X) : w903466.w225675 (ι x) = w225675 x := by
  rw [← sq_eq_sq₀ (w903466.w603083 _) dist_nonneg, h.w803044, w593988.w803044]
omit [v767560 Y] in
theorem v851367 (x z : X) : dist (ι x) (ι z) = dist x z := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, w903466.v758105, w593988.w375710, h.w803044,
    h.w803044, h.w530770]
omit [v767560 Y] in
theorem v665726 : ι 0 = 0 := by
  rw [← w903466.w196176, h.w225675]
  exact dist_self _
theorem smul (t : ℝ≥0) (x : X) : ι (t • x) = t • ι x := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff, w903466.v758105, w903466.w889675, w903466.w659468]
  simp only [mul_pow, h.w803044, h.w530770, w593988.w335579, w593988.w760490]
  ring
theorem box (x z : X) : ι (x ⊞ z) = ι x ⊞₂ ι z := by
  have w570428 : w903466.w225675 (ι x ⊞₂ ι z) ^ 2 = w593988.w530770 (x ⊞ z) (x ⊞ z) := by
    rw [w903466.w909958, h.w803044, h.w803044, h.w530770, w593988.w666272]
  refine w903466.w966426 ?_ ?_
  · exact (sq_le_sq₀ (w903466.w603083 _) (w903466.w603083 _)).1 (by rw [w570428, h.w803044])
  · rw [w570428, h.w530770, h.w530770]
    linarith [w593988.w445646 x x z, w593988.w445646 z x z, w593988.w666272 x z,
      w593988.w044525 (x ⊞ z) x, w593988.w044525 (x ⊞ z) z, w593988.w044525 z x]
end w407354

namespace v232698
variable {R : w913560} {S : v232698 R} {u : ℕ → ℕ} (P : S.d.w157387 R.U u S.lam)

theorem w139672 {x z : S.w769829} {c c' : ℕ} {y y' : ℕ → S.A.M.F} (h : S.v208099 y x) (h' : S.v208099 y' z)
    (sl : S.A.w493815 S.lam c y) (sl' : S.A.w493815 S.lam c' y') :
    dist (P.cls y) (P.cls y') = dist x z := by
  refine tendsto_nhds_unique ?_ (h.w844922 h')
  simpa using P.w723690 _ y y' 1 (w194386.w729977 sl (le_max_left c c'))
    (w194386.w729977 sl' (le_max_right c c'))
theorem w505266 : ∃ ι : S.X → w560912 P.𝔏, w407354 ι ∧ (∀ x, (ι x).w219048 = ι x) ∧
    ∀ (x : S.X) c y, S.v208099 y x.1 → S.A.w493815 S.lam c y → ι x = P.cls y := by
  set D : Set S.X := ⋃ a, S.v832321 a
  have ex : ∀ d : D, ∃ c y, S.v208099 y d.1.1 ∧ S.A.w493815 S.lam c y := fun d =>
    let ⟨c, y, _, _, hy, _, _, _, sl, _⟩ := w039844 d.2 d.2; ⟨c, y, hy, sl⟩
  choose c q hq w721173 using ex
  have hu : UniformContinuous fun d : D => P.cls (q d) := (Isometry.of_dist_eq fun d d' : D =>
    w139672 P (hq d) (hq d') (w721173 d) (w721173 d')).uniformContinuous
  have hi := isUniformInducing_val D
  have hr := S.w601312.denseRange_val
  obtain ⟨ι, hc, hι⟩ : ∃ ι : S.X → w560912 P.𝔏, Continuous ι ∧ ∀ d : D, ι d = P.cls (q d) :=
    ⟨_, (uniformContinuous_uniformly_extend hi hr hu).continuous, uniformly_extend_of_ind hi hr hu⟩
  have key : ∀ (x : S.X) c y, S.v208099 y x.1 → S.A.w493815 S.lam c y → ι x = P.cls y :=
    fun x c y hy sl => (hι ⟨x, w090323 hy sl⟩).trans
      (dist_eq_zero.1 ((w139672 P (hq _) hy (w721173 _) sl).trans (dist_self _)))
  refine ⟨ι, ⟨fun x z => ?_⟩, fun x => ?_, key⟩
  · refine w421633 (f := fun w : S.X × S.X => w903466.w530770 (ι w.1) (ι w.2)) ?_
      w593988.w491093 ?_ x z
    · exact w903466.w491093.comp ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd))
    · intro x z c y y' hy hy' sl sl'
      simp only [key x c y hy sl, key z c y' hy' sl']
      exact tendsto_nhds_unique (P.w814368 c y y' sl sl') (hy.w826453 hy')
  · have hm : (ι x).v463997 = 0 := by
      refine w267222 (f := fun w => (ι w).v463997) ?_ continuous_const ?_ x
      · exact (w903466.w491093.comp (continuous_const.prodMk hc)).congr fun w =>
          (w560912.w120078 1 _).trans (one_mul _)
      · intro x c y hy sl
        simp only [key x c y hy sl]
        exact tendsto_nhds_unique (P.w597634 c y sl) hy.1.mean.tendsto_div_nhds_zero
    rw [w560912.w219048, hm, neg_zero, w560912.w352774]
end v232698

end w357961.w075803
