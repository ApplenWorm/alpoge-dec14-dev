import P.M91059

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open w341306 w341306.w776185

namespace w675311.w776185
open w468266

theorem w780375 : v285448 → w839599 := by
  intro H n V _ _ _ G Z K m c A χ κ J hp hκ w513829
  have w942729 : ∀ l, w091285 (c l) := fun l => ((H.D1 n Z).1 _ (hp.w499379 l)).1
  have t1 : ∀ l, v359570 (A l) (v881710 V (χ l)) := fun l => w917440 (hp.test l)
  have w627172 : ∀ l, v359570 (A l) (w293545 G (χ l)) := fun l => w608834 (hp.test l)
  choose C0 p0 h0 using fun l => H.w847787 n V G Z K (c l) (A l) _ _ (w942729 l) (hp.sub l) (t1 l) (t1 l)
  choose C1 p1 h1 using fun l => H.w847787 n V G Z K (c l) (A l) _ _ (w942729 l) (hp.sub l) (w627172 l) (t1 l)
  choose w171972 p2 h2 using fun l => H.w847787 n V G Z K (c l) (A l) _ _ (w942729 l) (hp.sub l) (t1 l) (w627172 l)
  have tm := fun k => w081638 H G hκ (v874003 k)
  choose w214124 n0 e0 using fun k l => h0 l _ 1 zero_le_one (tm k)
  choose w778853 n1 e1 using fun k l => h1 l _ 1 zero_le_one (tm k)
  choose w468464 w570428 e2 using fun k l => h2 l _ 1 zero_le_one (tm k)
  have dX := fun k l u => w121122 H K (w942729 l) (hp.sub l) (hp.test l) (t1 l) (w082931 (tm k)) (e0 k l u)
  refine ⟨⟨∑ l, (C1 l * 1 + w171972 l * 1), fun k u => ?_⟩, fun k => ?_⟩
  · obtain ⟨C, h5⟩ := H.w248003.2 n V G κ hκ
    have e : ∀ l, K.d (w214124 k l u) - w214124 k l (K.d u) = (w778853 k l + w468464 k l) u := fun l => K.inj (by
      rw [map_sub, ContinuousLinearMap.add_apply, map_add, dX, e0, e1, e2,
        w707809 (F := fun f => G.w544493 (w228493 κ (1 / ((k : ℝ) + 1)) f)) (F₁ := fun f => w228493 κ (1 / ((k : ℝ) + 1)) (G.w544493 f))
          (h5 _ (v874003 k) _ _ (w471416 H K (w942729 l) (hp.sub l) (t1 l) u)).2.2.2.2.2.1,
        w904813 H K (w942729 l) (hp.sub l) (hp.test l) (w082931 (tm k))]
      abel)
    change ‖K.d (J k u) - J k (K.d u)‖ ≤ _
    rw [w524077 K w513829 (e0 k), w524077 K w513829 (e0 k), map_sum, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun l _ => e l,
      ← ContinuousLinearMap.sum_apply]
    exact ContinuousLinearMap.le_of_opNorm_le _ (norm_sum_le_of_le _ fun l _ => norm_add_le_of_le (n1 k l) (w570428 k l)) u
  · obtain ⟨C, w911673⟩ := (H.E6 n V G κ hκ).2 _ (v874003 k)
    choose w441309 w074350 w694113 using fun l => h0 l _ _ (abs_nonneg C) (w855976 (G := G) H (w082931 (tm k)) fun A f hf => (w911673 A f hf).1)
    refine ⟨‖∑ l, (w441309 l + w778853 k l)‖, fun u => ?_⟩
    have e : ∀ l, K.d (w214124 k l u) = (w441309 l + w778853 k l) u := fun l => K.inj (by
      rw [ContinuousLinearMap.add_apply, map_add, dX, w694113, e1])
    change ‖K.d (J k u)‖ ≤ _
    rw [w524077 K w513829 (e0 k), map_sum, Finset.sum_congr rfl fun l _ => e l, ← ContinuousLinearMap.sum_apply]
    exact ContinuousLinearMap.le_opNorm _ u

end w675311.w776185
