import P.M91059

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open w341306 w341306.w776185

namespace w675311.w776185
open w468266

theorem w368712 : v285448 → w547575 := by
  intro H n V _ _ _ G Z K m c A χ κ J hp hκ w513829
  have w942729 : ∀ l, w091285 (c l) := fun l => ((H.D1 n Z).1 _ (hp.w499379 l)).1
  have t1 : ∀ l, v359570 (A l) (v881710 V (χ l)) := fun l => w917440 (hp.test l)
  have w627172 : ∀ l, v359570 (A l) (w293545 G (χ l)) := fun l => w608834 (hp.test l)
  choose C0 p0 h0 using fun l => H.w847787 n V G Z K (c l) (A l) _ _ (w942729 l) (hp.sub l) (t1 l) (t1 l)
  intro b hb
  obtain ⟨a, w537118, ac⟩ := (H.w655658 n V G Z K).2.2.2.1 b hb
  have d3 := fun l y hy => (((H.w033410 n V G Z).2.1 (c l) (w942729 l) y hy).1 a)
  choose B β tβ eβ using fun l => (H.w799655.2 n (V →L[ℂ] V) (A l) (c l).target (G.w745287 a (c l)) (hp.test l).1 (c l).open_target (hp.sub l)
    fun y hy => ((d3 l y hy).1 w537118).contDiffWithinAt).1
  choose C1 p1 h1 using fun l => H.w847787 n V G Z K (c l) (A l) _ _ (w942729 l) (hp.sub l) (w713165 (w627172 l) (tβ l).2.1).1 (t1 l)
  choose w171972 p2 h2 using fun l => H.w847787 n V G Z K (c l) (A l) _ _ (w942729 l) (hp.sub l) (w627172 l) (w713165 (t1 l) (tβ l).2.1).2
  choose C w911673 using fun l => (H.E6 n V G κ hκ).1 (B l) (β l) (tβ l)
  refine ⟨∑ l, (C0 l * |C l| + C1 l * 1 + w171972 l * 1), fun k u => ?_⟩
  have tm := w081638 H G hκ (v874003 k)
  have w911673 := fun l => w911673 l _ (v874003 k)
  have w513829 := @w524077 _ _ _ _ _ _ K _ _ _ _ _ w513829 k
  generalize (w228493 κ (1 / ((k : ℝ) + 1)) : (E n → V) → E n → V) = M at tm w911673 w513829
  have lF : ∀ l, w900565 fun f y => β l y (M f y) - M (fun z => β l z (f z)) y := fun l A f hf => by
    obtain ⟨⟨D, hD⟩, -, lin⟩ := tm A f hf
    obtain ⟨⟨D', hD'⟩, -, w976354⟩ := tm _ _ (w039035 (tβ l) hf.2.1)
    refine ⟨⟨_, w834654 (w039035 (tβ l) hD.2.1) hD'⟩, fun A' f' t hf' => ?_⟩
    have : (fun z => β l z ((t • f + f') z)) = t • (fun z => β l z (f z)) + fun z => β l z (f' z) := by
      funext z
      simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul]
    funext y
    change β l y (M (t • f + f') y) - M (fun z => β l z ((t • f + f') z)) y = _
    rw [this, lin A' f' t hf', w976354 _ _ t (w039035 (tβ l) hf'.2.1)]
    simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul, smul_sub]
    abel
  choose w214124 n0 e0 using fun l => h0 l _ 1 zero_le_one tm
  choose w778853 n1 e1 using fun l => h1 l _ 1 zero_le_one tm
  choose w468464 w570428 e2 using fun l => h2 l _ 1 zero_le_one tm
  choose w441309 w074350 w694113 using fun l => h0 l _ _ (abs_nonneg (C l)) (w855976 (G := G) H (lF l) (w911673 l))
  have sp : ∀ l α, w238708 G (c l) α (fun f y => β l y (M f y)) (v881710 V (χ l)) (K.ι u) =
      w238708 G (c l) α (fun f y => β l y (M f y) - M (fun z => β l z (f z)) y) (v881710 V (χ l)) (K.ι u) +
        w238708 G (c l) α (fun f => M fun z => β l z (f z)) (v881710 V (χ l)) (K.ι u) := fun l α =>
    w908129 (funext fun y => (sub_add_cancel _ _).symm)
  have w087246 : ∀ l, K.ι (b (w214124 l u)) = w238708 G (c l) (v881710 V (χ l)) (fun f y => β l y (M f y)) (v881710 V (χ l)) (K.ι u) := fun l => by
    funext x
    rw [ac, e0]
    unfold w238708 w451715.ext
    by_cases h : x ∈ (c l).source
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      by_cases hx : c l x ∈ A l
      · have g2 := H.G2 n V G
        have one : G.Γ (w255332 (c l) (c l x)) * G.Γ (toP (c l) (c l x)) = 1 := by
          rw [← g2.2.1, ((H.D1 n Z).2.2.1 (c l) (w942729 l) _ (hp.sub l hx)).1, g2.1]
        have : G.Γ (w255332 (c l) (c l x)) * β l (c l x) = a x * G.Γ (w255332 (c l) (c l x)) := by
          rw [eβ l _ hx, w451715.w745287, (c l).left_inv h, ← mul_assoc, ← mul_assoc, one, one_mul]
        simp only [v881710, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, ContinuousLinearMap.map_smul_of_tower]
        rw [← ContinuousLinearMap.mul_apply (a x), ← this, ContinuousLinearMap.mul_apply]
      · simp only [(t1 l).2.2 _ hx, ContinuousLinearMap.zero_apply, map_zero]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, map_zero]
  have w105579 : ∀ l, K.ι (w214124 l (b u)) = w238708 G (c l) (v881710 V (χ l)) (fun f => M fun z => β l z (f z)) (v881710 V (χ l)) (K.ι u) := fun l => by
    have : (fun z => v881710 V (χ l) z (G.rep (K.ι (b u)) (c l) z)) = fun z => β l z (v881710 V (χ l) z (G.rep (K.ι u) (c l) z)) := by
      funext z
      by_cases hz : z ∈ A l
      · rw [show K.ι (b u) = fun x => a x (K.ι u x) from funext (ac u), (d3 l z (hp.sub l hz)).2.1 (K.ι u), eβ l z hz]
        simp only [v881710, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, ContinuousLinearMap.map_smul_of_tower]
      · simp only [(t1 l).2.2 _ hz, ContinuousLinearMap.zero_apply, map_zero]
    rw [e0]
    unfold w238708
    rw [this]
  have e : ∀ l, K.d (b (w214124 l u) - w214124 l (b u)) = (w441309 l + w778853 l - w468464 l) u := fun l => K.inj (by
    rw [w121122 H K (w942729 l) (hp.sub l) (hp.test l) (t1 l) (lF l) (s := u) (by rw [map_sub, w087246, w105579, sp, add_sub_cancel_right]),
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, map_sub, map_add, e1, e2, w694113, add_sub_assoc]
    exact congrArg _ (eq_sub_of_add_eq (sp l _).symm))
  change ‖K.d (b (J k u) - J k (b u))‖ ≤ _
  rw [w513829 e0, w513829 e0, map_sum, ← Finset.sum_sub_distrib, map_sum, Finset.sum_congr rfl fun l _ => e l, ← ContinuousLinearMap.sum_apply]
  exact ContinuousLinearMap.le_of_opNorm_le _
    (norm_sum_le_of_le _ fun l _ => norm_sub_le_of_le (norm_add_le_of_le (w074350 l) (n1 l)) (w570428 l)) u

end w675311.w776185
