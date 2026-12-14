import P.M91059

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open w341306 w341306.w776185

namespace w675311.w776185
open w468266

theorem w820063 : v285448 → w297855 := by
  intro H n V _ _ _ G Z K m c A χ κ J hp hκ w513829
  have w942729 : ∀ l, w091285 (c l) := fun l => ((H.D1 n Z).1 _ (hp.w499379 l)).1
  have t1 : ∀ l, v359570 (A l) (v881710 V (χ l)) := fun l => w917440 (hp.test l)
  have w627172 : ∀ l, v359570 (A l) (w293545 G (χ l)) := fun l => w608834 (hp.test l)
  choose C0 p0 h0 using fun l => H.w847787 n V G Z K (c l) (A l) _ _ (w942729 l) (hp.sub l) (t1 l) (t1 l)
  choose C1 p1 h1 using fun l => H.w847787 n V G Z K (c l) (A l) _ _ (w942729 l) (hp.sub l) (w627172 l) (t1 l)
  choose w171972 p2 h2 using fun l => H.w847787 n V G Z K (c l) (A l) _ _ (w942729 l) (hp.sub l) (t1 l) (w627172 l)
  obtain ⟨C, h5⟩ := H.w248003.2 n V G κ hκ
  intro ε hε
  have ev : ∀ M : ℝ, ∀ᶠ k : ℕ in atTop, M * (1 / ((k : ℝ) + 1)) ≤ ε := fun M =>
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul M).eventually (eventually_le_nhds (by simpa using hε))
  have part : ∀ u : Z.M → V, ∑ l, w238708 G (c l) (v881710 V (χ l)) id (v881710 V (χ l)) u = u := fun u => by
    funext x
    have : ∀ l, w238708 G (c l) (v881710 V (χ l)) id (v881710 V (χ l)) u x = (c l).source.indicator (fun x => χ l (c l x) ^ 2) x • u x := fun l => by
      by_cases h : x ∈ (c l).source
      · have := (((H.D2 n V G Z).1 u x).2 (c l) (w942729 l) h).1
        simp only [w238708, w451715.ext, Set.indicator_of_mem h, id, v881710, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
          ContinuousLinearMap.map_smul_of_tower, ← this, smul_smul, sq]
      · simp only [w238708, w451715.ext, Set.indicator_of_notMem h, zero_smul]
    rw [Finset.sum_apply, Finset.sum_congr rfl fun l _ => this l, ← Finset.sum_smul, hp.sum, one_smul]
  filter_upwards [ev ((∑ l, C0 l) * |C|), ev ((∑ l, (w171972 l + C1 l)) * |C|)] with k w277002 w747348
  have w456816 : w689088 (G.hom κ (1 / ((k : ℝ) + 1))) (|C| * (1 / ((k : ℝ) + 1))) := fun A f hf =>
    have := h5 _ (v874003 k) A f hf
    ⟨⟨_, this.2.1⟩, this.2.2.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (v874003 k).le)
      (Real.sqrt_nonneg _)), fun A' f' a hf' => (this.2.2.2.2.2.2.2 A' f' a hf').2.1⟩
  have pos := mul_nonneg (abs_nonneg C) (v874003 k).le
  choose w279962 n0 e0 using fun l => h0 l _ _ pos w456816
  choose w590009 n1 e1 using fun l => h1 l _ _ pos w456816
  choose w916073 w570428 e2 using fun l => h2 l _ _ pos w456816
  refine ⟨∑ l, w279962 l, ∑ l, (w916073 l - w590009 l), (norm_sum_le_of_le _ fun l _ => n0 l).trans ?_,
    (norm_sum_le_of_le _ fun l _ => norm_sub_le_of_le (w570428 l) (n1 l)).trans ?_, fun u => K.inj ?_⟩
  · rwa [← Finset.sum_mul, ← mul_assoc]
  · simp only [← add_mul]
    rwa [← Finset.sum_mul, ← mul_assoc]
  · have e : ∀ l, w238708 G (c l) (v881710 V (χ l)) (w228493 κ (1 / ((k : ℝ) + 1))) (v881710 V (χ l)) (K.ι u) -
        w238708 G (c l) (v881710 V (χ l)) id (v881710 V (χ l)) (K.ι u) = K.ι (K.d (w279962 l u) + w279962 l (K.d u) + (w916073 l - w590009 l) u) := fun l => by
      have q := (h5 _ (v874003 k) _ _ (w471416 H K (w942729 l) (hp.sub l) (t1 l) u)).2.2.2.2.2.2.1
      rw [ContinuousLinearMap.sub_apply, map_add, map_add, map_sub,
        w121122 H K (w942729 l) (hp.sub l) (hp.test l) (t1 l) (w082931 w456816) (e0 l u), e0, e1, e2,
        w908129 (F := w228493 κ (1 / ((k : ℝ) + 1))) (F₁ := fun f => G.w544493 (G.hom κ (1 / ((k : ℝ) + 1)) f) + G.hom κ (1 / ((k : ℝ) + 1)) (G.w544493 f))
          (F₂ := id) (eq_add_of_sub_eq q),
        w908129 (F := fun f => G.w544493 (G.hom κ (1 / ((k : ℝ) + 1)) f) + G.hom κ (1 / ((k : ℝ) + 1)) (G.w544493 f))
          (F₁ := fun f => G.w544493 (G.hom κ (1 / ((k : ℝ) + 1)) f)) (F₂ := fun f => G.hom κ (1 / ((k : ℝ) + 1)) (G.w544493 f)) rfl,
        w904813 H K (w942729 l) (hp.sub l) (hp.test l) (w082931 w456816)]
      abel
    change K.ι (J k u - u) = K.ι (K.d ((∑ l, w279962 l) u) + (∑ l, w279962 l) (K.d u) + (∑ l, (w916073 l - w590009 l)) u)
    rw [ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, map_sum K.d,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, map_sum, ← Finset.sum_congr rfl fun l _ => e l, Finset.sum_sub_distrib,
      part, map_sub, w513829]

end w675311.w776185
