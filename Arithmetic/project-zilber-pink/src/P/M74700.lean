module
public import P.M47372

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.w551565
open w357961 w357961.w080701 w903466 v767560 w357961.w080701.w714229

variable {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)} (B : w052702 p M)

theorem w659660 : Continuous fun x : M.F => w225675 x := by
  unfold w225675
  exact continuous_id.dist continuous_const

theorem w174528 (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p)) {y : OnePoint (ZMod p) → M.F}
    (d c : OnePoint (ZMod p) → ℝ → ℝ≥0) (hd : ∀ v, w485894 p (d v)) (hc : ∀ v, w485894 p (c v))
    (w614456 w292559 : ℕ → OnePoint (ZMod p) → ℝ → ℝ≥0) (hdk : ∀ k v, w485894 p (w614456 k v)) (w960916 : ∀ k v, w485894 p (w292559 k v))
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) (he1 : ∀ k, e k ≤ 1)
    (happ : ∀ k v, ∀ μ ∈ Set.Ico 1 (p : ℝ), |(w614456 k v μ : ℝ) - d v μ| ≤ e k ∧ |(w292559 k v μ : ℝ) - c v μ| ≤ e k)
    (hk : ∀ k, w225675 (v812354 p N (fun v => (v957874 B (w614456 k v) v ⊞₂ V B (w292559 k v)) ⊞₂ y v) s) ^ 2 =
      ∫ μ, w441391 N (w614456 k) (w292559 k) μ ∂B.m + w225675 (v812354 p N y s) ^ 2) :
    w225675 (v812354 p N (fun v => (v957874 B (d v) v ⊞₂ V B (c v)) ⊞₂ y v) s) ^ 2 =
      ∫ μ, w441391 N d c μ ∂B.m + w225675 (v812354 p N y s) ^ 2 := by
  have w832169 : (1 : ℝ) ∈ Set.Ico 1 (p : ℝ) := ⟨le_rfl, by exact_mod_cast (Fact.out : p.Prime).one_lt⟩
  have he0 : ∀ k, 0 ≤ e k := fun k => (abs_nonneg _).trans (happ k OnePoint.infty 1 w832169).1
  set m := √(B.m.real Set.univ)
  have hdist : ∀ k, dist (v812354 p N (fun v => (v957874 B (w614456 k v) v ⊞₂ V B (w292559 k v)) ⊞₂ y v) s)
      (v812354 p N (fun v => (v957874 B (d v) v ⊞₂ V B (c v)) ⊞₂ y v) s) ≤ N.card * (3 * (e k * m)) := by
    intro k
    refine (w928192 N s).trans ?_
    calc ∑ v ∈ N, dist ((v957874 B (w614456 k v) v ⊞₂ V B (w292559 k v)) ⊞₂ y v) ((v957874 B (d v) v ⊞₂ V B (c v)) ⊞₂ y v)
        ≤ ∑ _v ∈ N, 3 * (e k * m) := Finset.sum_le_sum fun v _ => by
          refine (w933315 _ _ _ _).trans ?_
          rw [dist_self, add_zero]
          refine (w933315 _ _ _ _).trans ?_
          have h1 := w153329 B (hdk k v) (hd v) (w888454 v) (he0 k) fun μ hμ => (happ k v μ hμ).1
          have h2 := w220261 B (w960916 k v) (hc v) (he0 k) fun μ hμ => (happ k v μ hμ).2
          change dist (B.F (w614456 k v) (w924615 v)) (B.F (d v) (w924615 v)) + dist (V B (w292559 k v)) (V B (c v)) ≤ _
          linarith
      _ = N.card * (3 * (e k * m)) := by simp
  have hL : Tendsto (fun k => w225675 (v812354 p N (fun v => (v957874 B (w614456 k v) v ⊞₂ V B (w292559 k v)) ⊞₂ y v) s) ^ 2) atTop
      (𝓝 (w225675 (v812354 p N (fun v => (v957874 B (d v) v ⊞₂ V B (c v)) ⊞₂ y v) s) ^ 2)) := by
    have hb : Tendsto (fun k => (N.card : ℝ) * (3 * (e k * m))) atTop (𝓝 0) := by
      simpa using ((he.mul_const m).const_mul 3).const_mul (N.card : ℝ)
    have ht := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun k => dist_nonneg) hdist hb)
    exact ((w659660.tendsto _).comp ht).pow 2
  choose w387423 w296089 using fun v => (hd v).2
  choose w189078 w190810 using fun v => (hc v).2
  set D := ∑ v ∈ N, (w387423 v : ℝ)
  set C := ∑ v ∈ N, (w189078 v : ℝ)
  have hI : Tendsto (fun k => ∫ μ, w441391 N (w614456 k) (w292559 k) μ ∂B.m) atTop
      (𝓝 (∫ μ, w441391 N d c μ ∂B.m)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ => 2 * (N.card * ((D + 1) / 2 + (C + 1))) ^ 2 + (N.card * (D + 1)) ^ 2 / 2)
      (fun k => (w165992 N (fun v => (hdk k v).1) fun v => (w960916 k v).1).aestronglyMeasurable)
      (integrable_const _) (fun k => ?_) ?_
    · filter_upwards [w499718 B.w122488] with μ hμ
      rw [Real.norm_of_nonneg (w113835 _ _ _ _)]
      refine w592291 hμ (fun v w573381 => ?_) (fun v w573381 => ?_)
      · have h1 := le_abs_self ((w614456 k v μ : ℝ) - d v μ)
        have h2 : (d v μ : ℝ) ≤ w387423 v := by exact_mod_cast w296089 v ⟨μ, hμ, rfl⟩
        have h3 : (w387423 v : ℝ) ≤ D :=
          Finset.single_le_sum (f := fun v => (w387423 v : ℝ)) (fun _ _ => NNReal.coe_nonneg _) w573381
        linarith [(happ k v μ hμ).1, he1 k]
      · have h1 := le_abs_self ((w292559 k v μ : ℝ) - c v μ)
        have h2 : (c v μ : ℝ) ≤ w189078 v := by exact_mod_cast w190810 v ⟨μ, hμ, rfl⟩
        have h3 : (w189078 v : ℝ) ≤ C :=
          Finset.single_le_sum (f := fun v => (w189078 v : ℝ)) (fun _ _ => NNReal.coe_nonneg _) w573381
        linarith [(happ k v μ hμ).2, he1 k]
    · filter_upwards [w499718 B.w122488] with μ hμ
      have hx : Tendsto (fun k => fun v => w614456 k v μ) atTop (𝓝 fun v => d v μ) := tendsto_pi_nhds.2 fun v => by
        rw [← NNReal.tendsto_coe]
        exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun k => norm_nonneg _)
          (fun k => by rw [Real.norm_eq_abs]; exact (happ k v μ hμ).1) he)
      have hz : Tendsto (fun k => fun v => w292559 k v μ) atTop (𝓝 fun v => c v μ) := tendsto_pi_nhds.2 fun v => by
        rw [← NNReal.tendsto_coe]
        exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun k => norm_nonneg _)
          (fun k => by rw [Real.norm_eq_abs]; exact (happ k v μ hμ).2) he)
      have hs : Continuous fun q : (OnePoint (ZMod p) → ℝ≥0) × (OnePoint (ZMod p) → ℝ≥0) =>
          (w322081 N (fun v => q.1 v / μ.toNNReal) : ℝ) :=
        (w364148 N).comp (continuous_pi fun v => ((continuous_apply v).comp continuous_fst).div_const _)
      have hg : Continuous fun q : (OnePoint (ZMod p) → ℝ≥0) × (OnePoint (ZMod p) → ℝ≥0) =>
          2 * (∑ v ∈ N, ((q.1 v : ℝ) / 2 + q.2 v)) ^ 2 +
            ((μ.toNNReal : ℝ) * (w322081 N (fun v => q.1 v / μ.toNNReal) : ℝ)) ^ 2 / 2 :=
        (continuous_const.mul ((continuous_finset_sum _ fun v _ =>
          ((NNReal.continuous_coe.comp ((continuous_apply v).comp continuous_fst)).div_const 2).add
            (NNReal.continuous_coe.comp ((continuous_apply v).comp continuous_snd))).pow 2)).add
          (((continuous_const.mul hs).pow 2).div_const 2)
      have := (hg.tendsto _).comp (hx.prodMk_nhds hz)
      unfold w441391
      simp only [NNReal.coe_mul]
      exact this
  exact tendsto_nhds_unique hL ((hI.add_const (w225675 (v812354 p N y s) ^ 2)).congr fun k => (hk k).symm)

theorem w492958 (N : Finset (OnePoint (ZMod p))) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (hd : ∀ v, w485894 p (d v)) (hc : ∀ v, w485894 p (c v)) {y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ N, ∀ γ, w485894 p γ → v010796 B γ (y v)) (s : OnePoint (ZMod p)) :
    w225675 (v812354 p N (fun v => (v957874 B (d v) v ⊞₂ V B (c v)) ⊞₂ y v) s) ^ 2 =
      ∫ μ, w441391 N d c μ ∂B.m + w225675 (v812354 p N y s) ^ 2 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hδ : ∀ k : ℕ, (0 : ℝ≥0) < (((k : ℝ≥0) + 1) * p)⁻¹ := fun k => by
    have : (0 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  choose w614456 w292559 hdk w960916 happ hk using fun k : ℕ => w435568 B N s hy d c hd hc (hδ k)
  have w789554 : ∀ k : ℕ, (((((k : ℝ≥0) + 1) * p)⁻¹ : ℝ≥0) : ℝ) * p = 1 / ((k : ℝ) + 1) := fun k => by
    push_cast
    field_simp
  refine w174528 B N s d c hd hc w614456 w292559 hdk w960916 (fun k => 1 / ((k : ℝ) + 1))
    tendsto_one_div_add_atTop_nhds_zero_nat (fun k => ?_) (fun k v μ hμ => ?_) hk
  · rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · rw [← w789554 k]
    exact happ k v μ hμ

end w883580.Cone.w551565
