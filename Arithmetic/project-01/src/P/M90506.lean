import Mathlib
import P.M88794

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace w810138.w468798

private lemma w572977 {u : ℂ} (w795422 : |u.re| ≤ 1) (w588651 : 1 ≤ u.im) :
    0 ≤ w927159 u ∧ w927159 u ≤ 5 * u.im := by
  have hpos : 0 < u.im := by linarith
  have hn : ‖u + I‖ ^ 2 = u.re ^ 2 + (u.im + 1) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.I_re, Complex.add_im, Complex.I_im, add_zero]
    ring
  have w584730 : u.re ^ 2 ≤ 1 := by
    have := abs_le.mp w795422
    nlinarith
  refine ⟨div_nonneg (sq_nonneg _) hpos.le, ?_⟩
  rw [w927159, div_le_iff₀ hpos, hn]
  nlinarith [mul_nonneg (sub_nonneg.2 w588651) (by linarith : (0 : ℝ) ≤ 4 * u.im + 2)]

private lemma w568095 (w345179 : w490032) {g : ℕ} {γ : w467740 g} {v : w541248 g}
    (hden : (den γ.1 (sym v)).det ≠ 0) : w177209 γ⁻¹ (w177209 γ v) = v := by
  have h := (((w345179 g v).2 γ hden).2.2.2 γ⁻¹).2
  rw [inv_mul_cancel, (w345179 g v).1] at h
  exact h.symm

private lemma w613323 (w345179 : w490032) {g : ℕ} {γ : w467740 g} {v : w541248 g}
    (hden : (den (γ⁻¹).1 (sym v)).det ≠ 0) : w177209 γ (w177209 γ⁻¹ v) = v := by
  have h := w568095 w345179 (γ := γ⁻¹) hden
  rwa [inv_inv] at h

theorem w353559 : w767361 := by
  intro w345179 w684294 w303567 g d e _ _ h S Γ hS g' X φ hφ hinv f hf hfh
  obtain ⟨w809911, w995311, w903810⟩ := hφ.w609506
  have hI : I ∈ v017302 := by simp [v017302]
  obtain ⟨r, hr, 𝓑, w400329, w667559, hcov⟩ := hS.loc (f I) (hfh I hI)
  choose! w771072 w839977 using w303567 g'
  set A : ℝ := 125 * (2 + ∑ σ ∈ w400329.toFinset, |w771072 (X.pr (σ (f I)).1)|) with hA
  have hsum : 0 ≤ ∑ σ ∈ w400329.toFinset, |w771072 (X.pr (σ (f I)).1)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hA2 : 2 ≤ A := by rw [hA]; linarith
  have w826553 : 0 ≤ Real.log A := Real.log_nonneg (by linarith)
  refine ⟨w809911 * Real.log A + 3 * w809911, fun u w795422 w588651 q hq => ?_⟩
  have hu : u ∈ v017302 := show 0 < u.im by linarith
  obtain ⟨β, w629672, w522971, w236181⟩ := w684294 g d e h S Γ hS f hf hfh u hu q hq
  subst w522971
  have w362383 : f I ∈ ball (f I) r := mem_ball_self hr
  obtain ⟨γ, hγ, σ, hσ, w097013⟩ := hcov _ (w236181 I hI) w362383
  have w026637 : β I = w468274 γ (σ (f I)) := w097013
  have w183926 : γ⁻¹ ∈ Γ := Γ.inv_mem hγ
  have hS' : ∀ v ∈ v017302, (f v, w468274 γ⁻¹ (β v)) ∈ S := fun v w573381 => hS.w050415 _ w183926 _ (w236181 v w573381)
  have w413779 : (f I, σ (f I)) ∈ S := (w667559 σ hσ).2 _ w362383
  have hbase : w177209 γ⁻¹ (β I).1 = (σ (f I)).1 := by
    rw [w026637]
    exact w568095 w345179 ((hS.mem _ w413779).2 γ hγ)
  let α : ℂ → w541248 g' := fun v => X.pr (w177209 γ⁻¹ (β v).1)
  have w426619 : AnalyticOnNhd ℂ α v017302 := by
    intro v w573381
    have hden := (hS.mem _ (w236181 v w573381)).2 _ w183926
    have hb : AnalyticAt ℂ (fun y => (β y).1) v := analyticAt_fst.comp (f := β) (w629672 v w573381)
    have ha : AnalyticAt ℂ (w177209 γ⁻¹) (β v).1 := ((w345179 g _).2 _ hden).1
    have hc : AnalyticAt ℂ (fun y => w177209 γ⁻¹ (β y).1) v := ha.comp (f := fun y => (β y).1) hb
    have hp : AnalyticAt ℂ X.pr (w177209 γ⁻¹ (β v).1) := (X.w464246 _ (hS' v w573381)).1
    exact hp.comp (f := fun y => w177209 γ⁻¹ (β y).1) hc
  have w905141 : Set.MapsTo α v017302 (w624951 g') := fun v w573381 => (X.w464246 _ (hS' v w573381)).2
  have w961853 : X.pr (σ (f I)).1 ∈ w624951 g' := (X.w464246 _ w413779).2
  have w743886 : α I = X.pr (σ (f I)).1 := congrArg X.pr hbase
  have w513829 := w839977 _ w961853 α w426619 w905141 w743886 u hu
  have w125346 : φ (X.pr (β u).1) = φ (α u) := by
    have w094685 : w177209 γ (w177209 γ⁻¹ (β u).1) = (β u).1 :=
      w613323 w345179 ((hS.mem _ hq).2 _ w183926)
    have he := X.w163620 ⟨γ, hγ⟩ (f u, w468274 γ⁻¹ (β u)) (hS' u hu)
    dsimp only [w468274] at he
    rw [w094685] at he
    rw [he]
    exact hinv ⟨γ, hγ⟩ (α u) (w905141 hu)
  obtain ⟨w532320, w810295⟩ := w572977 w795422 w588651
  have hy : 0 < u.im := hu
  have w115763 : |w771072 (X.pr (σ (f I)).1)| ≤ ∑ τ ∈ w400329.toFinset, |w771072 (X.pr (τ (f I)).1)| :=
    Finset.single_le_sum (f := fun τ => |w771072 (X.pr (τ (f I)).1)|) (fun _ _ => abs_nonneg _)
      (w400329.mem_toFinset.2 hσ)
  have w722886 : 1 ≤ u.im ^ 3 := one_le_pow₀ w588651
  have hbound : ∀ i j, |w990159 (α u) i j| ≤ A * u.im ^ 3 := by
    intro i j
    have w809222 : w927159 u ^ 3 ≤ (5 * u.im) ^ 3 := pow_le_pow_left₀ w532320 w810295 3
    have h1 : w771072 (X.pr (σ (f I)).1) * w927159 u ^ 3 ≤ |w771072 (X.pr (σ (f I)).1)| * w927159 u ^ 3 :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg w532320 3)
    have h2 : |w771072 (X.pr (σ (f I)).1)| * w927159 u ^ 3 ≤ |w771072 (X.pr (σ (f I)).1)| * (5 * u.im) ^ 3 :=
      mul_le_mul_of_nonneg_left w809222 (abs_nonneg _)
    have h3 : |w771072 (X.pr (σ (f I)).1)| * u.im ^ 3 ≤
        (2 + ∑ τ ∈ w400329.toFinset, |w771072 (X.pr (τ (f I)).1)|) * u.im ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hy.le 3)
    calc |w990159 (α u) i j| ≤ w771072 (X.pr (σ (f I)).1) * w927159 u ^ 3 := w513829 i j
      _ ≤ |w771072 (X.pr (σ (f I)).1)| * (5 * u.im) ^ 3 := h1.trans h2
      _ ≤ A * u.im ^ 3 := by rw [hA]; nlinarith
  have hX2 : 2 ≤ A * u.im ^ 3 := by nlinarith
  have w590017 := w903810 (α u) (w905141 hu) _ hX2 hbound
  have w463900 : Real.log (A * u.im ^ 3) = Real.log A + 3 * Real.log u.im := by
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
    push_cast
    ring
  have w289965 : 0 ≤ Real.log u.im := Real.log_nonneg w588651
  rw [w125346]
  rw [w463900] at w590017
  nlinarith [mul_nonneg (mul_nonneg w995311 w826553) w289965]

end w810138.w468798
