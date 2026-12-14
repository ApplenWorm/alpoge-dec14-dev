import Mathlib
import P.M33870
import P.M00242
import P.M01772
import P.M92631
import P.M23078
import P.M47694
import P.M64632

namespace v648205

namespace w838313

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
private lemma w739466 (K : Type*) [Field K] [NumberField K] :
    MeasurableSet (w068149 K) := by
  unfold w068149
  exact ZSpan.fundamentalDomain_measurableSet _

open scoped Classical in
private lemma w399460 (K : Type*) [Field K] [NumberField K] :
    volume (w068149 K) < ⊤ := by
  unfold w068149
  exact (ZSpan.fundamentalDomain_isBounded _).measure_lt_top

private lemma w422086 (A : Finset {v : InfinitePlace K // v.IsReal}) :
    Continuous fun y : logSpace K ↦ w252402 A y :=
  Complex.continuous_ofReal.comp
    (continuous_finsetProd _ fun v _ ↦ Real.continuous_exp.comp ((w775379 v.1).div_const 2))

private lemma w984755 (A : Finset {v : InfinitePlace K // v.IsReal}) (a : K) :
    Continuous fun p : ℝ × logSpace K ↦ w745677 A a (fun v ↦ p.1 * w894021 p.2 v) := by
  simp only [w745677, w894021]
  exact continuous_const.mul (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    (continuous_const.mul (continuous_finsetSum _ fun v _ ↦ (continuous_const.mul
      (continuous_fst.mul (Real.continuous_exp.comp ((w775379 v).comp continuous_snd)))).mul
        continuous_const))).neg))

private lemma w486347 (A : Finset {v : InfinitePlace K // v.IsReal}) (R : ℝ)
    (y : logSpace K) (hy : ∀ v, |w984611 y v| ≤ R) :
    ‖w252402 A y‖ ≤ Real.exp (R / 2) ^ A.card := by
  rw [w252402, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Finset.prod_pos fun _ _ ↦ Real.exp_pos _), ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun v _ ↦
    Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hy v.1)).2])

private lemma w540714 (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hw : ∀ a, ‖w a‖ ≤ B) (a : K) (δ : ℝ) (Y : InfinitePlace K → ℝ) (hY : ∀ v, δ ≤ Y v) :
    ‖w a * w745677 A a Y‖ ≤ B * ‖w745677 A a (fun _ ↦ δ)‖ := by
  rw [norm_mul]
  exact mul_le_mul (hw a) (w513542 A a _ _ hY) (norm_nonneg _)
    ((norm_nonneg _).trans (hw a))

private lemma w796386 (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) (δ : ℝ)
    (hδ : 0 < δ) (Y : InfinitePlace K → ℝ) (hY : ∀ v, δ ≤ Y v) :
    Summable fun a : (S : Set K) ↦ ‖w a * w745677 A (a : K) Y‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun a ↦ w540714 A w B hw a δ Y hY)
    ((w640123 S hS A _ fun _ ↦ hδ).mul_left B)

private lemma w185757 (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) (δ : ℝ)
    (hδ : 0 < δ) (Y : InfinitePlace K → ℝ) (hY : ∀ v, δ ≤ Y v) :
    ‖v384309 (S : Set K) w A Y‖ ≤ B * ∑' a : (S : Set K), ‖w745677 A (a : K) (fun _ ↦ δ)‖ := by
  rw [w782510, ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm (w796386 S hS w B hw A δ hδ Y hY)).trans
    (Summable.tsum_le_tsum (fun a ↦ w540714 A w B hw a δ Y hY)
      (w796386 S hS w B hw A δ hδ Y hY)
      ((w640123 S hS A _ fun _ ↦ hδ).mul_left B))

private lemma w740709 (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) (δ : ℝ)
    (hδ : 0 < δ) :
    ContinuousOn (fun p : ℝ × logSpace K ↦
        w252402 A p.2 * v384309 (S : Set K) w A (fun v ↦ p.1 * w894021 p.2 v))
      {p | ∀ v, δ ≤ p.1 * w894021 p.2 v} := by
  refine ((w422086 A).comp continuous_snd).continuousOn.mul ?_
  simp_rw [w782510]
  refine continuousOn_tsum (u := fun a : (S : Set K) ↦ B * ‖w745677 A (a : K) (fun _ ↦ δ)‖)
    (fun a ↦ (continuous_const.mul (w984755 A (a : K))).continuousOn)
    ((w640123 S hS A _ fun _ ↦ hδ).mul_left B) ?_
  intro a p hp
  exact w540714 A w B hw a δ _ hp

private lemma w251327 (w : K → ℂ) (y : logSpace K)
    (Y : InfinitePlace K → ℝ) :
    w252402 (∅ : Finset {v : InfinitePlace K // v.IsReal}) y * (w 0 * w745677 ∅ 0 Y) = w 0 := by
  simp [w252402, w745677]

private lemma w667947 (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal})
    (hA : A ≠ ∅) (y : logSpace K) (Y : InfinitePlace K → ℝ) :
    w252402 A y * (w 0 * w745677 A 0 Y) = 0 := by
  obtain ⟨v, w573381⟩ := Finset.nonempty_iff_ne_empty.mpr hA
  have h0 : (∏ v ∈ A, ((embedding_of_isReal v.2 (0 : K) : ℝ) : ℂ)) = 0 :=
    Finset.prod_eq_zero w573381 (by simp)
  simp [w745677, h0, hA]

omit [NumberField K] in
private lemma w166804 (S : FractionalIdeal (𝓞 K)⁰ K) (g : K → ℝ)
    (hg : Summable fun a : (S : Set K) ↦ g a) :
    Summable fun a : {b : K // b ∈ S ∧ b ≠ 0} ↦ g a :=
  hg.comp_injective (i := fun b : {b : K // b ∈ S ∧ b ≠ 0} ↦ (⟨b.1, b.2.1⟩ : (S : Set K)))
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

private lemma w304529 (S : FractionalIdeal (𝓞 K)⁰ K) (w : K → ℂ)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (Y : InfinitePlace K → ℝ)
    (hsum : Summable fun a : (S : Set K) ↦ w a * w745677 A (a : K) Y) :
    v384309 (S : Set K) w A Y - w 0 * w745677 A 0 Y =
      ∑' a : {b : K // b ∈ S ∧ b ≠ 0}, w a * w745677 A (a : K) Y := by
  classical
  have h0 : (0 : K) ∈ (S : Set K) := S.zero_mem
  rw [w782510, hsum.tsum_eq_add_tsum_ite ⟨0, h0⟩, add_sub_cancel_left]
  have hi : Function.Injective
      (fun b : {b : K // b ∈ S ∧ b ≠ 0} ↦ (⟨b.1, b.2.1⟩ : (S : Set K))) :=
    fun x y h ↦ Subtype.ext (Subtype.mk.inj h)
  rw [← hi.tsum_eq (f := fun n : (S : Set K) ↦
    if n = ⟨0, h0⟩ then 0 else w n * w745677 A (n : K) Y)]
  · refine tsum_congr fun b ↦ ?_
    rw [if_neg]
    intro h
    exact b.2.2 (congrArg Subtype.val h)
  · intro a ha
    by_cases h : a = ⟨0, h0⟩
    · simp [Function.mem_support, h] at ha
    · exact ⟨⟨a.1, a.2, fun h' ↦ h (Subtype.ext h')⟩, rfl⟩

open scoped Classical in
theorem w284786 (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ) (B : ℝ)
    (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) :
    ContinuousOn (w376062 (S : Set K) w A) (Set.Ioi 0) := by
  obtain ⟨R, hR⟩ := w127586 (K := K)
  have hF := w739466 K
  have : IsFiniteMeasure (volume.restrict (w068149 K)) :=
    isFiniteMeasure_restrict.mpr (w399460 K).ne
  have w800715 : ∀ y ∈ w068149 K, ∀ v, Real.exp (-R) ≤ w894021 y v := fun y hy v ↦
    Real.exp_le_exp.mpr (abs_le.mp (hR y hy v)).1
  intro t₀ ht₀
  have w539654 : (0 : ℝ) < t₀ := ht₀
  refine ContinuousAt.continuousWithinAt ?_
  show ContinuousAt (fun t ↦ ∫ y in w068149 K,
    w252402 A y * v384309 (S : Set K) w A (fun v ↦ t * w894021 y v)) t₀
  set δ := t₀ / 2 * Real.exp (-R) with w930953
  have hδ : 0 < δ := by positivity
  have hmem : ∀ t, t₀ / 2 < t → ∀ y ∈ w068149 K,
      (t, y) ∈ {p : ℝ × logSpace K | ∀ v, δ ≤ p.1 * w894021 p.2 v} := by
    intro t ht y hy v
    exact mul_le_mul ht.le (w800715 y hy v) (Real.exp_pos _).le (by linarith)
  have hcont := w740709 S hS w B hw A δ hδ
  have hnhds : ∀ᶠ t in nhds t₀, t₀ / 2 < t := Ioi_mem_nhds (by linarith)
  apply continuousAt_of_dominated (bound := fun _ ↦ Real.exp (R / 2) ^ A.card *
    (B * ∑' a : (S : Set K), ‖w745677 A (a : K) (fun _ ↦ δ)‖))
  · filter_upwards [hnhds] with t ht
    refine ContinuousOn.aestronglyMeasurable ?_ hF
    have h2 : ContinuousOn (fun y : logSpace K ↦
        w252402 A y * v384309 (S : Set K) w A (fun v ↦ t * w894021 y v)) (w068149 K) := by
      have hg : Continuous fun y : logSpace K ↦ ((t, y) : ℝ × logSpace K) :=
        continuous_const.prodMk continuous_id
      have hmaps : Set.MapsTo (fun y : logSpace K ↦ ((t, y) : ℝ × logSpace K)) (w068149 K)
          {p : ℝ × logSpace K | ∀ v, δ ≤ p.1 * w894021 p.2 v} := fun y hy ↦ hmem t ht y hy
      have h3 := hcont.comp hg.continuousOn hmaps
      exact h3
    exact h2
  · filter_upwards [hnhds] with t ht
    refine ae_restrict_of_forall_mem hF fun y hy ↦ ?_
    rw [norm_mul]
    exact mul_le_mul (w486347 A R y (hR y hy))
      (w185757 S hS w B hw A δ hδ _ (hmem t ht y hy)) (norm_nonneg _) (by positivity)
  · exact integrable_const _
  · refine ae_restrict_of_forall_mem hF fun y hy ↦ ?_
    have h1 : ContinuousOn (fun t : ℝ ↦
        w252402 A y * v384309 (S : Set K) w A (fun v ↦ t * w894021 y v)) (Set.Ioi (t₀ / 2)) := by
      have hg : Continuous fun t : ℝ ↦ ((t, y) : ℝ × logSpace K) :=
        continuous_id.prodMk continuous_const
      have hmaps : Set.MapsTo (fun t : ℝ ↦ ((t, y) : ℝ × logSpace K)) (Set.Ioi (t₀ / 2))
          {p : ℝ × logSpace K | ∀ v, δ ≤ p.1 * w894021 p.2 v} := fun t ht ↦ hmem t ht y hy
      have h3 := hcont.comp hg.continuousOn hmaps
      exact h3
    exact h1.continuousAt (Ioi_mem_nhds (by linarith))

open scoped Classical in
theorem w694165 (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) :
    ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t →
      ‖w376062 (S : Set K) w A t - w004386 K w A‖ ≤ C * Real.exp (-c * t) := by
  obtain ⟨R, hR⟩ := w127586 (K := K)
  have hF := w739466 K
  have hvol := w399460 K
  have : IsFiniteMeasure (volume.restrict (w068149 K)) := isFiniteMeasure_restrict.mpr hvol.ne
  have w800715 : ∀ y ∈ w068149 K, ∀ v, Real.exp (-R) ≤ w894021 y v := fun y hy v ↦
    Real.exp_le_exp.mpr (abs_le.mp (hR y hy v)).1
  have hB : 0 ≤ B := (norm_nonneg _).trans (hw 0)
  obtain ⟨C, c, hc, hC⟩ := w185372 S hS A (Real.exp (-R)) (Real.exp_pos _)
  obtain ⟨k, hk, hk'⟩ : ∃ k : ℂ, (∀ y Y, w252402 A y * (w 0 * w745677 A 0 Y) = k) ∧
      w004386 K w A = ∫ _ in w068149 K, k := by
    by_cases hA : A = ∅
    · subst hA
      refine ⟨w 0, fun y Y ↦ w251327 w y Y, ?_⟩
      rw [setIntegral_const, Complex.real_smul, Measure.real]
      simp [w004386, mul_comm]
    · refine ⟨0, fun y Y ↦ w667947 w A hA y Y, ?_⟩
      simp [w004386, hA]
  refine ⟨Real.exp (R / 2) ^ A.card * (B * C) * volume.real (w068149 K), c, hc, fun t ht ↦ ?_⟩
  have w846707 : (0 : ℝ) < t := by linarith
  have hmem : ∀ y ∈ w068149 K, ∀ v, Real.exp (-R) ≤ t * w894021 y v := fun y hy v ↦ by
    have := w800715 y hy v
    nlinarith [Real.exp_pos (-R)]
  have hint : Integrable (fun y : logSpace K ↦
      w252402 A y * v384309 (S : Set K) w A (fun v ↦ t * w894021 y v))
      (volume.restrict (w068149 K)) := by
    refine Integrable.of_bound ?_ (Real.exp (R / 2) ^ A.card *
      (B * ∑' a : (S : Set K), ‖w745677 A (a : K) (fun _ ↦ Real.exp (-R))‖)) ?_
    · have hcont := w740709 S hS w B hw A (Real.exp (-R)) (Real.exp_pos _)
      have hg : Continuous fun y : logSpace K ↦ ((t, y) : ℝ × logSpace K) :=
        continuous_const.prodMk continuous_id
      have hmaps : Set.MapsTo (fun y : logSpace K ↦ ((t, y) : ℝ × logSpace K)) (w068149 K)
          {p : ℝ × logSpace K | ∀ v, Real.exp (-R) ≤ p.1 * w894021 p.2 v} :=
        fun y hy ↦ hmem y hy
      have h3 := hcont.comp hg.continuousOn hmaps
      exact h3.aestronglyMeasurable hF
    · refine ae_restrict_of_forall_mem hF fun y hy ↦ ?_
      rw [norm_mul]
      exact mul_le_mul (w486347 A R y (hR y hy))
        (w185757 S hS w B hw A _ (Real.exp_pos _) _ (hmem y hy)) (norm_nonneg _)
        (by positivity)
  have w167635 : ∀ y ∈ w068149 K,
      ‖w252402 A y * v384309 (S : Set K) w A (fun v ↦ t * w894021 y v) - k‖ ≤
        Real.exp (R / 2) ^ A.card * (B * (C * Real.exp (-c * t))) := by
    intro y hy
    set Y : InfinitePlace K → ℝ := fun v ↦ t * w894021 y v with w850221
    have w853981 : ∀ v, 0 < Y v := fun v ↦ mul_pos w846707 (Real.exp_pos _)
    have hsN := w796386 S hS w B hw A _ (Real.exp_pos _) Y (hmem y hy)
    rw [← hk y Y, ← mul_sub, w304529 S w A Y hsN.of_norm, norm_mul]
    refine mul_le_mul (w486347 A R y (hR y hy)) ?_ (norm_nonneg _) (by positivity)
    have hs1 := w166804 S (fun a ↦ ‖w a * w745677 A a Y‖) hsN
    have w344415 := w166804 S (fun a ↦ ‖w745677 A a Y‖)
      (w640123 S hS A Y w853981)
    refine (norm_tsum_le_tsum_norm hs1).trans ?_
    refine (Summable.tsum_le_tsum (g := fun a : {b : K // b ∈ S ∧ b ≠ 0} ↦
      B * ‖w745677 A (a : K) Y‖) (fun a ↦ ?_) hs1 (w344415.mul_left B)).trans ?_
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hw _) (norm_nonneg _)
    · rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (hC (w894021 y) (w800715 y hy) t ht) hB
  have heq : w376062 (S : Set K) w A t - w004386 K w A = ∫ y in w068149 K,
      (w252402 A y * v384309 (S : Set K) w A (fun v ↦ t * w894021 y v) - k) := by
    rw [hk', integral_sub hint (integrable_const k)]
    rfl
  rw [heq]
  calc _ ≤ Real.exp (R / 2) ^ A.card * (B * (C * Real.exp (-c * t))) *
        volume.real (w068149 K) := norm_setIntegral_le_of_norm_le_const hvol w167635
    _ = _ := by ring

end w838313

end v648205
