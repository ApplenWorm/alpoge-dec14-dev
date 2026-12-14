import P.M66415

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.Core

private lemma w291692 (β : Option ℂ) (e : ℕ) : MeromorphicAt (w946858 β e) 0 := by
  cases β with
  | none =>
    have h := ((MeromorphicAt.id (0 : ℂ)).pow e).inv
    exact h.congr (Eventually.of_forall fun s => by simp [w946858])
  | some b =>
    have h : AnalyticAt ℂ (fun s : ℂ => b + s ^ e) 0 := analyticAt_const.add (analyticAt_id.pow e)
    exact h.meromorphicAt.congr (Eventually.of_forall fun s => by simp [w946858])

private lemma w723972 (β : Option ℂ) {e : ℕ} (he : 0 < e) (c : ℂ) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), w946858 β e s ≠ c := by
  have w462571 : Tendsto (fun s : ℂ => s ^ e) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have h := (continuous_pow e).tendsto (0 : ℂ)
    rw [zero_pow he.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  have w713276 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 0 := self_mem_nhdsWithin
  cases β with
  | none =>
    have w740289 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s ^ e‖ < 1 / (‖c‖ + 1) :=
      (tendsto_norm_zero.comp w462571).eventually (gt_mem_nhds (by positivity))
    filter_upwards [w713276, w740289] with s hs w387345 h
    simp only [w946858, Option.elim] at h
    have w671154 : s ^ e ≠ 0 := pow_ne_zero _ hs
    have hc : c ≠ 0 := by rintro rfl; exact inv_ne_zero w671154 h
    have h' : s ^ e = c⁻¹ := by rw [← h, inv_inv]
    rw [h', norm_inv] at w387345
    have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc
    rw [inv_eq_one_div, div_lt_div_iff₀ hcpos (by positivity)] at w387345
    linarith
  | some b =>
    by_cases hcb : c = b
    · filter_upwards [w713276] with s hs h
      simp only [w946858, Option.elim, hcb, add_eq_left] at h
      exact pow_ne_zero _ hs h
    · have hpos : 0 < ‖c - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hcb)
      have w740289 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s ^ e‖ < ‖c - b‖ :=
        (tendsto_norm_zero.comp w462571).eventually (gt_mem_nhds hpos)
      filter_upwards [w740289] with s w387345 h
      simp only [w946858, Option.elim] at h
      rw [← h, add_sub_cancel_left] at w387345
      exact lt_irrefl _ w387345

private lemma w416362 {e : ℕ} (he : 0 < e) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ w940834 e r := by
  have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 0 := self_mem_nhdsWithin
  have hc : Continuous fun s : ℂ => ‖s‖ ^ e := continuous_norm.pow _
  have h0 : ‖(0 : ℂ)‖ ^ e < r := by rw [norm_zero, zero_pow he.ne']; exact hr
  have h2 : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ ^ e < r := (hc.tendsto 0).eventually (gt_mem_nhds h0)
  filter_upwards [h1, nhdsWithin_le_nhds h2] with s hs1 w344415
  exact ⟨hs1, w344415⟩

private lemma w427810 {X : Type} (σ : ℂ → X) {κ θ : X → ℝ} {a t : ℝ} (m : ℝ) (hκ : w253765 σ κ a)
    (hθ : w253765 σ θ t) : w253765 σ (fun x => κ x - θ x / m) (a - t / m) := by
  obtain ⟨c₁, h₁⟩ := hκ
  obtain ⟨c₂, h₂⟩ := hθ
  refine ⟨c₁ + |m⁻¹| * c₂, ?_⟩
  filter_upwards [h₁, h₂] with s hs₁ hs₂
  have e : κ (σ s) - θ (σ s) / m - (a - t / m) * Real.log (‖s‖ ^ 2) =
      (κ (σ s) - a * Real.log (‖s‖ ^ 2)) - m⁻¹ * (θ (σ s) - t * Real.log (‖s‖ ^ 2)) := by ring
  rw [e]
  calc _ ≤ |κ (σ s) - a * Real.log (‖s‖ ^ 2)| + |m⁻¹ * (θ (σ s) - t * Real.log (‖s‖ ^ 2))| := abs_sub _ _
    _ ≤ c₁ + |m⁻¹| * c₂ := by rw [abs_mul]; gcongr

private lemma w807096 (a o : ℤ) {t m : ℝ} (hm : 0 < m) (ht : t = 0 ∨ t ≤ -m)
    (h : -1 < (a : ℝ) - t / m + o) : 2 * t / m ≤ (a : ℝ) + o := by
  rcases ht with rfl | ht
  · have h1 : (-1 : ℝ) < ((a + o : ℤ) : ℝ) := by push_cast; simpa using h
    have h2 : (-1 : ℤ) < a + o := by exact_mod_cast h1
    have h3 : (0 : ℝ) ≤ ((a + o : ℤ) : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ a + o by omega)
    push_cast at h3
    simpa using h3
  · have hq : t / m ≤ -1 := by rw [div_le_iff₀ hm]; linarith
    have e : 2 * t / m = 2 * (t / m) := by ring
    rw [e]
    linarith

theorem w206349 : w076931 := by
  intro l w986238 X _ C κ θ m hC hκ hθ hm w472461 w749115
  obtain ⟨k, β, e, σ, r, hE⟩ := l.w076362 X C hC
  obtain ⟨hr, -, w952469, -⟩ := id hE
  obtain ⟨-, -, hInt, w577631, w498103, -, -⟩ := l.w446309 X C k β e σ r hC hE
  obtain ⟨-, -, -, -, -, w064233, -, -, w460489⟩ := l.w998366 1 X C hC
  obtain ⟨w092981, -, -, -, w768011⟩ := l.degree X C hC
  have w420502 : C.w021741 κ := by
    obtain ⟨B, B', hB, hB', rfl⟩ := hκ
    exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')
  have w380176 := (w460489 κ w420502).1
  have w946125 := (w460489 θ hθ).1
  choose w035295 w704178 using fun i => hInt κ i hκ
  choose w482932 w328182 using fun i => w577631 θ i hθ
  have w660186 : ∀ i, ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ w940834 (e i) r := fun i =>
    w416362 (w952469 i).1 hr
  have w691869 : ∀ i, C.w650034 (σ i) := by
    intro i
    have hopen : IsOpen (w940834 (e i) r) :=
      isOpen_ne.inter (isOpen_lt (continuous_norm.pow _) continuous_const)
    refine ⟨?_, fun j => ?_⟩
    · filter_upwards [w660186 i] with s hs
      exact ⟨(w952469 i).2.2.1.continuousAt (hopen.mem_nhds hs), ((w952469 i).2.2.2 s hs).1⟩
    · rw [Subsingleton.elim j 0]
      refine (w291692 (β i) (e i)).congr ?_
      filter_upwards [w660186 i] with s hs
      exact ((w952469 i).2.2.2 s hs).2.symm
  have w671896 : ∀ i ξ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), C.p (σ i s) ≠ ξ := by
    intro i ξ
    filter_upwards [w660186 i, w723972 (β i) (w952469 i).1 (ξ 0)] with s hs w713276 h
    exact w713276 (by rw [← ((w952469 i).2.2.2 s hs).2, h])
  have w749490 : ∀ i, w482932 i = 0 ∨ w482932 i ≤ -m := fun i => w472461 (σ i) (w482932 i) (w691869 i) (w671896 i) (w328182 i)
  have hφc : ContinuousOn (fun x => κ x - θ x / m) C.Ω := w380176.sub (w946125.div_const m)
  have hmo := (w986238.w085301 X C k β e σ r (fun x => κ x - θ x / m) hC hE hφc).1
    (fun i => (w035295 i : ℝ) - w482932 i / m) (fun i => w427810 (σ i) m (w704178 i) (w328182 i))
  have hlt := hmo.mp w749115
  have w424931 : ∀ i, 2 * w482932 i / m ≤ (w035295 i : ℝ) + v028199.w746342 (β i) (e i) := fun i =>
    w807096 _ _ hm (w749490 i) (hlt i)
  have w382465 : C.v838020 κ = -∑ i, (w035295 i : ℝ) := w092981 _ _ (w498103 κ (fun i => (w035295 i : ℝ)) w380176 w704178)
  have w950310 : C.v838020 θ = -∑ i, w482932 i := w092981 _ _ (w498103 θ w482932 w946125 w328182)
  have hg := w986238.w134671 X C k β e σ r 0 1 hC hE w064233 le_rfl
  have d0 : C.v838020 0 = 0 := by
    have := (w768011 0 (Submodule.zero_mem _)).2.1 0
    simpa using this
  simp only [Nat.cast_one, one_smul, zero_add, d0] at hg
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => w424931 i)
  rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  unfold w166840.w236986
  rw [w382465, w950310]
  push_cast
  have e2 : (2 * -∑ i, w482932 i) / m = -((2 * ∑ i, w482932 i) / m) := by ring
  rw [e2]
  linarith

end w439130.w705092.Core
