import P.M50454

noncomputable section

namespace w439130.w705092.v028199

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open w772194 (v506607 w142498)

namespace w006594

theorem w202280 {X : Type} (Ω : Set X) (σ : ℂ → X) (θ : X → ℝ) (t K : ℝ)
    (w976298 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), σ s ∈ Ω) (hK : ∀ x ∈ Ω, 0 ≤ θ x + K)
    (ht : w253765 σ θ t) : t ≤ 0 := by
  by_contra h
  replace h := not_le.mp h
  obtain ⟨c, hc⟩ := ht
  have w463900 : Tendsto (fun s : ℂ => Real.log (‖s‖ ^ 2)) (𝓝[≠] (0 : ℂ)) atBot := by
    simp_rw [Real.log_pow]
    push_cast
    exact (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero).const_mul_atBot two_pos
  obtain ⟨s, hs1, w344415, w874173⟩ :=
    ((w463900.eventually_lt_atBot ((-K - c - 1) / t)).and (hc.and w976298)).exists
  have h1 := (lt_div_iff₀ h).mp hs1
  have h2 := (abs_le.mp w344415).2
  have h3 := hK _ w874173
  nlinarith

theorem w194239 {X : Type} (σ : ℂ → X) (κ θ : X → ℝ) (a t ε : ℝ) (hκ : w253765 σ κ a)
    (hθ : w253765 σ θ t) : w253765 σ (fun x => κ x - ε * θ x) (a - ε * t) := by
  obtain ⟨c1, h1⟩ := hκ
  obtain ⟨c2, h2⟩ := hθ
  refine ⟨c1 + |ε| * c2, ?_⟩
  filter_upwards [h1, h2] with s hs1 w344415
  have e : κ (σ s) - ε * θ (σ s) - (a - ε * t) * Real.log (‖s‖ ^ 2) =
      (κ (σ s) - a * Real.log (‖s‖ ^ 2)) - ε * (θ (σ s) - t * Real.log (‖s‖ ^ 2)) := by ring
  rw [e]
  calc _ ≤ |κ (σ s) - a * Real.log (‖s‖ ^ 2)| + |ε * (θ (σ s) - t * Real.log (‖s‖ ^ 2))| :=
        abs_sub _ _
    _ ≤ c1 + |ε| * c2 := by rw [abs_mul]; gcongr

theorem w404020 (a t o : ℤ) (ε : ℝ) (ht : t ≤ 0)
    (h : -1 < (a : ℝ) - ε * t + o) : (1 + ε) * (t : ℝ) ≤ (a : ℝ) + o := by
  rcases lt_or_eq_of_le ht with ht' | ht'
  · have h1 : t ≤ 0 - 1 := Int.le_sub_one_of_lt ht'
    have h2 : (t : ℝ) ≤ -1 := by exact_mod_cast h1
    nlinarith
  · subst ht'
    have h1 : (-1 : ℝ) < ((a + o : ℤ) : ℝ) := by push_cast; simpa using h
    have h2 : (-1 : ℤ) < a + o := by exact_mod_cast h1
    have h3 : (0 : ℤ) ≤ a + o := by omega
    have h4 : (0 : ℝ) ≤ ((a + o : ℤ) : ℝ) := by exact_mod_cast h3
    push_cast at h4
    simpa using h4

end w006594

theorem w006594 : w819936 := by
  intro l w174694 w355375 X _ C κ θ ε hC hκ hθ w965683 hε w749115
  obtain ⟨k, β, e, σ, r, hE⟩ := l.w076362 X C hC
  obtain ⟨hr, -, w952469, -⟩ := id hE
  obtain ⟨-, -, hInt, -, w498103, -, -⟩ := l.w446309 X C k β e σ r hC hE
  obtain ⟨-, -, -, -, -, w064233, -, -, w460489⟩ := l.w998366 1 X C hC
  obtain ⟨w092981, -, -, -, w768011⟩ := l.degree X C hC
  have w050328 : ∀ φ, C.v414791 φ → C.w021741 φ := by
    rintro φ ⟨B, B', hB, hB', rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')
  have w380176 := (w460489 κ (w050328 κ hκ)).1
  have w946125 := (w460489 θ (w050328 θ hθ)).1
  choose w035295 w704178 using fun i => hInt κ i hκ
  choose w482932 w328182 using fun i => hInt θ i hθ
  have hφc : ContinuousOn (fun x => κ x - ε * θ x) C.Ω := w380176.sub (continuousOn_const.mul w946125)
  have w472461 := (w174694 X C k β e σ r (fun x => κ x - ε * θ x) hC hE hφc).1
    (fun i => (w035295 i : ℝ) - ε * w482932 i)
    (fun i => w006594.w194239 _ _ _ _ _ _ (w704178 i) (w328182 i))
  have hlt := w472461.mp w749115
  obtain ⟨K, hK⟩ : ∃ K, ∀ x ∈ C.Ω, (0 : X → ℝ) x ≤ θ x + K := w965683
  have w534937 : ∀ i, w482932 i ≤ 0 := by
    intro i
    have w660186 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), σ i s ∈ C.Ω := by
      have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 0 := self_mem_nhdsWithin
      have hc : Continuous fun s : ℂ => ‖s‖ ^ e i := continuous_norm.pow _
      have h0 : ‖(0 : ℂ)‖ ^ e i < r := by
        rw [norm_zero, zero_pow (ne_of_gt (w952469 i).1)]
        exact hr
      have h2 : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ ^ e i < r := (hc.tendsto 0).eventually (gt_mem_nhds h0)
      filter_upwards [h1, nhdsWithin_le_nhds h2] with s hs1 w344415
      have hs : s ∈ w940834 (e i) r := by
        exact ⟨hs1, w344415⟩
      exact ((w952469 i).2.2.2 s hs).1
    have := w006594.w202280 C.Ω (σ i) θ (w482932 i) K w660186 (fun x hx => hK x hx) (w328182 i)
    exact_mod_cast this
  have w424931 : ∀ i, (1 + ε) * (w482932 i : ℝ) ≤ w035295 i + w746342 (β i) (e i) := fun i =>
    w006594.w404020 _ _ _ ε (w534937 i) (hlt i)
  have w382465 : C.v838020 κ = -∑ i, (w035295 i : ℝ) :=
    w092981 _ _ (w498103 κ (fun i => (w035295 i : ℝ)) w380176 w704178)
  have w950310 : C.v838020 θ = -∑ i, (w482932 i : ℝ) :=
    w092981 _ _ (w498103 θ (fun i => (w482932 i : ℝ)) w946125 w328182)
  have hg := w355375 X C k β e σ r 0 1 hC hE w064233 le_rfl
  have d0 : C.v838020 0 = 0 := by
    have := (w768011 0 (Submodule.zero_mem _)).2.1 0
    simpa using this
  simp only [Nat.cast_one, one_smul, zero_add, d0] at hg
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => w424931 i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  unfold w166840.w236986
  rw [w382465, w950310]
  push_cast
  linarith

end w439130.w705092.v028199
