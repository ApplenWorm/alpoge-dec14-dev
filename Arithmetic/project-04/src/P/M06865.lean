import P.M51216

noncomputable section

open Set Filter Topology

namespace w439130.w705092.w057328
open w772194 (v506607)

variable {n : ℕ}

private lemma w122009 {O : Set (v506607 n)} (hO : IsOpen O) (hc : Convex ℝ O)
    (a v : v506607 n) : IsOpen {l : ℂ | a + l • v ∈ O} ∧ Convex ℝ {l : ℂ | a + l • v ∈ O} := by
  refine ⟨hO.preimage (by fun_prop), ?_⟩
  have w745081 : IsLinearMap ℝ fun l : ℂ => l • v :=
    ⟨fun l m => add_smul l m v, fun c l => smul_assoc c l v⟩
  exact (hc.translate_preimage_right a).is_linear_preimage w745081

private lemma w490580 {O : Set (v506607 n)} {h : v506607 n → ℂ} (hO : IsOpen O)
    (hc : Convex ℝ O) (hh : DifferentiableOn ℂ h O) {a v : v506607 n} (ha : a ∈ O) (ha0 : h a ≠ 0)
    {l : ℂ} (hl : a + l • v ∈ O) : ∀ᶠ w in 𝓝[≠] l, h (a + w • v) ≠ 0 := by
  obtain ⟨w270582, hLc⟩ := w122009 hO hc a v
  set L := {l : ℂ | a + l • v ∈ O}
  have hd : DifferentiableOn ℂ (fun l : ℂ => h (a + l • v)) L :=
    hh.comp (by fun_prop) (fun l hl => hl)
  have han := hd.analyticOnNhd w270582
  rcases (han l hl).eventually_eq_zero_or_eventually_ne_zero with h0 | h0
  · have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hLc.isPreconnected hl h0
      (show (0 : ℂ) ∈ L by simpa [L] using ha)
    exact absurd (by simpa using this) ha0
  · exact h0

private lemma w079067 (l : ℂ) : Tendsto (fun s : ℂ => l + s) (𝓝[≠] 0) (𝓝[≠] l) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun s hs => ?_⟩
  · exact ((continuous_const.add continuous_id).tendsto' 0 l (add_zero l)).mono_left
      nhdsWithin_le_nhds
  · simpa using hs

private lemma w474851 (hPL : w963007) {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z]
    [Group G] [MulAction G Z] {π : Z → X} {x : v506607 n → X} {O : Set (v506607 n)} {h : v506607 n → ℂ}
    (hπ : Order.v431334 G π univ) (hO : IsOpen O) (hc : Convex ℝ O) (hh : DifferentiableOn ℂ h O)
    (hx : ContinuousOn x {ζ ∈ O | h ζ ≠ 0})
    (w645889 : ∀ ζ ∈ O, ∀ v, (∀ᶠ s in 𝓝[≠] (0 : ℂ), h (ζ + s • v) ≠ 0) →
      w218170 G π (fun s => x (ζ + s • v)) (· = 1))
    {a : v506607 n} (ha : a ∈ {ζ ∈ O | h ζ ≠ 0}) (b : v506607 n) {z : Z} (hz : π z = x a) :
    IsPreconnected {l : ℂ | a + l • (b - a) ∈ {ζ ∈ O | h ζ ≠ 0}} ∧
      ∃ τ : ℂ → Z, ContinuousOn τ {l : ℂ | a + l • (b - a) ∈ {ζ ∈ O | h ζ ≠ 0}} ∧ τ 0 = z ∧
        (∀ s, π (τ s) = x (a + s • (b - a))) ∧ (b = a → τ 1 = z) := by
  obtain ⟨w270582, hLc⟩ := w122009 hO hc a (b - a)
  have key := hPL X Z G π (fun l => x (a + l • (b - a))) {l : ℂ | a + l • (b - a) ∈ O}
    {l : ℂ | a + l • (b - a) ∈ {ζ ∈ O | h ζ ≠ 0}} hπ w270582 hLc (fun l hl => hl.1)
    (fun l hl => by
      filter_upwards [w490580 hO hc hh ha.1 ha.2 hl,
        eventually_nhdsWithin_of_eventually_nhds (w270582.mem_nhds hl)] with w hw w322930
      exact ⟨w322930, hw⟩)
    (hx.comp (by fun_prop) (fun l hl => hl))
    (fun l hl => by
      have w000881 := (w079067 l).eventually
        (w490580 hO hc hh ha.1 ha.2 (v := b - a) hl.1)
      have heq : ∀ s : ℂ, a + (l + s) • (b - a) = (a + l • (b - a)) + s • (b - a) := fun s => by
        rw [add_smul, add_assoc]
      simp only [heq] at w000881 ⊢
      exact w645889 _ hl.1 _ w000881)
  refine ⟨key.1, ?_⟩
  by_cases hba : b = a
  · subst hba
    exact ⟨fun _ => z, continuousOn_const, rfl, fun s => by simpa using hz, fun _ => rfl⟩
  · obtain ⟨τ, w242877, w551961, w447500⟩ := key.2 0 z (by simpa using hz)
    exact ⟨τ, w242877, w551961, w447500, fun h' => absurd h' hba⟩

private lemma w588405 (hPL : w963007) (w204204 : w009535) {X Z G : Type} [TopologicalSpace X]
    [TopologicalSpace Z] [Group G] [MulAction G Z] {π : Z → X} {x : v506607 n → X}
    {O : Set (v506607 n)} {h : v506607 n → ℂ} (hπ : Order.v431334 G π univ) (hO : IsOpen O)
    (hc : Convex ℝ O) (hh : DifferentiableOn ℂ h O) (hx : ContinuousOn x {ζ ∈ O | h ζ ≠ 0})
    (w645889 : ∀ ζ ∈ O, ∀ v, (∀ᶠ s in 𝓝[≠] (0 : ℂ), h (ζ + s • v) ≠ 0) →
      w218170 G π (fun s => x (ζ + s • v)) (· = 1))
    {a : v506607 n} (ha : a ∈ {ζ ∈ O | h ζ ≠ 0}) {z : Z} (hz : π z = x a) :
    ∃ τ : v506607 n → Z, ContinuousOn τ {ζ ∈ O | h ζ ≠ 0} ∧ τ a = z ∧ ∀ ξ, π (τ ξ) = x ξ := by
  classical
  set S := {ζ ∈ O | h ζ ≠ 0}
  have hSo : IsOpen S := hh.continuousOn.isOpen_inter_preimage hO isOpen_compl_singleton
  choose w575776 w242877 w551961 w447500 w035608 using fun p : S => (w474851 hPL hπ hO hc hh hx w645889 ha p hz).2
  have hcov : IsCoveringMap π := isCoveringMap_iff_isCoveringMapOn_univ.2 hπ.covering
  have w706694 : Continuous fun q : S × ℂ => a + q.2 • ((q.1 : v506607 n) - a) := by fun_prop
  have hcont : Continuous fun p : S => w575776 p 1 := by
    refine w204204 S X Z π {q : S × ℂ | a + q.2 • ((q.1 : v506607 n) - a) ∈ S} (fun q => w575776 q.1 q.2) hcov
      (hSo.preimage w706694) ?_ (fun p => ⟨by simpa using ha, by simp,
        (w474851 hPL hπ hO hc hh hx w645889 ha p hz).1, w242877 p⟩)
      (continuous_const.congr fun p => (w551961 p).symm)
    exact (hx.comp w706694.continuousOn fun q hq => hq).congr fun q _ => w447500 q.1 q.2
  have hsurj : ∀ ξ, ∃ z', π z' = x ξ := fun ξ => hπ.surj _ (mem_univ _)
  refine ⟨fun ξ => if hξ : ξ ∈ S then w575776 ⟨ξ, hξ⟩ 1 else (hsurj ξ).choose, ?_, ?_, fun ξ => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine hcont.congr fun p => ?_
    simp [p.2]
  · simp [ha, w035608 ⟨a, ha⟩ rfl]
  · by_cases hξ : ξ ∈ S
    · simpa [hξ] using w447500 ⟨ξ, hξ⟩ 1
    · simpa [hξ] using (hsurj ξ).choose_spec

theorem w406888 : w152025 := by
  intro hPL w204204 n X Z G _ _ _ _ π x O h hπ hO hc hh hx w645889
  set S := {ζ ∈ O | h ζ ≠ 0}
  have hsurj : ∀ ξ, ∃ z', π z' = x ξ := fun ξ => hπ.surj _ (mem_univ _)
  refine ⟨?_, fun ζ z hz => ?_⟩
  · rcases S.eq_empty_or_nonempty with hS | ⟨a, ha⟩
    · rw [hS]
      exact isPreconnected_empty
    · refine isPreconnected_of_forall a fun p hp => ⟨(fun l : ℂ => a + l • (p - a)) ''
        {l : ℂ | a + l • (p - a) ∈ S}, ?_, ⟨0, by simpa using ha, by simp⟩,
        ⟨1, by simpa using hp, by simp⟩, ?_⟩
      · rintro _ ⟨l, hl, rfl⟩
        exact hl
      · exact (w474851 hPL hπ hO hc hh hx w645889 ha p (hsurj a).choose_spec).1.image _
          (by fun_prop)
  by_cases hζ : ζ ∈ S
  · exact w588405 hPL w204204 hπ hO hc hh hx w645889 hζ hz
  have w242663 : ∃ τ₀ : v506607 n → Z, ContinuousOn τ₀ S ∧ ∀ ξ, π (τ₀ ξ) = x ξ := by
    rcases S.eq_empty_or_nonempty with hS | ⟨a, ha⟩
    · exact ⟨fun ξ => (hsurj ξ).choose, by rw [hS]; exact continuousOn_empty _,
        fun ξ => (hsurj ξ).choose_spec⟩
    · obtain ⟨τ, w242877, -, w447500⟩ := w588405 hPL w204204 hπ hO hc hh hx w645889 ha (hsurj a).choose_spec
      exact ⟨τ, w242877, w447500⟩
  obtain ⟨τ₀, w242877, w447500⟩ := w242663
  refine ⟨Function.update τ₀ ζ z, w242877.congr fun ξ hξ => ?_, by simp, fun ξ => ?_⟩
  · rw [Function.update_of_ne (by rintro rfl; exact hζ hξ)]
  · by_cases hξ : ξ = ζ
    · subst hξ
      simpa using hz
    · rw [Function.update_of_ne hξ]
      exact w447500 ξ

end w439130.w705092.w057328
