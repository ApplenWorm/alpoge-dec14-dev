import P.M28213

noncomputable section

open Set Filter Topology

namespace w439130.w705092.w494574.w561867

private theorem w814942 {X : Type} {σ : ℂ → X} {φ : X → ℝ} {a b : ℝ}
    (ha : w253765 σ φ a) (hb : w253765 σ φ b) : a = b := by
  obtain ⟨c, hc⟩ := ha
  obtain ⟨c', hc'⟩ := hb
  by_contra hab
  have hpos : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hab)
  have w463900 : Tendsto (fun s : ℂ => Real.log (‖s‖ ^ 2)) (𝓝[≠] 0) atBot := by
    have w365541 : (fun s : ℂ => Real.log (‖s‖ ^ 2)) = fun s => 2 * Real.log ‖s‖ := by
      funext s
      rw [Real.log_pow]
      norm_num
    rw [w365541]
    exact (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero).const_mul_atBot two_pos
  obtain ⟨s, hs, hs', w721173⟩ :=
    (hc.and (hc'.and (w463900.eventually (eventually_le_atBot (-((c + c' + 1) / |a - b|)))))).exists
  have hcpos : 0 ≤ c := (abs_nonneg _).trans hs
  have w167305 : 0 ≤ c' := (abs_nonneg _).trans hs'
  set L := Real.log (‖s‖ ^ 2)
  have hdiff : |(a - b) * L| ≤ c + c' := by
    have hsplit : (a - b) * L = (φ (σ s) - b * L) - (φ (σ s) - a * L) := by ring
    rw [hsplit]
    exact (abs_sub _ _).trans (by linarith)
  rw [abs_mul] at hdiff
  have hL : (c + c' + 1) / |a - b| ≤ |L| := by
    have := neg_abs_le L
    linarith
  rw [div_le_iff₀ hpos] at hL
  nlinarith

private theorem w652605 {X : Type} [TopologicalSpace X] {m : ℕ} {U : w166840 X m}
    (hU : U.Ω = ∅) (σ : ℂ → X) : ¬U.w650034 σ := by
  intro hσ
  obtain ⟨s, -, hs⟩ := hσ.1.exists
  rw [hU] at hs
  exact hs

private theorem w986747 {X : Type} [TopologicalSpace X] : IsCoveringMapOn (id : X → X) univ := by
  intro x _
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit)
    ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ,
      (Homeomorph.setCongr (preimage_id)).trans (Homeomorph.prodPUnit _).symm, fun _ => rfl⟩

@[instance_reducible]
private def w849361 (Z : Type) : MulAction Unit Z where
  smul _ z := z
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private def w934625 (X : Type) [TopologicalSpace X] : v298554 X where
  G := Unit
  Z := X
  act := w849361 X
  π := id
  principal := by
    let := w849361 X
    exact
      { covering := w986747
        cont := fun _ => continuous_id
        inv := fun _ _ => rfl
        surj := fun x _ => ⟨x, rfl⟩
        trans := fun z z' _ h => ⟨(), h.symm, fun _ _ => rfl⟩ }
  N _ := ⊤
  residual := ⟨fun _ => ⟨inferInstance, inferInstance⟩, fun g hg => (hg rfl).elim⟩
  anti _ _ _ := le_rfl
  free g _ _ _ := rfl
  T := Unit
  w167406 := w849361 Unit
  t₀ := ()
  c _ _ := 0
  w292255 := ⟨fun _ _ => by simp, fun _ _ _ => by simp [Order.w938861], fun _ _ _ _ => by simp; positivity⟩
  w475532 _ _ _ := rfl

theorem w206095 : w040032 := by
  intro w265778 w244211 w992679 w557279 m k d n X _ U y ψ θ hk w453312 w976298 hy w926297 w385467
  rcases U.Ω.eq_empty_or_nonempty with hempty | ⟨x₀, hx₀⟩
  · exact ⟨w934625 X, fun σ _ hσ _ => (w652605 hempty σ hσ).elim,
      fun σ _ hσ _ => (w652605 hempty σ hσ).elim⟩
  let Q : w653334 k d n := (w244211 k d n hk w453312).some
  let w253013 : X → w514595 k (d + 2) n := fun x => ⟨y x, w926297 x⟩
  have w365556 : Continuous w253013 := hy.subtype_mk _
  obtain ⟨A, Ω, w123348, w561876⟩ := w992679 k d n Q (w253013 x₀) ⟨0, hk⟩
  have hmaps : U.Ω ⊆ w253013 ⁻¹' Ω := w976298.subset_isClopen (w561876.1.preimage w365556) ⟨x₀, hx₀, w123348⟩
  have hmono := w557279 k d n Q A Ω ⟨0, hk⟩ w561876
  obtain ⟨A', hA'⟩ := w265778.w267279 (w514595 k (d + 2) n) X A w253013 w365556
  have w691869 : ∀ σ, U.w650034 σ → ∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt (w253013 ∘ σ) s ∧ (w253013 ∘ σ) s ∈ Ω :=
    fun σ hσ => hσ.1.mono fun s hs => ⟨w365556.continuousAt.comp hs.1, hmaps hs.2⟩
  refine ⟨A', fun σ a hσ ha => ?_, fun σ a hσ ha => ?_⟩
  · obtain ⟨N, e, u, w245098, hψ, -⟩ := (w385467 σ hσ).1
    rw [w814942 ha hψ]
    exact (hA' σ).1 _ (hmono (w253013 ∘ σ) N e u (w691869 σ hσ) w245098).1
  · refine (hA' σ).2 (a = 0) ?_
    by_cases ha0 : a = 0
    · subst ha0
      obtain ⟨N, u, w245098, hnormal⟩ := (w385467 σ hσ).2 ha
      have hiff : ((0 : ℤ) = 0 ∧ (u 0).v645707) = ((0 : ℝ) = 0) := propext ⟨fun _ => rfl, fun _ => ⟨rfl, hnormal⟩⟩
      have hbase := (hmono (w253013 ∘ σ) N 0 u (w691869 σ hσ) w245098).2
      rwa [hiff] at hbase
    · obtain ⟨N, e, u, w245098, -, hθ⟩ := (w385467 σ hσ).1
      have hiff : (e = 0 ∧ (u 0).v645707) = (a = 0) :=
        propext ⟨fun h => w814942 ha (hθ h.1 h.2), fun h => (ha0 h).elim⟩
      have hbase := (hmono (w253013 ∘ σ) N e u (w691869 σ hσ) w245098).2
      rwa [hiff] at hbase

end w439130.w705092.w494574.w561867
