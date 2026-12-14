import P.M96740

noncomputable section

open Set Filter Topology

namespace w439130.w705092.w823593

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

private theorem w652605 {X : Type} [TopologicalSpace X] {n : ℕ} {U : w166840 X n}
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

theorem w257913 : w296122 := by
  intro w547772 w348956 w507186 w267279 w069873 w144603 n k d X _ U y ψ θ hk w453312 w976298 hy w926297
    w385467
  rcases U.Ω.eq_empty_or_nonempty with hempty | ⟨x₀, hx₀⟩
  · exact ⟨w934625 X, fun σ _ hσ _ => (w652605 hempty σ hσ).elim,
      fun σ _ hσ _ => (w652605 hempty σ hσ).elim⟩
  choose ε hε using fun u => w507186 k d (w547772 (d + 2)).some (w348956 k (d + 2) hk).some u hk
  let Q : w032377 k (d + 2) := ⟨(w547772 (d + 2)).some, (w348956 k (d + 2) hk).some, ε, hε, hk, w453312⟩
  let w265778 : X → w767388 k (d + 2) := fun x => ⟨y x, w926297 x⟩
  have w943999 : Continuous w265778 := hy.subtype_mk _
  obtain ⟨A, Ω, w123348, w561876⟩ := w069873 k d Q (w265778 x₀) ⟨0, hk⟩
  have hmaps : U.Ω ⊆ w265778 ⁻¹' Ω := w976298.subset_isClopen (w561876.1.preimage w943999) ⟨x₀, hx₀, w123348⟩
  have hmono := w144603 k d Q A Ω ⟨0, hk⟩ w561876
  obtain ⟨A', hA'⟩ := w267279 (w767388 k (d + 2)) X A w265778 w943999
  have w691869 : ∀ σ, U.w650034 σ → ∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt (w265778 ∘ σ) s ∧ (w265778 ∘ σ) s ∈ Ω :=
    fun σ hσ => hσ.1.mono fun s hs => ⟨w943999.continuousAt.comp hs.1, hmaps hs.2⟩
  refine ⟨A', fun σ a hσ ha => ?_, fun σ a hσ ha => ?_⟩
  · obtain ⟨N, e, u, w245098, hcusp, hψ, -⟩ := w385467 σ hσ
    rw [w814942 ha hψ]
    exact (hA' σ).1 _ (hmono (w265778 ∘ σ) N e u (w691869 σ hσ) w245098 hcusp).1
  · obtain ⟨N, e, u, w245098, hcusp, -, hθ⟩ := w385467 σ hσ
    have hiff : (e = 0 ∧ (u 0).v645707) ↔ a = 0 :=
      hθ.symm.trans ⟨fun h0 => w814942 ha h0, fun h => h ▸ ha⟩
    have w275348 := (hA' σ).2 _ (hmono (w265778 ∘ σ) N e u (w691869 σ hσ) w245098 hcusp).2
    rwa [hiff] at w275348

end w439130.w705092.w823593
