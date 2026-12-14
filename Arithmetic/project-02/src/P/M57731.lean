import P.M40020

noncomputable section

open Set Filter Topology

namespace w439130.w705092.Order
open w772194 (v506607)

private lemma w060187 {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] [Nonempty Z] {n : ℕ}
    {Ω : Set X} {π : Z → X} (hπ : IsCoveringMapOn π Ω) (hsurj : ∀ x ∈ Ω, ∃ z, π z = x) {O : Set (v506607 n)}
    (hO : IsOpen O) (hc : Convex ℝ O) {σ : v506607 n → X} (hσ : ContinuousOn σ O) (w344819 : ∀ ξ ∈ O, σ ξ ∈ Ω) :
    ∃ τ : v506607 n → Z, ContinuousOn τ O ∧ ∀ ξ ∈ O, π (τ ξ) = σ ξ := by
  rcases O.eq_empty_or_nonempty with rfl | ⟨w545084, w315680⟩
  · exact ⟨fun _ => Classical.arbitrary Z, continuousOn_empty _, fun _ h => h.elim⟩
  have : ContractibleSpace O := hc.contractibleSpace ⟨w545084, w315680⟩
  have : LocallyPathConnectedSpace O := hO.locallyPathConnectedSpace
  obtain ⟨z₀, hz₀⟩ := hsurj _ (w344819 w545084 w315680)
  let f : C(O, X) := ⟨O.domRestrict σ, hσ.domRestrict⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := hπ.existsUnique_continuousMap_lifts f (a₀ := ⟨w545084, w315680⟩) hz₀ fun a => w344819 a a.2
  classical
  refine ⟨fun ξ => if h : ξ ∈ O then F ⟨ξ, h⟩ else z₀, ?_, fun ξ hξ => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert F.continuous using 1
    funext a
    simp [a.2]
  · simp only [hξ, dite_true]
    exact congrFun hF ⟨ξ, hξ⟩

private lemma w331708 {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] {n : ℕ}
    {U : w166840 X n} {π : Z → X} (hπ : IsCoveringMapOn π U.Ω) (hp : ContinuousOn U.p U.Ω)
    (hloc : ∀ O σ, U.w166675 O σ → ∀ ξ ∈ O, ∀ᶠ x in 𝓝[U.Ω] (σ ξ), σ (U.p x) = x) {O : Set (v506607 n)}
    {τ : v506607 n → Z} (hτ : (U.pull π).w166675 O τ) {ξ : v506607 n} (hξ : ξ ∈ O) :
    ∀ᶠ z in 𝓝[π ⁻¹' U.Ω] (τ ξ), τ (U.p (π z)) = z := by
  obtain ⟨hO, w242877, hτ⟩ := hτ
  have h₁ : π (τ ξ) ∈ U.Ω := (hτ ξ hξ).1
  have h₂ : U.p (π (τ ξ)) = ξ := (hτ ξ hξ).2
  have hσ : U.w166675 O (π ∘ τ) :=
    ⟨hO, hπ.continuousOn.comp w242877 fun ζ hζ => (hτ ζ hζ).1, fun ζ hζ => ⟨(hτ ζ hζ).1, (hτ ζ hζ).2⟩⟩
  obtain ⟨e, he, rfl⟩ := hπ.isLocalHomeomorphOn (τ ξ) h₁
  have w628411 : Tendsto e (𝓝[e ⁻¹' U.Ω] (τ ξ)) (𝓝[U.Ω] (e (τ ξ))) :=
    (hπ.continuousAt h₁).continuousWithinAt.tendsto_nhdsWithin fun _ hz => hz
  have w167635 : Tendsto U.p (𝓝[U.Ω] (e (τ ξ))) (𝓝 ξ) := by
    simpa [ContinuousWithinAt, h₂] using hp _ h₁
  have w965594 : Tendsto (fun z => τ (U.p (e z))) (𝓝[e ⁻¹' U.Ω] (τ ξ)) (𝓝 (τ ξ)) :=
    ((w242877.continuousAt (hO.mem_nhds hξ)).tendsto).comp (w167635.comp w628411)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds he), w965594 (e.open_source.mem_nhds he),
    w628411.eventually (hloc O _ hσ ξ hξ), (w167635.comp w628411) (hO.mem_nhds hξ)] with z hz hz' w305231 w490566
  exact e.injOn hz' hz w305231

theorem w725307 : w495261 := by
  intro w727006 n X Z G _ _ _ _ U π hU hP
  obtain ⟨hpc, -, hsplit, hloc, -⟩ := w727006.w793227 n X U hU
  have w424751 : ∀ O τ, (U.pull π).w166675 O τ → U.w166675 O (π ∘ τ) := fun O τ ⟨hO, w242877, hτ⟩ =>
    ⟨hO, hP.covering.continuousOn.comp w242877 fun ζ hζ => (hτ ζ hζ).1, fun ζ hζ => ⟨(hτ ζ hζ).1, (hτ ζ hζ).2⟩⟩
  have w208364 : ∀ O τ (g : G), (U.pull π).w166675 O τ → (U.pull π).w166675 O fun ξ => g • τ ξ :=
    fun O τ g ⟨hO, w242877, hτ⟩ => ⟨hO, (hP.cont g).comp_continuousOn w242877, fun ζ hζ => by
      show π (g • τ ζ) ∈ U.Ω ∧ U.p (π (g • τ ζ)) = ζ
      rw [hP.inv]
      exact hτ ζ hζ⟩
  have hinv : ∀ O τ, (U.pull π).w166675 O τ → ∀ ξ ∈ O, ∀ᶠ z in 𝓝[π ⁻¹' U.Ω] (τ ξ), τ (U.p (π z)) = z :=
    fun O τ hτ ξ hξ => w331708 hP.covering hpc hloc hτ hξ
  have hlift : ∀ O : Set (v506607 n), IsOpen O → Convex ℝ O → (∀ ξ ∈ O, MvPolynomial.eval ξ U.Δ ≠ 0) →
      ∃ τ : Fin U.v957260 → v506607 n → Z, (∀ i, (U.pull π).w166675 O (τ i)) ∧
        ∀ ξ ∈ O, BijOn (fun i => π (τ i ξ)) univ (U.v288850 ξ) := by
    intro O hO hc hΔ
    obtain ⟨σ, hσ, hbij⟩ := hsplit O hO hc hΔ
    rcases isEmpty_or_nonempty Z with w512847 | w512847
    · have w976298 : U.Ω = ∅ := eq_empty_of_forall_notMem fun x hx => (hP.surj x hx).elim fun z _ => w512847.elim z
      have w795580 : U.v957260 = 0 := by simp [w166840.v957260, w166840.v288850, w976298]
      have : IsEmpty (Fin U.v957260) := by rw [w795580]; infer_instance
      refine ⟨isEmptyElim, isEmptyElim, fun ξ _ => ?_⟩
      rw [w166840.v288850, w976298, empty_inter, univ_eq_empty_iff.mpr inferInstance]
      exact bijOn_empty _
    have h := fun i => w060187 hP.covering hP.surj hO hc (hσ i).2.1 fun ξ hξ => ((hσ i).2.2 ξ hξ).1
    choose τ w242877 w447500 using h
    refine ⟨τ, fun i => ⟨hO, w242877 i, fun ξ hξ => ?_⟩, fun ξ hξ => (hbij ξ hξ).congr fun i _ => (w447500 i ξ hξ).symm⟩
    show π (τ i ξ) ∈ U.Ω ∧ U.p (π (τ i ξ)) = ξ
    rw [w447500 i ξ hξ]
    exact (hσ i).2.2 ξ hξ
  refine ⟨hlift, fun O τ hτ => ⟨w424751 O τ hτ, fun g => w208364 O τ g hτ, hinv O τ hτ⟩, fun z hz => ?_, ?_⟩
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
      (isOpen_ne_fun (MvPolynomial.continuous_eval U.Δ) continuous_const) _ (hU.2.1 (π z) hz)
    obtain ⟨τ, hτ, hbij⟩ := hlift _ Metric.isOpen_ball (convex_ball _ r) fun ξ hξ => hball hξ
    obtain ⟨i, -, hi⟩ := (hbij _ (Metric.mem_ball_self hr)).surjOn ⟨hz, rfl⟩
    have hi' : π (τ i (U.p (π z))) = π z := hi
    obtain ⟨g, hg, -⟩ := hP.trans (τ i (U.p (π z))) z (by rw [hi']; exact hz) hi'.symm
    exact ⟨_, _, w208364 _ _ g (hτ i), Metric.mem_ball_self hr, hg⟩
  · intro O τ O' τ' ξ hτ hτ' hξ w474137 heq
    obtain ⟨g, hg, -⟩ := hP.trans (τ ξ) (τ' ξ) (hτ.2.2 ξ hξ).1 heq
    have w741465 := w208364 O τ g hτ
    have ht : Tendsto (fun ζ => g • τ ζ) (𝓝 ξ) (𝓝[π ⁻¹' U.Ω] (τ' ξ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hg ▸ (w741465.2.1.continuousAt (w741465.1.mem_nhds hξ)).tendsto, ?_⟩
      filter_upwards [w741465.1.mem_nhds hξ] with ζ hζ using (w741465.2.2 ζ hζ).1
    refine ⟨g, ?_⟩
    filter_upwards [ht.eventually (hinv O' τ' hτ' ξ w474137), w741465.1.mem_nhds hξ] with ζ h₁ hζ
    have h₂ : U.p (π (g • τ ζ)) = ζ := (w741465.2.2 ζ hζ).2
    rwa [h₂] at h₁

end w439130.w705092.Order
