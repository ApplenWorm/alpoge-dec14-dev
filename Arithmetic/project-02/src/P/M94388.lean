import P.M50856

noncomputable section

open Metric Set Filter Topology

namespace w439130.w705092.v746865
open w772194 (v506607)

variable {n : ℕ}

private theorem w060187 {E B : Type} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
    {s : Set B} (hp : IsCoveringMapOn p s) {O : Set (v506607 n)} (hO : Convex ℝ O) {f : v506607 n → B}
    (hf : ContinuousOn f O) (w596599 : MapsTo f O s) {w183258 : v506607 n} (h₀ : w183258 ∈ O) {e₀ : E} (he : p e₀ = f w183258) :
    ∃ g : v506607 n → E, ContinuousOn g O ∧ g w183258 = e₀ ∧ ∀ ζ ∈ O, p (g ζ) = f ζ := by
  have : ContractibleSpace O := hO.contractibleSpace ⟨w183258, h₀⟩
  have : LocallyPathConnectedSpace O := hO.locallyPathConnectedSpace
  obtain ⟨F, ⟨hF₀, hF⟩, -⟩ := hp.existsUnique_continuousMap_lifts (A := O)
    ⟨O.domRestrict f, hf.domRestrict⟩ (a₀ := ⟨w183258, h₀⟩) he (fun a => w596599 a.2)
  classical
  refine ⟨fun ζ => if h : ζ ∈ O then F ⟨ζ, h⟩ else e₀, ?_, by simp [h₀, hF₀], fun ζ hζ => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert F.continuous using 1
    ext ⟨ζ, h⟩
    simp [h]
  · dsimp only
    split_ifs
    exact congrFun hF ⟨ζ, hζ⟩

private theorem w820119 {E B : Type} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
    {s : Set B} (hp : IsCoveringMapOn p s) {O : Set (v506607 n)} (hO : Convex ℝ O) {g₁ g₂ : v506607 n → E}
    (h₁ : ContinuousOn g₁ O) (h₂ : ContinuousOn g₂ O) (hs : ∀ ζ ∈ O, p (g₁ ζ) ∈ s)
    (hp₁₂ : ∀ ζ ∈ O, p (g₁ ζ) = p (g₂ ζ)) {ζ₁ : v506607 n} (hζ₁ : ζ₁ ∈ O) (h : g₁ ζ₁ = g₂ ζ₁) :
    EqOn g₁ g₂ O := by
  have : ContractibleSpace O := hO.contractibleSpace ⟨ζ₁, hζ₁⟩
  have : LocallyPathConnectedSpace O := hO.locallyPathConnectedSpace
  have hf : ContinuousOn (fun ζ => p (g₁ ζ)) O := hp.continuousOn.comp h₁ (fun ζ hζ => hs ζ hζ)
  obtain ⟨F, -, hF⟩ := hp.existsUnique_continuousMap_lifts (A := O)
    ⟨O.domRestrict fun ζ => p (g₁ ζ), hf.domRestrict⟩ (a₀ := ⟨ζ₁, hζ₁⟩) (e₀ := g₁ ζ₁) rfl (fun a => hs a.1 a.2)
  have e₁ := hF ⟨O.domRestrict g₁, h₁.domRestrict⟩ ⟨rfl, rfl⟩
  have e₂ := hF ⟨O.domRestrict g₂, h₂.domRestrict⟩ ⟨h.symm, funext fun a => (hp₁₂ a.1 a.2).symm⟩
  intro ζ hζ
  exact congrArg (fun F : C(O, E) => F ⟨ζ, hζ⟩) (e₁.trans e₂.symm)

theorem w641237 : w017254 := by
  intro hconn n d e X X' _ _ V y π O ι Y w183258 z₀ hcov hlift hO hconv w291618 hY w334854 w856923 w826227 hz₀
  obtain ⟨E, κ, hκ, w450747, hinj⟩ := hlift
  set O' := {ζ ∈ O | MvPolynomial.eval ζ V.Δ ≠ 0}
  have w494166 : IsOpen O' := w291618.1
  have w716877 : O' ⊆ O := fun ζ h => h.1
  have hΔ : V.Δ ≠ 0 := fun h => w826227 (by simp [h])
  have hpre : IsPreconnected O' := (hconn n O V.Δ hO hΔ).2.2 hconv
  have h₀' : w183258 ∈ O' := ⟨w856923, w826227⟩
  have w571957 : ∀ ζ ∈ O', Y ζ = y (ι ζ) := fun ζ h => (w334854 ζ h.1).2 h.2
  obtain ⟨Ŷ, w309152, w186038, w410537⟩ := w060187 E.covering hconv hY (fun ζ hζ => (w334854 ζ hζ).1) w856923
    (e₀ := κ z₀) (by rw [w450747, hz₀, w571957 w183258 h₀'])
  have key : ∀ ζ₁ ∈ O', ∃ r > 0, ball ζ₁ r ⊆ O' ∧ ∀ ζ₂ ∈ ball ζ₁ r, ∀ z₂, π z₂ = ι ζ₂ → κ z₂ = Ŷ ζ₂ →
      ∃ σ : v506607 n → X', ContinuousOn σ (ball ζ₁ r) ∧ ∀ ζ ∈ ball ζ₁ r, π (σ ζ) = ι ζ ∧ κ (σ ζ) = Ŷ ζ := by
    intro ζ₁ hζ₁
    obtain ⟨r, hr, w831384⟩ := Metric.isOpen_iff.1 w494166 ζ₁ hζ₁
    refine ⟨r, hr, w831384, fun ζ₂ hζ₂ z₂ hπ hκ₂ => ?_⟩
    obtain ⟨σ, w617200, w873795, hσ⟩ := w060187 hcov.1 (convex_ball ζ₁ r) (w291618.2.1.mono w831384)
      (fun ζ hζ => (w291618.2.2 ζ (w831384 hζ)).1) hζ₂ hπ
    have heq : EqOn (fun ζ => κ (σ ζ)) Ŷ (ball ζ₁ r) := by
      refine w820119 E.covering (convex_ball ζ₁ r) (hκ.comp_continuousOn w617200)
        (w309152.mono (w831384.trans w716877)) (fun ζ hζ => ?_) (fun ζ hζ => ?_) hζ₂ (by simp [w873795, hκ₂])
      · rw [w450747, hσ ζ hζ, ← w571957 ζ (w831384 hζ)]
        exact (w334854 ζ (w716877 (w831384 hζ))).1
      · rw [w450747, hσ ζ hζ, w410537 ζ (w716877 (w831384 hζ)), w571957 ζ (w831384 hζ)]
    exact ⟨σ, w617200, fun ζ hζ => ⟨hσ ζ hζ, heq hζ⟩⟩
  set S := {ζ | ∃ z, π z = ι ζ ∧ κ z = Ŷ ζ}
  have w846333 : ∀ ζ₁ ∈ O', ∃ r > 0, (ball ζ₁ r ∩ S).Nonempty → ζ₁ ∈ interior S := by
    intro ζ₁ hζ₁
    obtain ⟨r, hr, -, hσ⟩ := key ζ₁ hζ₁
    refine ⟨r, hr, fun ⟨ζ₂, hζ₂, z₂, hπ, hκ₂⟩ => ?_⟩
    obtain ⟨σ, -, hσ'⟩ := hσ ζ₂ hζ₂ z₂ hπ hκ₂
    exact mem_interior.2 ⟨ball ζ₁ r, fun ζ hζ => ⟨σ ζ, hσ' ζ hζ⟩, isOpen_ball, mem_ball_self hr⟩
  have w799368 : O' ⊆ interior S := by
    refine hpre.subset_of_closure_inter_subset isOpen_interior ⟨w183258, h₀', ?_⟩ ?_
    · obtain ⟨r, hr, h⟩ := w846333 w183258 h₀'
      exact h ⟨w183258, mem_ball_self hr, z₀, hz₀, w186038.symm⟩
    · rintro ζ ⟨w005232, hζ⟩
      obtain ⟨r, hr, h⟩ := w846333 ζ hζ
      obtain ⟨ζ₂, w072401, hζ₂⟩ := Metric.mem_closure_iff.1 w005232 r hr
      exact h ⟨ζ₂, by rw [mem_ball, dist_comm]; exact hζ₂, interior_subset w072401⟩
  have hS : ∀ ζ ∈ O', ∃ z, π z = ι ζ ∧ κ z = Ŷ ζ := fun ζ h => (interior_subset : interior S ⊆ S) (w799368 h)
  have huniq : ∀ ζ z z', π z = ι ζ → κ z = Ŷ ζ → π z' = ι ζ → κ z' = Ŷ ζ → z = z' :=
    fun ζ z z' h₁ h₂ h₁' h₂' => hinj (Prod.ext (h₁.trans h₁'.symm) (h₂.trans h₂'.symm))
  classical
  let τ : v506607 n → X' := fun ζ => if h : ∃ z, π z = ι ζ ∧ κ z = Ŷ ζ then h.choose else z₀
  have hτ : ∀ ζ ∈ O', π (τ ζ) = ι ζ ∧ κ (τ ζ) = Ŷ ζ := fun ζ h => by
    simp only [τ]
    split_ifs with hh
    · exact hh.choose_spec
    · exact absurd (hS ζ h) hh
  have w242877 : ContinuousOn τ O' := by
    intro ζ₁ hζ₁
    obtain ⟨r, hr, w831384, hσ⟩ := key ζ₁ hζ₁
    obtain ⟨σ, w617200, hσ'⟩ := hσ ζ₁ (mem_ball_self hr) (τ ζ₁) (hτ ζ₁ hζ₁).1 (hτ ζ₁ hζ₁).2
    have w000881 : σ =ᶠ[𝓝 ζ₁] τ := by
      filter_upwards [ball_mem_nhds ζ₁ hr] with ζ hζ
      exact huniq ζ _ _ (hσ' ζ hζ).1 (hσ' ζ hζ).2 (hτ ζ (w831384 hζ)).1 (hτ ζ (w831384 hζ)).2
    exact ((w617200.continuousAt (ball_mem_nhds ζ₁ hr)).congr w000881).continuousWithinAt
  refine ⟨τ, ⟨w494166, w242877, fun ξ hξ => ?_⟩, ?_, fun ζ hζ₁ hζ₂ => (hτ ζ ⟨hζ₁, hζ₂⟩).1⟩
  · have w788055 := (hτ ξ hξ).1
    refine ⟨?_, ?_⟩
    · show π (τ ξ) ∈ V.Ω
      rw [w788055]
      exact (w291618.2.2 ξ hξ).1
    · show V.p (π (τ ξ)) = ξ
      rw [w788055]
      exact (w291618.2.2 ξ hξ).2
  · exact huniq w183258 _ _ (hτ w183258 h₀').1 (hτ w183258 h₀').2 hz₀ w186038.symm

end w439130.w705092.v746865
