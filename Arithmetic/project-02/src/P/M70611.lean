import P.M67718

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857.w162871
open w772194 (v506607 w142498)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : w166840 X n}

omit [TopologicalSpace X] in
private theorem w942779 {ι : Type} {τ : ι → X} {F : Set X} (h : BijOn τ univ F) : F.ncard = Nat.card ι := by
  rw [← h.image_eq, h.injOn.ncard_image, ncard_univ]

theorem w759533 (hU : U.w169128) (hc : IsPreconnected {ξ : v506607 n | MvPolynomial.eval ξ U.Δ ≠ 0}) {ξ : v506607 n}
    (hξ : MvPolynomial.eval ξ U.Δ ≠ 0) : (U.v288850 ξ).ncard = U.v957260 := by
  have hcont : ContinuousOn (fun ζ => (U.v288850 ζ).ncard) {ζ : v506607 n | MvPolynomial.eval ζ U.Δ ≠ 0} := by
    intro ζ hζ
    obtain ⟨r, hr, σ, -, -, hσ⟩ := w373724 hU hζ
    refine (continuousAt_const.congr (f := fun _ => Nat.card (U.v288850 ζ)) ?_).continuousWithinAt
    filter_upwards [ball_mem_nhds ζ hr] with η hη using (w942779 (hσ η hη)).symm
  refine le_antisymm (le_ciSup (f := fun ζ => (U.v288850 ζ).ncard) ⟨(U.v288850 ξ).ncard, ?_⟩ ξ) (ciSup_le ?_)
  all_goals
    have key : ∀ ζ, (U.v288850 ζ).ncard ≤ (U.v288850 ξ).ncard := fun ζ => by
      by_cases hζ : MvPolynomial.eval ζ U.Δ = 0
      · have : U.v288850 ζ = ∅ := eq_empty_of_forall_notMem fun x hx => hU.2.1 x hx.1 (by rw [hx.2]; exact hζ)
        simp [this]
      · exact (hc.constant hcont hζ hξ).le
  · rintro _ ⟨ζ, rfl⟩
    exact key ζ
  · exact key

theorem w404801 (hU : U.w169128) {O : Set (v506607 n)} (hO : IsOpen O) (hc : Convex ℝ O)
    (hΔ : ∀ ξ ∈ O, MvPolynomial.eval ξ U.Δ ≠ 0) {x : X} (hx : x ∈ U.Ω) (hp : U.p x ∈ O) :
    ∃ σ, U.w166675 O σ ∧ σ (U.p x) = x ∧ ∀ σ', U.w166675 O σ' → σ' (U.p x) = x → EqOn σ' σ O := by
  classical
  have := hc.contractibleSpace ⟨_, hp⟩
  have := hO.locallyPathConnectedSpace
  obtain ⟨F, ⟨hF0, hF⟩, hu⟩ := hU.2.2.1.existsUnique_continuousMap_lifts (A := O)
    ⟨Subtype.val, continuous_subtype_val⟩ (a₀ := ⟨_, hp⟩) (e₀ := ⟨x, hx⟩) rfl fun a => hΔ a a.2
  refine ⟨fun ξ => if h : ξ ∈ O then F ⟨ξ, h⟩ else x, ⟨hO, ?_, fun ξ hξ => ?_⟩, ?_, fun σ' h' e ξ hξ => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp F.continuous).congr fun a => ?_
    simp only [Function.comp_apply, domRestrict_apply, a.2, dite_true]
  · simp only [hξ, dite_true]
    exact ⟨(F _).2, congrFun hF ⟨ξ, hξ⟩⟩
  · simp only [hp, dite_true, hF0]
  · have := hu ⟨fun a => ⟨σ' a, (h'.2.2 a a.2).1⟩, (continuousOn_iff_continuous_domRestrict.1 h'.2.1).subtype_mk _⟩
      ⟨Subtype.ext e, funext fun a => (h'.2.2 a a.2).2⟩
    simp only [hξ, dite_true, ← this]
    rfl

theorem w064015 (hU : U.w169128)
    (hd : ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → (U.v288850 ξ).ncard = U.v957260) {O : Set (v506607 n)} (hO : IsOpen O)
    (hc : Convex ℝ O) (hΔ : ∀ ξ ∈ O, MvPolynomial.eval ξ U.Δ ≠ 0) : ∃ σ : Fin U.v957260 → v506607 n → X,
      (∀ i, U.w166675 O (σ i)) ∧ ∀ ξ ∈ O, BijOn (fun i => σ i ξ) univ (U.v288850 ξ) := by
  obtain ⟨w545084, w315680, h₀⟩ : ∃ w545084, MvPolynomial.eval w545084 U.Δ ≠ 0 ∧ (O.Nonempty → w545084 ∈ O) := by
    rcases O.eq_empty_or_nonempty with rfl | ⟨ξ, hξ⟩
    · obtain ⟨ξ, hξ⟩ := w060488 hU.1
      exact ⟨ξ, hξ, fun h => absurd h not_nonempty_empty⟩
    · exact ⟨ξ, hΔ ξ hξ, fun _ => hξ⟩
  have := (hU.2.2.2 w545084).to_subtype
  let e : Fin U.v957260 ≃ U.v288850 w545084 := (Finite.equivFinOfCardEq (hd w545084 w315680)).symm
  rcases O.eq_empty_or_nonempty with rfl | w713276
  · exact ⟨fun i _ => e i, fun i => ⟨hO, continuousOn_empty _, fun _ h => h.elim⟩, fun _ h => h.elim⟩
  have hp : ∀ i, U.p (e i) = w545084 := fun i => (e i).2.2
  choose σ hσ w732630 w831213 using fun i => w404801 hU hO hc hΔ (e i).2.1 (by rw [hp]; exact h₀ w713276)
  simp only [hp] at w732630 w831213
  refine ⟨σ, hσ, fun ξ hξ => ⟨fun i _ => (hσ i).2.2 ξ hξ, fun i _ j _ hij => ?_, fun x hx => ?_⟩⟩
  · obtain ⟨hx, hq⟩ := (hσ i).2.2 ξ hξ
    obtain ⟨τ, -, -, hτ⟩ := w404801 hU hO hc hΔ hx (hq.symm ▸ hξ)
    rw [hq] at hτ
    have h1 := (hτ _ (hσ i) rfl (h₀ w713276)).trans (hτ _ (hσ j) hij.symm (h₀ w713276)).symm
    rw [w732630, w732630] at h1
    exact e.injective (Subtype.ext h1)
  · have hq : U.p x = ξ := hx.2
    obtain ⟨τ, hτ, w040810, -⟩ := w404801 hU hO hc hΔ hx.1 (hq.symm ▸ hξ)
    obtain ⟨i, hi⟩ := e.surjective ⟨τ w545084, hτ.2.2 w545084 (h₀ w713276)⟩
    refine ⟨i, mem_univ _, ?_⟩
    rw [hq] at w040810
    exact (w831213 i τ hτ (by rw [hi]) hξ).symm.trans w040810

end w439130.w705092.v776857.w162871
