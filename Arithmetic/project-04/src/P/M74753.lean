import P.M67406
import P.M19154
import P.M83412
import P.M86379
import P.M37024

set_option autoImplicit false
noncomputable section
namespace w803620.w602138
open IntermediateField GT w955610 Submodule Set Filter
open w740347.w196953 (w196953 w033648 w727035 w452652 w398963 w878349 w199037)
open w740347.w821864 (w682062 w696482 v035323 w537204 w595857)
open w740347.w821864.w961996 (w485818 w285060)
open w848704 (w687479)

theorem w510753 {K : Type} [Field K] [Algebra w687479 K] (h : v021549 w687479 K) : w682062 w687479 K :=
  { w684624 w687479 K with
    fg := h
    reg := fun a p => mem_bot.2 (minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible p.isIntegral))) }

theorem v099498 {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K}
    (h : w387038 z D) : w196953 z D := ⟨h.dual, h.tb.1, h.fin, h.v709014⟩

theorem w085235 (fix : w803620.w719271) (w676138 : w803620.w846000) : w803620.w397929 := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D w976298 ht hD _ _ W hW m hm N ρ E V K D' h' w249025 lt w537404 ch w884758 ld
  have := w510753 w976298
  have := w510753 h'.fg
  obtain ⟨D₀, h₀⟩ := (w676138 w687479 Ω w976298 τ t ht).1.exists
  have := Module.Finite.iff_fg.2 w249025
  obtain ⟨g, hg⟩ : ∃ g : Fin (Module.finrank Ω V) → R, span Ω (range g) = V := ⟨V.subtype ∘ Module.finBasis Ω V, by
    rw [range_comp, ← Submodule.map_span, Module.Basis.span_eq, Submodule.map_top, Submodule.range_subtype]⟩
  unfold w449706 w820043 at ld
  unfold w366016 w820043 at w884758
  unfold w820043
  filter_upwards [w884758, ld, (w537204 W hW w687479 Ω).1, (w537204 W hW w687479 R).1, w740347.w821864.w314287.w138166, (w595857 W hW Ω R).2 τ t D₀ (v099498 h₀),
    (w595857 W hW R R).2 _ _ D' (v099498 h'), (eventually_gt_atTop (m * (N + ρ) + 1)).filter_mono (inf_le_left : w727035 ≤ atTop),
    (w537204 W hW Ω R).2.2.1 _ (finite_range g)] with p c1 c2 w802905 w538570 pp w456038 w475049 w641148 w504903 _ C j J hC hp w513829
  replace c1 := c1 C j J hC hp w513829
  replace c2 := c2 C j J hC hp w513829
  obtain ⟨⟨_⟩, _, _⟩ := w802905
  obtain ⟨⟨_⟩, -⟩ := w538570
  obtain ⟨E₀, f₀, -⟩ := w456038
  obtain ⟨Δ, f, hΔ⟩ := w475049
  have : IsScalarTower (w452652 (W w687479 p)) (w452652 (W Ω p)) (w452652 (W R p)) := .of_algebraMap_eq fun c => by
    obtain ⟨c, rfl⟩ := w740347.w821864.w314287.w806458 _ c
    rw [← w285060, ← w285060, ← w285060, ← IsScalarTower.algebraMap_apply]
  have w337609 : w398963 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y =
      Sum.elim (algebraMap (w452652 (W Ω p)) (w452652 (W R p)) ∘ w398963 (W Ω p) ∘ t) (w398963 (W R p) ∘ y) := funext fun i => by
    rcases i with i | i
    · exact w285060 _
    · rfl
  rw [w337609] at f hC
  have w951878 : w199037 (W Ω p) (W R p) V = span _ (range (w398963 (W R p) ∘ g)) :=
    (congrArg (w199037 (W Ω p) (W R p)) hg.symm).trans (w504903.1.trans (congrArg (span _) (range_comp _ _).symm))
  have hj : N + ρ < j := Nat.lt_of_mul_lt_mul_left (a := m) (by omega)
  have h1 : j ≤ (m - 1) * j := Nat.le_mul_of_pos_left j (by omega)
  have w841755 : ∀ {U : Submodule Ω R} {a b : R}, a ∈ W R p → b ∈ W R p → a * b ∈ U → w398963 _ a * w398963 _ b ∈ w199037 (W Ω p) (W R p) U :=
    fun p q h => subset_span ⟨_, h, w485818 p q⟩
  refine fix p (w452652 (W w687479 p)) (w452652 (W Ω p)) (w452652 (W R p)) τ κ _ _ E₀ Δ C pp f₀ f hC (w199037 _ _ E) (w199037 _ _ V) (fun i => w199037 _ _ (K i)) ρ J
    ?_ ?_ (by omega) (span_mono (image_mono w537404)) (fun i hi v w573381 η hη => ?_) c1 c2
  · rw [w951878]
    exact fg_span (finite_range _)
  · rw [w951878]
    exact ((finrank_range_le_card (w398963 (W R p) ∘ g)).trans_eq (Fintype.card_fin _)).trans_lt lt
  · obtain ⟨v, v1, v2, rfl⟩ := ((w537204 W hW Ω R).2.1 p _ _).1 w573381
    obtain ⟨η, e1, e2, rfl⟩ := ((w537204 W hW Ω R).2.1 p _ _).1 hη
    obtain ⟨a1, a2⟩ := ch i hi v v1 η e1
    refine ⟨w841755 v2 e2 a1, fun a => ?_⟩
    beta_reduce
    rw [(hΔ _ v v2).2, (hΔ _ η e2).2]
    exact ⟨w841755 (hΔ _ v v2).1 e2 (a2 a).1, w841755 v2 (hΔ _ η e2).1 (a2 a).2⟩

end w803620.w602138
