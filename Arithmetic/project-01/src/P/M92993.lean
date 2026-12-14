import P.M86899
import P.M22110
import P.M59274
import P.M24432
import P.M70575

set_option autoImplicit false
noncomputable section
namespace w258468.w743976
open MvPolynomial IntermediateField Set
open w341306.w618655 (w787591 w851393)
open w955610 (w001567)

theorem w978354 {K L : Type} [Field K] [Field L] (φ : K →+* L) {m C N s r : ℕ} {κ : Fin C → K} {ξ : Fin N → K} {η : Fin s ⊕ Fin r → K} {f : Option (Fin r) → K}
    (h : w947202 m (φ ∘ κ) (φ ∘ ξ) (φ ∘ η) (φ ∘ f)) : w947202 m κ ξ η f := by
  obtain ⟨a, b, c, d, e⟩ := h
  refine ⟨a, b, (map_ne_zero φ).1 c, fun o => ⟨(w341306.w618655.w534748.v784864 φ _).1 ?_, (w341306.w618655.w534748.w972899 φ).1 ?_⟩, fun o => (w341306.w618655.w534748.w972899 φ).1 ?_⟩
  · rw [Sum.comp_elim]
    exact (d o).1
  · rw [Sum.comp_elim]
    exact (d o).2
  · rw [Sum.comp_elim]
    exact e o
theorem w347319 {K L : Type} [Field K] [Field L] (φ : K →+* L) {C : ℕ} (N : ℕ) (κ : Fin C → K) (e : ℕ → K) (i : ℕ) : v749107 N (φ ∘ κ) (φ ∘ e) i = φ ∘ v749107 N κ e i :=
  funext fun j => by simp [v749107]

theorem w518208 (up : w258468.w335341) : w258468.w554785 := by
  rintro ⟨c, hc, H⟩
  refine ⟨c, hc, fun σ k _ _ _ K L _ _ _ _ j m C N s r κ ξ η f _ l w015032 Ω _ _ ρ e w715738 id => ?_⟩
  obtain ⟨top, tb, ind, hy, w951349⟩ := w015032
  obtain ⟨F, _, _, cl, w684624, w130284, hS⟩ := small ((countable_range κ).union (countable_range (ρ ∘ e)))
  obtain ⟨_, _⟩ := tow F k K
  obtain ⟨_, _⟩ := tow F k L
  choose w568087 w977435 using fun i => hS (Or.inl (mem_range_self i))
  obtain ⟨Ω₀, _, w616722, ρ₀, e₀, w221971⟩ := v036057 ρ (algebraMap F k) e fun n => hS (Or.inr (mem_range_self n))
  clear hS
  obtain rfl : κ = algebraMap F k ∘ w568087 := funext fun i => (w977435 i).symm
  obtain ⟨K₀, _, _, iK, w009972, rfl, w887737, -⟩ := gen F η
  obtain ⟨L₀, _, _, iL, w545084, rfl, -, w708972⟩ := gen F ξ
  have e1 : ∀ (W : IntermediateField F L) i, (algebraMap k L ∘ algebraMap F k ∘ w568087) i ∈ W := fun W i => by
    have := W.algebraMap_mem (w568087 i)
    rwa [IsScalarTower.algebraMap_apply F k L] at this
  obtain ⟨j₀, hj⟩ := v236714 ((j.restrictScalars F).comp iK) iL w887737 fun o => w400501 (hy.2.2.2.1 o).2 _ (Sum.rec (e1 _) fun i => ⟨w545084 i, rfl⟩)
  choose f₀ w160708 using fun o => w400501 (hy.2.2.2.2 o) ((j.restrictScalars F).comp iK).fieldRange (Sum.rec (e1 _) fun i => ⟨w009972 i, rfl⟩)
  obtain rfl : f = iK ∘ f₀ := funext fun o => (j.injective (w160708 o)).symm
  have hy₀ : w947202 m (algebraMap F L₀ ∘ w568087) w545084 (j₀ ∘ w009972) (j₀ ∘ f₀) := w978354 (iL : L₀ →+* L) (by
    rw [show (iL : L₀ →+* L) ∘ algebraMap F L₀ ∘ w568087 = algebraMap k L ∘ algebraMap F k ∘ w568087 from funext fun i => (iL.commutes _).trans (IsScalarTower.algebraMap_apply F k L _),
      show (iL : L₀ →+* L) ∘ j₀ ∘ w009972 = j ∘ iK ∘ w009972 from funext fun i => hj _, show (iL : L₀ →+* L) ∘ j₀ ∘ f₀ = j ∘ iK ∘ f₀ from funext fun i => hj _]
    exact hy)
  have w269002 : IsTranscendenceBasis F (w009972 ∘ .inr) := w350271 (w862597 (K := k) iK tb.1) w887737 fun o =>
    w492447 (y := Sum.elim (algebraMap F K₀ ∘ w568087) (w009972 ∘ .inr)) ((w341306.w618655.w534748.v784864 (j₀ : K₀ →+* L₀) _).1 (by
      rw [Sum.comp_elim, show (j₀ : K₀ →+* L₀) ∘ algebraMap F K₀ ∘ w568087 = algebraMap F L₀ ∘ w568087 from funext fun i => j₀.commutes _]
      exact (hy₀.2.2.2.1 o).1)) _ (Sum.rec (fun i => IntermediateField.algebraMap_mem _ (w568087 i)) fun i => subset_adjoin F _ (mem_range_self i))
  have fr : w803620.v810589 k iK := ⟨top_le_iff.1 (top ▸ adjoin.mono _ _ _ (range_comp_subset_range _ _)), tb.cardinalMk_eq_trdeg.symm.trans w269002.cardinalMk_eq_trdeg⟩
  have w351816 : AlgebraicIndependent F fun i => f₀ (some i) / f₀ none := w862597 (K := k) iK (by
    rw [show (iK ∘ fun i => f₀ (some i) / f₀ none) = fun i => (iK ∘ f₀) (some i) / (iK ∘ f₀) none from funext fun i => map_div₀ iK _ _]
    exact ind)
  have : CharZero L₀ := charZero_of_injective_algebraMap (algebraMap F L₀).injective
  have : CharZero Ω₀ := w616722.charZero
  have e2 : ∀ i P, aeval (v749107 N (algebraMap F k ∘ w568087) (ρ ∘ e) i) (map (algebraMap F k) P) = algebraMap F k (aeval (v749107 N w568087 (ρ₀ ∘ e₀) i) P) := fun i P => by
    rw [w221971, w347319]
    exact w470437 k (Algebra.ofId F k) _ P
  obtain ⟨n, hn, P, w716020, w237790, hP⟩ := H σ F K₀ L₀ j₀ m C N s r w568087 w545084 w009972 f₀ (v602423 L₀) l ⟨w887737, w269002, w351816, hy₀, fun o p => w951349 o (up F k K K₀ iK cl fr _ _ m _ p)⟩ Ω₀ ρ₀ e₀
    (w803620.w232366.w580838 w616722.toRatAlgHom w715738) fun i P p => (map_eq_zero (algebraMap F k)).1 ((e2 i P).symm.trans (id i (show aeval (iL ∘ w545084) (map (algebraMap F k) P) = 0 by
      rw [w470437, show aeval w545084 P = 0 from p, map_zero])))
  refine ⟨n, hn, map (algebraMap F k) P, fun p => w716020 ((map_eq_zero iL).1 ((w470437 k iL w545084 P).symm.trans p)), ?_, fun i p => (e2 i P).trans ?_⟩
  · exact (Finset.sup_mono (support_map_subset _ P)).trans w237790
  · exact (map_eq_zero _).2 (hP i p)
end w258468.w743976
