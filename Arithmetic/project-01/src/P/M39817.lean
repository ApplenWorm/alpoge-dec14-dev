import P.M24009
import P.M92993

set_option autoImplicit false
noncomputable section
namespace w258468.w547503
open MvPolynomial IntermediateField Set w258468.w743976
open w341306.w618655 (w787591 w851393)
open w955610 (w001567)
variable {F k K L L₀ : Type} [Field F] [Field k] [Field K] [Field L] [Field L₀] [CharZero F] [IsAlgClosed F] [Algebra F k] [Algebra k K] [Algebra k L] [Algebra F L] [IsScalarTower F k L]
  [Algebra F L₀] (iL : L₀ →ₐ[F] L) {j : K →ₐ[k] L} {m C N s r : ℕ} {w568087 : Fin C → F} {w545084 : Fin N → L₀} {f : Option (Fin r) → K}
omit [CharZero F] [IsAlgClosed F] in
theorem v888293 (W : IntermediateField F L) (i : Fin C) : (algebraMap k L ∘ algebraMap F k ∘ w568087) i ∈ W := by
  have := W.algebraMap_mem (w568087 i)
  rwa [IsScalarTower.algebraMap_apply F k L] at this
theorem v537254 (up : w258468.w335341) [Algebra F K] [IsScalarTower F k K] {K₀ : Type} [Field K₀] [Algebra F K₀] (iK : K₀ →ₐ[F] K) (j₀ : K₀ →ₐ[F] L₀) (hj : ∀ a, iL (j₀ a) = j (iK a))
    {w009972 : Fin s ⊕ Fin r → K₀} (w887737 : adjoin F (range w009972) = ⊤) (w015032 : w811387 m (algebraMap F k ∘ w568087) (iL ∘ w545084) j (iK ∘ w009972) f) : ∃ f₀, w811387 m w568087 w545084 j₀ w009972 f₀ := by
  obtain ⟨top, tb, ind, hy, w951349⟩ := w015032
  choose f₀ w160708 using fun o => w400501 (hy.2.2.2.2 o) ((j.restrictScalars F).comp iK).fieldRange (Sum.rec (v888293 _) fun i => ⟨w009972 i, rfl⟩)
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
  exact ⟨f₀, w887737, w269002, w351816, hy₀, fun o p => w951349 o (up F k K K₀ iK inferInstance fr _ _ m _ p)⟩
theorem w807418 (up : w258468.w335341) {η : Fin s ⊕ Fin r → K} (w015032 : w811387 m (algebraMap F k ∘ w568087) (iL ∘ w545084) j η f) : ∃ (W : IntermediateField F L₀) (w009972 : Fin s ⊕ Fin r → W) (f₀ : Option (Fin r) → W),
    w811387 m w568087 w545084 W.val w009972 f₀ ∧ (∀ o, iL (w009972 o) = j (η o)) ∧ (∀ a ∈ W, ∃ b, j b = iL a) ∧ ∀ P, P ∈ w001567 F w009972 ↔ map (algebraMap F k) P ∈ w001567 k η := by
  obtain ⟨_, _⟩ := tow F k K
  choose η₁ e using fun o => w400501 (w015032.2.2.2.1.2.2.2.1 o).2 iL.fieldRange (Sum.rec (v888293 _) fun i => ⟨w545084 i, rfl⟩)
  obtain ⟨W, w009972, rfl, w887737⟩ : ∃ (W : IntermediateField F L₀) (w009972 : Fin s ⊕ Fin r → W), η₁ = W.val ∘ w009972 ∧ adjoin F (range w009972) = ⊤ := by
    refine ⟨adjoin F (range η₁), fun t => ⟨η₁ t, subset_adjoin F _ (mem_range_self t)⟩, rfl, ?_⟩
    apply IntermediateField.map_injective (adjoin F (range η₁)).val
    rw [adjoin_map, ← range_comp, ← AlgHom.fieldRange_eq_map, fieldRange_val]
    rfl
  obtain ⟨iK, hj⟩ := v236714 (iL.comp W.val) (j.restrictScalars F) w887737 fun o => ⟨η o, (e o).symm⟩
  obtain rfl : η = iK ∘ w009972 := funext fun o => j.injective ((e o).symm.trans (hj (w009972 o)).symm)
  obtain ⟨f₀, d⟩ := v537254 (j := j) iL up iK W.val (fun a => (hj a).symm) w887737 w015032
  refine ⟨W, w009972, f₀, d, e, fun a l => ⟨iK ⟨a, l⟩, hj ⟨a, l⟩⟩, fun P => ?_⟩
  change aeval w009972 P = 0 ↔ aeval (iK ∘ w009972) (map (algebraMap F k) P) = 0
  rw [w470437, _root_.map_eq_zero iK]

theorem w238595 (up : w258468.w335341) : w258468.w784706 := by
  rintro ⟨c, hc, H⟩
  refine ⟨c, hc, fun σ k _ _ _ L _ _ m C N s r ξ W κ η f _ l w015032 => ?_⟩
  obtain ⟨F, _, _, cl, w684624, w130284, hS⟩ := small (countable_range fun p : Fin (c σ + 1) × Fin C => κ p.1 p.2)
  obtain ⟨_, _⟩ := tow F k L
  choose w568087 w977435 using fun i t => hS (mem_range_self (i, t))
  clear hS
  obtain rfl : κ = fun i => algebraMap F k ∘ w568087 i := funext fun i => funext fun t => (w977435 i t).symm
  obtain ⟨L₀, _, _, iL, w545084, rfl, -, w708972⟩ := gen F ξ
  choose W₀ w009972 f₀ d₀ e₁ e₂ e₃ using fun i => w807418 iL up (w015032 i)
  have : CharZero L₀ := charZero_of_injective_algebraMap (algebraMap F L₀).injective
  obtain ⟨i, j, n, e, q⟩ := H σ F L₀ m C N s r w545084 W₀ w568087 w009972 f₀ (v602423 L₀) l d₀
  have le : ∀ {i j}, W₀ i = W₀ j → W i ≤ W j := fun {i j} e x h => by
    have u : adjoin k (range (η i)) ≤ (W j).comap (W i).val := adjoin_le_iff.2 (range_subset_iff.2 fun o => by
      obtain ⟨b, p⟩ := e₂ j _ (e.le (w009972 i o).2)
      exact (show (W i).val (η i o) ∈ W j from p.trans (e₁ i o) ▸ b.2))
    exact u (x := ⟨x, h⟩) ((w015032 i).1.ge mem_top)
  refine ⟨i, j, n, le_antisymm (le e) (le e.symm), q.imp (fun h o => (e₁ i o).symm.trans ((congrArg iL (h o)).trans (e₁ j o))) fun h p => h (Ideal.ext fun P => ?_)⟩
  rw [e₃, e₃, p]
end w258468.w547503
