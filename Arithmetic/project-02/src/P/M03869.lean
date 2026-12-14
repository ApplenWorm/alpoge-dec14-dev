import P.M73250
import P.M49711
import P.M44677
import P.M32220
import P.M82316

noncomputable section

namespace w439130.w893729

open Module w902588 IntermediateField
open scoped NNReal Classical

set_option linter.unusedSectionVars false

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}

theorem w032377.w453110 (k : w032377) (h : v696127 L t) : w476863 L t := k.w246212.mean L Ω t h

theorem w032377.v830802 (k : w032377) (h : v696127 L t) (b : w267866 L t) : w338792 L b.1 := k.w974236 L Ω t h b

theorem w032377.v185148 (k : w032377) (h : v696127 L t) (b : w267866 L t) : w184750 L b.1 := k.w426119 L Ω b.1 (k.v830802 h b)

theorem w032377.w551985 (k : w032377) (h : v696127 L t) : Nonempty (w267866 L t) := by
  obtain ⟨hc, π, hπ, -⟩ := (k.w453110 h).w683356 ⟨⊥, inferInstance⟩
  obtain ⟨P⟩ := (@k.w482450.w807625 L _ _ _ _ hc).nonempty
  exact ⟨(hπ P).choose⟩

theorem w032377.w911203 (k : w032377) [h : w030724 Ω F] : Nonempty (Frame Ω F) := by
  obtain ⟨x, hx, -⟩ := h.w059386
  obtain ⟨D, hD⟩ := k.w482450.w348956 Ω F x fun c hc => hx (hc ▸ isAlgebraic_algebraMap c)
  exact ⟨⟨x, D, hD⟩⟩

theorem w032377.v508934 (k : w032377) [w030724 Ω F] (h : v696127 L t) {b : w267866 L t} {S : w753444 L} {M : w289150 Ω F S}
    (hM : w690427 b.1 M) : M.tow815563.w032377 b.1 :=
  k.w899458 L Ω F b.1 S M.tow815563 (k.v830802 h b) hM.tow398337

theorem w032377.v034729 (k : w032377) [w030724 Ω F] (h : v696127 L t) (X : Frame Ω F) {b : w267866 L t} {S : w753444 L}
    {M : w289150 Ω F S} (hM : w690427 b.1 M) : w887255 X b.1 M :=
  k.loc.fill L Ω F t h X b S M hM

theorem w032377.v739766 (k : w032377) [w030724 Ω F] (h : v696127 L t) {b : w267866 L t} {S : w753444 L} {M : w289150 Ω F S}
    (hM : w690427 b.1 M) (β : S.w931005) {a : F} (ha : a ≠ 0) : ∑ᶠ (x) (_ : M.Over x β), x.v121985 a =
      M.v276258 Ω β a + if β ∈ S.v259673 then M.v276258 Ω (S.w224517 β) a else 0 := by
  obtain ⟨c, hc⟩ := (k.v508934 h hM).scale β.1 a ha
  obtain ⟨c', hc'⟩ := (k.v508934 h hM).scale (S.w224517 β).1 a ha
  rw [hM.slope β a c c' hc hc', (k.v508934 h hM).w697669 β a c hc, (k.v508934 h hM).w697669 _ a c' hc']

theorem w439677 (b : Valuation Ω ℝ≥0) : w165908 b (⊤ : ValuationSubring F) := fun _ _ => trivial

theorem w077896.mono {S : w753444 L} {M : w289150 Ω F S} {Φ Φ' : Finset F} (h : w077896 M Φ') (hΦ : Φ ⊆ Φ') : w077896 M Φ :=
  fun u hu => h u (hΦ hu)

theorem w851101 (k : w032377) [w030724 Ω F] {S : w753444 L} (M : w289150 Ω F S) : w076709 M fun _ => 1 := by
  have h : ∀ x : w877358 Ω F, x.v121985 (1 : F) = 0 := fun x => by simpa using k.w482450.w041664 Ω F x 1 one_ne_zero
  refine ⟨fun _ => one_ne_zero, fun β => ⟨fun x _ => Or.inr ?_, ?_, ?_⟩, fun _ _ _ => rfl, ?_⟩ <;> simp [h]

end w439130.w893729
