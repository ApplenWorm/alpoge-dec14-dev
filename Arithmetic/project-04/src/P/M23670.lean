import P.M61470
import P.M37258
import P.M19842
set_option autoImplicit false

noncomputable section
namespace w258468.w610848.C
open w803620 MvPowerSeries

theorem w730013 (w676138 : w803620.w846000) (w786356 : w803620.w785269) (w684590 : w803620.w872537) : w258468.C.w554657 := by
  intro k K _ _ _ _ hg n t D τ U T fg b cp E q hq i p
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k E
  obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.1 (hs.cardinalMk_eq_trdeg.trans hq)
  have hz := hs.comp_equiv e.symm
  have w864189 := w796661 (K := K) T.fg hz
  obtain ⟨D', f, -⟩ := (w676138 k E w864189 (Fin q) _ hz).1
  obtain ⟨τ', T'⟩ := (w786356.1 k E w864189 (Fin q) _ D' f).1
  refine w361913 τ' T'.const (fg.pow i) (fun m u c => (w786356.2 k E K T.fg hg q _ D' τ' U T' fg m u c).1) ?_
  rintro _ ⟨m, u, c, hu, rfl⟩ s0
  have w430807 : (v762676 τ' u c).order = (v762676 τ u fun i => algebraMap E K (c i)).order := ENat.eq_of_forall_natCast_le_iff fun N => (w326230.w272586 w684590 T T' u c).trans (w326230.w272586 w684590 T T u _).symm
  exact w430807 ▸ cp i p _ ⟨m, u, _, hu, rfl⟩ fun h => s0 (order_eq_top_iff.1 (w430807.trans (order_eq_top_iff.2 h)))
end w258468.w610848.C
