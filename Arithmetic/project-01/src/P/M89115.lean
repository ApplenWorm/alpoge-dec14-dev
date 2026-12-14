import P.M52103
import P.M66676
import P.M01596
import P.M91754
import P.M09799

namespace w595962

open w807688 NumberField CategoryTheory

theorem w805327 : w534156 := by
  intro K _ A w ι _ c π hπ law
  have : Finite (IsLocalRing.ResidueField (w461946 w)) := by
    rw [w461946, ← w.valuationSubringAtPrime_eq_valuationSubring]
    exact .of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdeal w.asIdeal (w.valuationSubringAtPrime K)).toEquiv
  obtain ⟨G, j, h⟩ := w725327 c (w461946 w)
  obtain ⟨d, hd⟩ := h.w736094 law
  obtain ⟨_, k⟩ := h.w938156 hd
  exact ⟨Grp.mk G, h.proper, h.v275329 (h.w054967 hπ law), k⟩

end w595962
