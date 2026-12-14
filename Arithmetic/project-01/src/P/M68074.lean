module
public import P.M40813
public import P.M97784
public import P.M84746
public import P.M06009
public import P.M25356

@[expose] public section

noncomputable section
namespace w439130.w611278.w681870.w247410
open NumberField IsDedekindDomain Module
open scoped Nat

theorem w708520 (h1 : w133438) (h2 : w535643) (h3 : w827135)
    (h4 : w120827) : w247410 := by
  intro hG hC
  unfold w871206 v930162
  intro L K _ _ _ _ g δ l w u hl w815067 w982584 halg hind hfin w795580 w590955
  obtain ⟨L', K', _, _, _, _, _, _, w', π, t, hcomp, w448920, w452736, w237831, w397038, ht, hgen⟩ :=
    h1 L K w δ ! (Nat.factorial_pos δ) halg
  obtain ⟨w105903, w539228, w237745⟩ := h4 L K L' K' g δ u hcomp hind hfin w795580
  haveI := w539228
  obtain ⟨O, w214339, hres, hrank⟩ :=
    hG L' K' g (algebraMap K K' ∘ u) w' w105903 (Algebra.IsAlgebraic.of_finite _ _)
  have w107972 := h2 L K L' K' g δ l w w' u π t O hl w815067 w982584 hfin w795580 hcomp w448920 w452736 w237831 w397038 ht hgen
    w214339 hres hrank
  have w924802 : O.valuation (l : K') < 1 := by
    have hw : w.valuation L (l : L) < 1 := by
      simpa using (w.valuation_lt_one_iff_mem (K := L) (l : 𝓞 L)).2 w815067
    have hw' : w'.valuation L' (l : L') < 1 := by
      simpa using (w448920 (l : L)).2 hw
    have hmem : (l : K') ∈ O := by
      simpa using (hres (l : L')).2 hw'.le
    refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hmem) fun h1 => ?_
    have w308160 : (l : L') ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
    have hinv : algebraMap L' K' (l : L')⁻¹ ∈ O := by
      rw [map_inv₀, ← O.valuation_le_one_iff, map_inv₀, map_natCast, h1, inv_one]
    have h2 := (hres _).1 hinv
    rw [map_inv₀] at h2
    have h3 :=
      one_lt_inv_iff₀.2 ⟨(Valuation.pos_iff _).2 w308160, hw'⟩
    exact absurd h2 (not_le.2 h3)
  have hsep := h3 L' K' (IntermediateField.adjoin L' (Set.range (algebraMap K K' ∘ u))) O δ l hl w982584 w924802 w539228
    w237745
  obtain ⟨O', w494166, w003287⟩ := hC L' K' g w' O (algebraMap K K' ∘ u) w105903 w539228 w214339 w107972 hsep
  refine w590955 L' K' w' hcomp w448920 ⟨0, O', fun _ => by simp, ?_⟩
  simp only [Pi.zero_apply, map_zero, sub_zero, Nat.cast_one, div_one]
  exact w003287

end w439130.w611278.w681870.w247410

namespace w439130.w611278.w681870

public theorem w229457 : w247410 :=
  w247410.w708520 w247410.w359863 w247410.w856516 w247410.w194479
    w247410.w374868

end w439130.w611278.w681870
