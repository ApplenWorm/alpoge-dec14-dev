import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.CauchyBound

namespace w439130.w772194.w821935

open Polynomial

theorem w623733 {P : ℂ[X]} (hP : P.Monic) {r : ℂ} (hr : P.IsRoot r) :
    ‖r‖ ≤ 1 + ∑ i ∈ Finset.range P.natDegree, ‖P.coeff i‖ := by
  have hP0 : P ≠ 0 := hP.ne_zero
  have h1 := Polynomial.IsRoot.norm_lt_cauchyBound hP0 hr
  have hsup : (Finset.range P.natDegree).sup (fun i => ‖P.coeff i‖₊) ≤
      ∑ i ∈ Finset.range P.natDegree, ‖P.coeff i‖₊ :=
    Finset.sup_le fun i hi => Finset.single_le_sum (f := fun i => ‖P.coeff i‖₊)
      (fun _ _ => zero_le) hi
  have h2 : ‖r‖₊ ≤ 1 + ∑ i ∈ Finset.range P.natDegree, ‖P.coeff i‖₊ := by
    refine h1.le.trans ?_
    rw [cauchyBound, hP.leadingCoeff, nnnorm_one, div_one, add_comm]
    gcongr
  have h3 := (NNReal.coe_le_coe.mpr h2)
  simpa [NNReal.coe_sum] using h3

theorem w697409 {P : ℂ[X]} (hP : P.Monic) (w : ℂ) {δ : ℝ} (hδ : 0 < δ)
    (h : ‖P.eval w‖ < δ ^ P.natDegree) : ∃ r, P.IsRoot r ∧ ‖r - w‖ < δ := by
  by_contra hcon
  simp only [not_exists, not_and, not_lt] at hcon
  have hcard : Multiset.card P.roots = P.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have w728137 := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP hcard
  have heval : P.eval w = (P.roots.map fun a => w - a).prod := by
    conv_lhs => rw [← w728137]
    rw [eval_multiset_prod, Multiset.map_map]
    simp
  have hnorm : ‖P.eval w‖ = (P.roots.map fun a => ‖w - a‖).prod := by
    have hm := map_multiset_prod (normHom : ℂ →*₀ ℝ) (P.roots.map fun a => w - a)
    rw [heval]
    simpa [Multiset.map_map, Function.comp_def] using hm
  have w112245 : (P.roots.map fun _ => δ).prod ≤ (P.roots.map fun a => ‖w - a‖).prod :=
    Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => hδ.le) fun a ha => by
      rw [norm_sub_rev]
      exact hcon a ((mem_roots hP.ne_zero).mp ha)
  rw [Multiset.map_const', Multiset.prod_replicate, hcard, ← hnorm] at w112245
  exact absurd h (not_lt.mpr w112245)

end w439130.w772194.w821935
