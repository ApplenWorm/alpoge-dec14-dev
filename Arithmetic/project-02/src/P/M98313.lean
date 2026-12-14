import P.M50454

noncomputable section

namespace w439130.w705092.v028199

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open w772194 (v506607 w142498)

namespace w863559

theorem w104286 {X : Type} {n : ℕ} (U : w166840 X (n + 1)) (a : v506607 (n + 1))
    (z : v506607 n) :
    (U.slice a).v288850 z = U.v288850 (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * z i) z) := by
  ext x
  simp only [w166840.v288850, w166840.slice, mem_inter_iff, mem_ofPred_eq, mem_preimage,
    mem_singleton_iff]
  constructor
  · rintro ⟨⟨hx, h0⟩, rfl⟩
    refine ⟨hx, ?_⟩
    simp only [Fin.tail]
    rw [← h0]
    exact (Fin.cons_self_tail (U.p x)).symm
  · rintro ⟨hx, hp⟩
    refine ⟨⟨hx, ?_⟩, ?_⟩
    · rw [hp]; simp
    · rw [hp]; exact Fin.tail_cons _ _

theorem w647872 {X : Type} {n : ℕ} (U : w166840 X (n + 1)) (a : v506607 (n + 1))
    (g : X → ℝ≥0∞) (z : v506607 n) :
    ∑' x : (U.slice a).v288850 z, g x * ENNReal.ofReal (1 + w142498 ((U.slice a).p x)) =
      (∑' x : U.v288850 (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * z i) z), g x) *
        ENNReal.ofReal (1 + w142498 z) := by
  have h1 : ∑' x : (U.slice a).v288850 z, g x * ENNReal.ofReal (1 + w142498 ((U.slice a).p x)) =
      ∑' x : (U.slice a).v288850 z, g x * ENNReal.ofReal (1 + w142498 z) := by
    refine tsum_congr fun x => ?_
    have hx : (U.slice a).p x = z := x.2.2
    rw [hx]
  rw [h1, w104286, ENNReal.tsum_mul_right]

end w863559

theorem w863559 : w507689 := by
  intro hL hC n X _ U g hU hg hm
  let _ : MeasurableSpace U.Ω := borel U.Ω
  have _ : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨μ, -, -, hmeas⟩ := (hL.mass (n + 1) X U hU).1.2.2.2
  have hgm : Measurable (U.Ω.domRestrict g) :=
    (continuousOn_iff_continuous_domRestrict.1 hg).measurable
  have hG : Measurable fun ξ => ∑' x : U.v288850 ξ, g x := (hmeas g hgm).1
  filter_upwards [hC n (fun ξ => ∑' x : U.v288850 ξ, g x) hG hm] with a ha
  show ∫⁻ z, ∑' x : (U.slice a).v288850 z,
    g x * ENNReal.ofReal (1 + w142498 ((U.slice a).p x)) < ⊤
  exact lt_of_eq_of_lt (lintegral_congr fun z => w863559.w647872 U a g z) ha

end w439130.w705092.v028199
