import P.M86133
import P.M32220

namespace w439130.w893729.v234420.w959619

open w902588 Filter

section Limit

variable {I : Type} (U : Ultrafilter I) {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀]
  [Algebra k₀ F₀] [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] {φ : I → k₀ → k}
  {Φ : ∀ i, F₀ → F i}

def w994664 (hΦ : w722995 (U : Filter I) Φ) (Q : ∀ i, w877358 k (F i)) : ValuationSubring F₀ where
  carrier := {f | ∀ᶠ i in U, Φ i f ∈ (Q i).R}
  mul_mem' {a b} ha hb := by
    filter_upwards [ha, hb, hΦ.mul a b] with i h1 h2 h3
    rw [h3]
    exact mul_mem h1 h2
  one_mem' := by
    filter_upwards [hΦ.one] with i h1
    rw [h1]
    exact one_mem _
  add_mem' {a b} ha hb := by
    filter_upwards [ha, hb, hΦ.add a b] with i h1 h2 h3
    rw [h3]
    exact add_mem h1 h2
  zero_mem' := by
    filter_upwards [hΦ.v665726] with i h1
    rw [h1]
    exact zero_mem _
  neg_mem' {a} ha := by
    filter_upwards [ha, hΦ.v480196 a] with i h1 h2
    rw [h2]
    exact neg_mem h1
  mem_or_inv_mem' a := by
    by_contra h
    rw [not_or] at h
    have h1 : ∀ᶠ i in U, Φ i a ∉ (Q i).R := Ultrafilter.eventually_not.mpr h.1
    have h2 : ∀ᶠ i in U, Φ i a⁻¹ ∉ (Q i).R := Ultrafilter.eventually_not.mpr h.2
    have h3 : ∀ᶠ i in (U : Filter I), False := by
      filter_upwards [h1, h2, hΦ.v308409 a] with i g1 g2 w731638
      rw [w731638] at g2
      exact ((Q i).R.mem_or_inv_mem (Φ i a)).elim g1 g2
    exact h3.exists.elim fun _ h => h

theorem w743871 (hL : w977758 U φ Φ) (Q : ∀ i, w877358 k (F i)) :
    v810589 U Φ Q ∨ ∃ P : w877358 k₀ F₀, w714145 U Φ Q P := by
  by_cases h : w994664 U hL.hom Q = ⊤
  · left
    intro f
    have hf : f ∈ w994664 U hL.hom Q := h ▸ ValuationSubring.mem_top f
    exact hf
  · right
    refine ⟨⟨w994664 U hL.hom Q, fun c => ?_, h⟩, fun f => Iff.rfl⟩
    show ∀ᶠ i in (U : Filter I), _
    filter_upwards [hL.comm c] with i hi
    rw [hi]
    exact (Q i).w329091 _

end Limit

theorem w607158 (L : w325526) {k K : Type} [Field k] [Field K] [Algebra k K] [w030724 k K]
    (P : w877358 k K) {a : K} (ha : ¬P.v494659 0 a) : P.val a = 0 := by
  unfold w877358.val
  split_ifs with hc0
  · obtain ⟨c, hc⟩ := hc0
    exfalso
    apply ha
    have h : a = (a - algebraMap k K c) + algebraMap k K c := by ring
    rw [h]
    exact L.w252861 k K P 0 _ _ (P.w826404 (by norm_num) hc) (P.w133803 L.w041664 c)
  · rfl

section w714145

variable {I : Type} (U : Ultrafilter I) {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀]
  [Algebra k₀ F₀] [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] [w030724 k₀ F₀]
  [∀ i, w030724 k (F i)] {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i} (L : w325526) (hL : w977758 U φ Φ)
  {Q : ∀ i, w877358 k (F i)} {P : w877358 k₀ F₀} (hT : w714145 U Φ Q P)
include L hL hT

theorem w644288 {u : F₀} (hu : P.v121985 u = 0) (hu0 : u ≠ 0) : ∀ᶠ i in U, (Q i).v121985 (Φ i u) = 0 := by
  have h1 : u ∈ P.R := (L.w130204 k₀ F₀ P u).mpr (Or.inr hu.ge)
  have h2 : u⁻¹ ∈ P.R := (L.w130204 k₀ F₀ P u⁻¹).mpr (Or.inr (by rw [P.w926864 L.w633397 hu0, hu]; rfl))
  filter_upwards [(hT u).mp h1, (hT u⁻¹).mp h2, hL.hom.v308409 u, hL.hom.v915263 hu0] with i g1 g2 w731638 w969539
  rw [w731638] at g2
  have e1 := ((Q i).w428718 w969539).mp ((L.w130204 k (F i) (Q i) _).mp g1)
  have e2 := ((Q i).w428718 (inv_ne_zero w969539)).mp ((L.w130204 k (F i) (Q i) _).mp g2)
  rw [(Q i).w926864 L.w633397 w969539] at e2
  omega

theorem w576717 : ∀ᶠ i in U, 0 < (Q i).v121985 (Φ i P.v901826) := by
  have hz := P.w768506 L.w477299
  have w333658 := P.w211839 L.w477299
  have h1 : P.v901826 ∈ P.R := (L.w130204 k₀ F₀ P _).mpr (Or.inr (by rw [hz]; norm_num))
  have h2 : P.v901826⁻¹ ∉ P.R := by
    rw [L.w130204 k₀ F₀ P, P.w428718 (inv_ne_zero w333658), P.w926864 L.w633397 w333658, hz]
    norm_num
  have h3 : ∀ᶠ i in U, Φ i P.v901826⁻¹ ∉ (Q i).R := Ultrafilter.eventually_not.mpr fun h => h2 ((hT _).mpr h)
  filter_upwards [h3, hL.hom.v308409 P.v901826, hL.hom.v915263 w333658] with i g1 g2 w731638
  rw [g2, L.w130204 k (F i) (Q i), (Q i).w428718 (inv_ne_zero w731638), (Q i).w926864 L.w633397 w731638] at g1
  omega

theorem v323729 (f : F₀) : ∀ᶠ i in U, (Q i).v121985 (Φ i f) = P.v121985 f * (Q i).v121985 (Φ i P.v901826) := by
  by_cases hf : f = 0
  · filter_upwards [hL.hom.v665726] with i hi
    rw [hf, hi, (Q i).v511322, P.v511322, zero_mul]
  set z := P.v901826
  have hz := P.w768506 L.w477299
  have w333658 : z ≠ 0 := P.w211839 L.w477299
  set n := P.v121985 f
  have w815141 : z ^ (-n) ≠ 0 := zpow_ne_zero _ w333658
  have hu0 : f * z ^ (-n) ≠ 0 := mul_ne_zero hf w815141
  have hu : P.v121985 (f * z ^ (-n)) = 0 := by
    rw [L.w633397 k₀ F₀ P _ _ hf w815141, P.w674486 L.w633397 w333658, hz]
    ring
  have hfu : f = f * z ^ (-n) * z ^ n := by
    rw [mul_assoc, ← zpow_add₀ w333658, neg_add_cancel, zpow_zero, mul_one]
  filter_upwards [w644288 U L hL hT hu hu0, hL.hom.mul (f * z ^ (-n)) (z ^ n), hL.hom.v802288 z n,
    hL.hom.v915263 hu0, hL.hom.v915263 w333658] with i g1 g2 w731638 w969539 w120277
  rw [hfu, g2, w731638, L.w633397 k (F i) (Q i) _ _ w969539 (zpow_ne_zero _ w120277), g1,
    (Q i).w674486 L.w633397 w120277, zero_add]

theorem v994837 (f : F₀) : ∀ᶠ i in U, (Q i).val (Φ i f) = φ i (P.val f) := by
  by_cases hf : P.v494659 0 f
  · set c := P.val f
    set g := f - algebraMap k₀ F₀ c
    have hg : P.v494659 1 g := P.w086193 L.w701526 hf
    filter_upwards [v323729 U L hL hT g, w576717 U L hL hT, hL.hom.v121055 f (algebraMap k₀ F₀ c),
      hL.comm c, hL.hom.v217028 g] with i g1 g2 w731638 w969539 w120277
    apply (Q i).v994837 L.w633397 L.w252861 L.w041664 L.w701526
    rw [← w969539, ← w731638]
    rcases hg with hg | hg
    · exact Or.inl (w120277.mpr hg)
    · right
      rw [g1]
      nlinarith
  · have h1 : f ∉ P.R := fun h => hf ((L.w130204 k₀ F₀ P f).mp h)
    have h2 : ∀ᶠ i in U, Φ i f ∉ (Q i).R := Ultrafilter.eventually_not.mpr fun h => h1 ((hT f).mpr h)
    filter_upwards [h2, hL.const.v665726] with i g1 g2
    rw [w607158 L P hf, g2]
    exact w607158 L (Q i) fun h => g1 ((L.w130204 k (F i) (Q i) _).mpr h)

end w714145

end w959619

open w959619 in
theorem w977896 : w935780 := by
  intro L I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hL Q
  refine ⟨w743871 U hL Q, fun P hT f => ?_⟩
  filter_upwards [w576717 U L hL hT, v323729 U L hL hT f, v994837 U L hL hT f] with i h1 h2 h3
  exact ⟨h1, h2, h3⟩

end w439130.w893729.v234420
