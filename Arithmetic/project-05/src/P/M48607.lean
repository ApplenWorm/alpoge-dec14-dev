module
public import P.M59692

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial

namespace w353635

theorem w051966 {E k σ : Type} [Field E] [CommRing k] [Algebra k E] (O : ValuationSubring E)
    (q : MvPolynomial σ k) (hq : ∀ α, algebraMap k E (q.coeff α) ∈ O) {x y : σ → E} (hx : ∀ i, x i ∈ O)
    (hy : ∀ i, y i ∈ O) (hxy : ∀ i, O.valuation (x i - y i) < 1) :
    O.valuation (aeval x q - aeval y q) < 1 := by
  classical
  have key : ∀ (z : σ → E) (hz : ∀ i, z i ∈ O), aeval z q = O.subtype
      (∑ m ∈ q.support, (⟨algebraMap k E (q.coeff m), hq m⟩ : O) * ∏ i ∈ m.support, (⟨z i, hz i⟩ : O) ^ m i) := by
    intro z hz
    simp only [map_sum, map_mul, map_prod, map_pow, ValuationSubring.coe_subtype]
    rw [aeval_def, eval₂_eq]
  have hres : ∀ i, IsLocalRing.residue O ⟨x i, hx i⟩ = IsLocalRing.residue O ⟨y i, hy i⟩ := fun i => by
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff]
    exact hxy i
  rw [key x hx, key y hy, ← map_sub, ValuationSubring.coe_subtype]
  refine (O.valuation_lt_one_iff _).1 ?_
  rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
  simp only [map_sum, map_mul, map_prod, map_pow, hres]

variable {S : w192698} {O : ValuationSubring S.E}

theorem w738463 {x y : Fin (S.r + 1) → S.E} (hx : S.v661921 O x)
    (hxy : ∀ l, O.valuation (x l - y l) < 1) : S.v661921 O y := by
  obtain ⟨w538510, o, ho, hxo⟩ := hx
  have hy : ∀ l, y l = x l - (x l - y l) := fun l => by ring
  refine ⟨fun l => ?_, o, ho, ?_⟩
  · rw [hy l, ← O.valuation_le_one_iff]
    exact Valuation.map_sub_le _ ((O.valuation_le_one_iff _).2 (w538510 l)) (hxy l).le
  · rw [hy o, Valuation.map_sub_eq_of_lt_left _ (by rw [hxo]; exact hxy o), hxo]

theorem w888710 {x : Fin (S.r + 1) → S.E} (hx : S.v661921 O x) : ∃ l, x l ≠ 0 := by
  obtain ⟨-, o, -, hxo⟩ := hx
  exact ⟨o, fun h => by simp [h] at hxo⟩

theorem w938732 {p q : S.G.v294081 S.E} {x y} (hp : p.v753664 x) (hq : q.v753664 y) {j : Fin S.G.n}
    (h : S.v661921 O fun l => aeval (Sum.elim x y) (S.G.law j l)) :
    (p - q).v753664 fun l => aeval (Sum.elim x y) (S.G.law j l) := by
  obtain ⟨l, hl⟩ := w888710 h
  exact S.G.sound _ p q x y hp hq j l hl

theorem w097271 {p : S.G.v294081 S.E} (hp : S.Integral O p) : S.v154270 O p p := by
  obtain ⟨x, hx, hxp⟩ := hp
  exact ⟨x, x, hx, hx, hxp, fun l => by simp⟩

theorem w808519 {p q : S.G.v294081 S.E} (h : S.v154270 O p q) : S.v154270 O q p := by
  obtain ⟨x, y, hx, hy, hxp, hxy⟩ := h
  exact ⟨y, x, hy, hx, w738463 hxp hxy, fun l => by rw [Valuation.map_sub_swap]; exact hxy l⟩

theorem w286457 {p q : S.G.v294081 S.E} (h : S.v154270 O p q) : S.Integral O p := by
  obtain ⟨x, -, hx, -, hxp, -⟩ := h
  exact ⟨x, hx, hxp⟩

theorem w162718 (hO : S.w966096 O) {p p' q q' : S.G.v294081 S.E} (hp : S.v154270 O p p')
    (hq : S.v154270 O q q') : S.v154270 O (p - q) (p' - q') := by
  obtain ⟨x, x', hx, hx', hxp, hxx⟩ := hp
  obtain ⟨y, y', hy, hy', hyp, w315725⟩ := hq
  obtain ⟨j, hj⟩ := hO.2.2 p q x y hx hy hxp hyp
  have w660940 := w738463 hxp hxx
  have w605841 := w738463 hyp w315725
  have w337904 : ∀ l, O.valuation (aeval (Sum.elim x y) (S.G.law j l) - aeval (Sum.elim x' y') (S.G.law j l)) < 1 :=
    fun l => w051966 O _ (fun α => hO.1 j l α) (fun s => by cases s <;> simp [hxp.1, hyp.1])
      (fun s => by cases s <;> simp [w660940.1, w605841.1]) (fun s => by cases s <;> simp [hxx, w315725])
  exact ⟨_, _, w938732 hx hy hj, w938732 hx' hy' (w738463 hj w337904), hj, w337904⟩

theorem v190471 (hO : S.w966096 O) {p q : S.G.v294081 S.E} (hp : S.Integral O p) (hq : S.Integral O q) :
    S.Integral O (p - q) :=
  w286457 (w162718 hO (w097271 hp) (w097271 hq))

end w353635

open w353635 in
theorem w661110 : w353635 := by
  intro S O hO
  have h0 : S.v154270 O 0 0 := w097271 hO.2.1
  refine ⟨AddSubgroup.ofSub {p | S.Integral O p} ⟨0, hO.2.1⟩ fun p hp q hq => ?_,
    AddSubgroup.ofSub {p | S.v154270 O p 0} ⟨0, h0⟩ fun p hp q hq => ?_,
    fun p => Iff.rfl, fun p => Iff.rfl, fun p hp q hq => ⟨fun h => ?_, fun h => ?_⟩⟩
  · simpa [sub_eq_add_neg] using v190471 hO hp hq
  · simpa [sub_eq_add_neg] using w162718 hO hp hq
  · have h' := w162718 hO (w097271 (S := S) hp) h
    simp only [sub_sub_cancel, sub_zero] at h'
    exact w808519 h'
  · have h' := w162718 hO h (w097271 (S := S) hq)
    rw [sub_self] at h'
    exact h'

end w387988.w430892
