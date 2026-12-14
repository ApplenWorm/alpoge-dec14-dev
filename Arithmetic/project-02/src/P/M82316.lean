import P.M28235
import P.M54676

namespace w439130.w902588.w984841

open scoped NNReal Classical

theorem w171112 {α : Type} (C : α → Prop) (φ : α → ℤ) (s : Finset α) (hs : ∀ x, C x → φ x ≠ 0 → x ∈ s) :
    ∑ᶠ (x) (_ : C x), φ x = ∑ x ∈ s with C x, φ x := by
  refine finsum_cond_eq_sum_of_cond_iff φ fun {x} hx => ?_
  simp only [Finset.mem_filter]
  exact ⟨fun h => ⟨hs x h hx, h⟩, fun h => h.2⟩

theorem w406894 {α : Type} {C C' : α → Prop} {φ ψ : α → ℤ} (h : ∀ x, φ x ≠ 0 ∨ ψ x ≠ 0 → (C x ↔ C' x))
    (h' : ∀ x, C x → C' x → φ x = ψ x) : ∑ᶠ (x) (_ : C x), φ x = ∑ᶠ (x) (_ : C' x), ψ x := by
  refine finsum_congr fun x => ?_
  by_cases h1 : C x <;> by_cases h2 : C' x
  · simp [h1, h2, h' x h1 h2]
  · have : φ x = 0 := by by_contra h0; exact h2 ((h x (Or.inl h0)).1 h1)
    simp [h2, this]
  · have : ψ x = 0 := by by_contra h0; exact h1 ((h x (Or.inr h0)).2 h2)
    simp [h1, this]
  · simp [h1, h2]

theorem w136495 {α : Type} (C : α → Prop) {φ ψ : α → ℤ} (h : {x | C x ∧ φ x ≠ 0}.Finite)
    (h' : {x | C x ∧ ψ x ≠ 0}.Finite) :
    ∑ᶠ (x) (_ : C x), (φ x + ψ x) = ∑ᶠ (x) (_ : C x), φ x + ∑ᶠ (x) (_ : C x), ψ x :=
  finsum_mem_add_distrib' (s := {x | C x}) h h'

section Count
variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F] (hC : w325526) (C : w877358 k F → Prop)
include hC

theorem w569164 {a : F} (ha : a ≠ 0) : {x | C x ∧ x.v121985 a ≠ 0}.Finite :=
  (hC.w907986 k F a ha).subset fun _ h => h.2

theorem w341299 {a a' : F} (ha : a ≠ 0) (ha' : a' ≠ 0) :
    ∑ᶠ (x) (_ : C x), x.v121985 (a * a') = ∑ᶠ (x) (_ : C x), x.v121985 a + ∑ᶠ (x) (_ : C x), x.v121985 a' := by
  rw [← w136495 C (w569164 hC C ha) (w569164 hC C ha')]
  simp only [hC.w633397 k F _ a a' ha ha']

theorem w252282 {c : k} (hc : c ≠ 0) : ∑ᶠ (x) (_ : C x), x.v121985 (algebraMap k F c) = 0 := by
  simp [hC.w041664 k F _ c hc]

theorem w571649 {a : F} (ha : a ≠ 0) (hp : ∀ x, C x → x.v494659 0 a) {y : w877358 k F} (hy : C y) :
    y.v121985 a ≤ ∑ᶠ (x) (_ : C x), x.v121985 a := by
  rw [w171112 C _ (insert y (w569164 hC C ha).toFinset) fun x h1 h2 => by simp [h1, h2]]
  refine Finset.single_le_sum (f := fun x : w877358 k F => x.v121985 a) (fun x hx => ?_) (by simp [hy])
  exact (x.w428718 ha).1 (hp x (Finset.mem_filter.1 hx).2)

theorem w943250 {a : F} (ha : a ≠ 0) (hp : ∀ x, C x → x.v494659 0 a) : 0 ≤ ∑ᶠ (x) (_ : C x), x.v121985 a := by
  rw [w171112 C _ (w569164 hC C ha).toFinset fun x h1 h2 => by simp [h1, h2]]
  exact Finset.sum_nonneg fun x hx => (x.w428718 ha).1 (hp x (Finset.mem_filter.1 hx).2)

theorem w735181 {a : F} (ha : ∀ c : k, a ≠ algebraMap k F c) : ∃ x : w877358 k F, ¬x.v494659 0 a := by
  by_contra h
  push Not at h
  obtain ⟨c, hc⟩ := hC.w596665 k F a h
  exact ha c hc

omit hC in
theorem w904007 {a : F} (ha : ∀ c : k, a ≠ algebraMap k F c) : Transcendental k a := by
  intro h
  have := w030724.w026728 (k := k) (F := F)
  have h1 := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral)
  obtain ⟨c, hc⟩ := minpoly.degree_eq_one_iff.1 h1
  exact ha c hc.symm

end Count

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {b : Valuation Ω ℝ≥0}

theorem _root_.w439130.w902588.w338792.v159485 (h : w338792 L b) (l : L) : b (algebraMap L Ω l) ≤ 1 := by
  by_cases hl : l = 0
  · simp [hl]
  · exact (h.const l hl).le

theorem _root_.w439130.w902588.w338792.w105734 (h : w338792 L b) {c : Ω} {l : L} (hc : b (c - algebraMap L Ω l) < 1) :
    b c ≤ 1 := by
  simpa using b.map_add_le hc.le (h.v159485 l)

theorem _root_.w439130.w902588.w338792.w517104 (h : w338792 L b) {c : Ω} {l l' : L}
    (hc : b (c - algebraMap L Ω l) < 1) (hc' : b (c - algebraMap L Ω l') < 1) : l = l' := by
  by_contra w713276
  have := b.map_sub_lt hc' hc
  rw [sub_sub_sub_cancel_left, ← map_sub, h.const _ (sub_ne_zero.2 w713276)] at this
  exact lt_irrefl _ this

theorem _root_.w439130.w902588.w338792.w548895 (h : w338792 L b) {c : Ω} {l : L}
    (hc : b (c - algebraMap L Ω l) < 1) : b c = 1 ↔ l ≠ 0 := by
  constructor
  · rintro h1 rfl
    simp [h1] at hc
  · intro hl
    have := b.map_add_eq_of_lt_right (x := c - algebraMap L Ω l) (y := algebraMap L Ω l) (by rwa [h.const l hl])
    simpa [h.const l hl] using this

theorem _root_.w439130.w902588.w338792.v951725 (h : w338792 L b) : Infinite L := by
  have := h.char
  infer_instance

theorem w246239 {ι : Type} [Fintype ι] {v : ι → Valuation F ℝ≥0} {a : F} {s : ℝ≥0} :
    w223440 v a ≤ s ↔ ∀ i, v i a ≤ s := by simp [w223440]

theorem w123788 {ι : Type} [Fintype ι] (v : ι → Valuation F ℝ≥0) (a : F) (i : ι) : v i a ≤ w223440 v a :=
  w246239.1 le_rfl i

theorem w922063 {ι : Type} [Fintype ι] {v : ι → Valuation F ℝ≥0} {a : F} {s : ℝ≥0} (hs : 0 < s) :
    w223440 v a < s ↔ ∀ i, v i a < s := by simp [w223440, Finset.sup_lt_iff (show (⊥ : ℝ≥0) < s from hs)]

variable {S : w753444 L} (V : w815563 F S)

theorem w890754 (β : S.w931005) (C : w877358 Ω F → Prop) : V.Loc (S.w224517 β) C = V.Loc β C := by
  ext a
  simp only [w815563.Loc, Set.mem_setOf_eq, S.w460929 β]
  tauto

theorem w890668 {f : F} {β : S.w931005} (h : V.w799124 f β) : V.w993481 Ω f β β := ⟨h, h, fun _ _ => rfl⟩

variable {V} in
theorem w399714 {f : F} {β β' : S.w931005} (h : V.w993481 Ω f β β') : V.w993481 Ω f β' β :=
  ⟨h.2.1, h.1, fun a ha => (h.2.2 a ha).symm⟩

variable {V} in
theorem w230638 {f : F} {β β' β'' : S.w931005} (h : V.w993481 Ω f β β') (h' : V.w993481 Ω f β' β'') :
    V.w993481 Ω f β β'' := ⟨h.1, h'.2.1, fun a ha => (h.2.2 a ha).trans (h'.2.2 a ha)⟩

def w086452 [w030724 Ω F] (hC : w325526) (β : S.w931005) (C : w877358 Ω F → Prop) : Subring F where
  carrier := V.Loc β C
  mul_mem' ha hb := ⟨fun x hx => by simpa using x.w058150 hC.w633397 (ha.1 x hx) (hb.1 x hx),
    by rw [map_mul]; exact mul_le_one' ha.2.1 hb.2.1, by rw [map_mul]; exact mul_le_one' ha.2.2 hb.2.2⟩
  one_mem' := ⟨fun x _ => by simpa using x.w133803 hC.w041664 1, by simp, by simp⟩
  add_mem' ha hb := ⟨fun x hx => hC.w252861 _ _ x 0 _ _ (ha.1 x hx) (hb.1 x hx),
    Valuation.map_add_le _ ha.2.1 hb.2.1, Valuation.map_add_le _ ha.2.2 hb.2.2⟩
  zero_mem' := ⟨fun _ _ => Or.inl rfl, by simp, by simp⟩
  neg_mem' ha := ⟨fun x hx => x.w621548 hC.w633397 (ha.1 x hx), by simpa using ha.2.1, by simpa using ha.2.2⟩

theorem w428249 [w030724 Ω F] (hC : w325526) (hV : w398337 b V) (β : S.w931005) (C : w877358 Ω F → Prop) {c : Ω}
    (hc : b c ≤ 1) : algebraMap Ω F c ∈ V.Loc β C :=
  ⟨fun x _ => x.w133803 hC.w041664 c, by rwa [hV.ext], by rwa [hV.ext]⟩

variable {V} in
theorem w605361 (hb : w338792 L b) {β : S.w931005} {C : w877358 Ω F → Prop} (h : V.Germ b β C)
    (h' : V.Germ b (S.w224517 β) C) {a : F} (ha : a ∈ V.Loc β C) : V.ev β a = V.ev (S.w224517 β) a := by
  obtain ⟨x, hx⟩ := h.w571671
  exact hb.w517104 ((h.value a ha).2 x hx) ((h'.value a (by rwa [w890754])).2 x hx)

end w439130.w902588.w984841
