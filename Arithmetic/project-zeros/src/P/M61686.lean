module

public import P.M65247
public import P.M58294

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w560912
open w903466
namespace Flat
variable {L : Type*} [w694147 L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Φ : Flat L ν}
  {f g : Ω → ℝ} {x y z : w560912 L} {A B : Set Ω} {S T : L}

theorem w820043.v633342 (hS : Φ.w820043 A S) (hT : Φ.w820043 A T) : S = T := by
  have h := congrArg (fun w : w560912 L => w.step 1) (Flat.v633342 hS.rep hT.rep)
  simpa only [w429276 _ one_pos le_rfl] using h

theorem w820043.congr (hS : Φ.w820043 A S) (h : A = B) : Φ.w820043 B S := h ▸ hS

theorem w224517 (hx : Φ.Rep f x) (hy : Φ.Rep (fun ω => -f ω) y) : w880964 x y := by
  have h := Φ.add hx hy
  simp only [add_neg_cancel] at h
  exact Flat.v633342 h (Flat.v665726 Φ)

theorem w990904 (hx : Φ.Rep f x) (hy : Φ.Rep (fun ω => -f ω) y) (hz : Φ.Rep g z) : w746031 x y z := by
  rw [(w224517 hx hy).w584887, Φ.w360990 hz hx, Φ.w360990 hz hy]
  simp [integral_neg]

theorem w822614 (hx : Φ.Rep f x) (hy : Φ.Rep g y) (h : w880964 x y) : Φ.Rep (fun ω => -f ω) y := by
  obtain ⟨y', hy'⟩ := Φ.ex (f := fun ω => -f ω) (Φ.w766448 hx).neg (Φ.memLp hx).neg
  rw [(w224517 hx hy').w219155 h (w990904 hx hy' hy)]
  exact hy'

variable [IsFiniteMeasure ν]
theorem w880934 (Φ : Flat L ν) : Φ.w820043 ∅ ⊥ := by
  obtain ⟨S, hS⟩ := w380268 Φ MeasurableSet.empty
  have e : S = ⊥ := by
    by_contra w713276
    have w573381 := w919496.strict (bot_lt_iff_ne_bot.2 w713276)
    rw [hS.v994837, w694147.val_bot] at w573381
    simp at w573381
  exact e ▸ hS

theorem w528643 (Φ : Flat L ν) : Φ.w820043 univ ⊤ := by
  obtain ⟨S, hS⟩ := w380268 Φ MeasurableSet.univ
  have e : S = ⊤ := by
    by_contra w713276
    have w573381 := w919496.strict (lt_top_iff_ne_top.2 w713276)
    rw [hS.v994837, w571808 Φ] at w573381
    exact lt_irrefl (v296260 L) w573381
  exact e ▸ hS

theorem w820043.v109439 {J : Type*} (s : Finset J) {E : J → Set Ω} {U : J → L}
    (h : ∀ j ∈ s, Φ.w820043 (E j) (U j)) : Φ.w820043 (⋃ j ∈ s, E j) (s.sup U) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w880934 Φ
  | insert j s _ ih =>
    rw [Finset.sup_insert, Finset.set_biUnion_insert]
    exact (h j (Finset.mem_insert_self j s)).v479243 (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem w820043.v538817 (hS : Φ.w820043 A S) (hT : Φ.w820043 Aᶜ T) : IsCompl S T :=
  IsCompl.of_eq (((hS.v467638 hT).congr (inter_compl_self A)).v633342 (w880934 Φ))
    (((hS.v479243 hT).congr (union_compl_self A)).v633342 (w528643 Φ))

theorem w820043.split {U : L} (hS : Φ.w820043 A S) (hT : Φ.w820043 Aᶜ T) (hU : Φ.w820043 B U) : U = (U ⊓ S) ⊔ (U ⊓ T) :=
  ((((hU.v467638 hS).v479243 (hU.v467638 hT)).congr (inter_union_compl B A)).v633342 hU).symm

theorem w126467 (hf : Measurable f) (h2 : MemLp f 2 ν)
    (h : ∀ a, Φ.w820043 (f ⁻¹' Ici a) (x.step a)) : Φ.Rep f x := by
  obtain ⟨y, hy⟩ := Φ.ex hf h2
  rw [← w560912.ext (funext fun a => (w379873 hy a).v633342 (h a))]
  exact hy

theorem v933416 (hx : Φ.Rep f x) (c : ℝ) : Φ.Rep (fun ω => f ω + c) (x.v933416 c) := by
  refine w126467 ((Φ.w766448 hx).add_const c) ((Φ.memLp hx).add (memLp_const c)) fun a => ?_
  rw [w328518]
  refine (w379873 hx (a - c)).congr ?_
  ext ω
  simp
end Flat

theorem w469112.w222637 {L : Type*} [w694147 L] {J : Type} [Fintype J] {x x' : J → w560912 L}
    (h : w469112 x x') : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω) (_ : IsFiniteMeasure ν)
      (Φ : Flat L ν) (f : J → Ω → ℝ),
      ∀ j, Φ.Rep (f j) (x j) ∧ Φ.Rep (fun ω => -f j ω) (x' j) := by
  have hc : w469112 (Sum.elim x x') (Sum.elim x' x) := by
    refine ⟨by rintro (j | j); exacts [h.w224517 j, (h.w224517 j).symm], ?_⟩
    rintro (i | i) (k | k)
    · exact h.w990904 i k
    · exact (h.w990904 i k).symm
    · exact ⟨(h.w990904 i k).1.symm, (h.w990904 i k).2.symm⟩
    · exact ⟨(h.w990904 i k).2.symm, (h.w990904 i k).1.symm⟩
  obtain ⟨ν, hν, Φ, hΦ⟩ := hc.w079459
  exact ⟨J ⊕ J → ℝ, inferInstance, ν, hν, Φ, fun j ω => ω (Sum.inl j),
    fun j => ⟨hΦ (.inl j), Flat.w822614 (hΦ (.inl j)) (hΦ (.inr j)) (h.w224517 j)⟩⟩

end w357961.w560912
