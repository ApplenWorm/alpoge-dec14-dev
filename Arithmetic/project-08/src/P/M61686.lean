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

theorem w820043.v633342 (hS : Φ.w820043 A S) (hT : Φ.w820043 A T) : S = T := le_antisymm (hS.mono hT subset_rfl) (hT.mono hS subset_rfl)

theorem w820043.congr (hS : Φ.w820043 A S) (h : A = B) : Φ.w820043 B S := h ▸ hS

theorem w224517 (hx : Φ.Rep f x) (hy : Φ.Rep (fun ω => -f ω) y) : w880964 x y := by
  have := Φ.add hx hy
  simp only [add_neg_cancel] at this
  exact v633342 this Φ.v665726

theorem w990904 (hx : Φ.Rep f x) (hy : Φ.Rep (fun ω => -f ω) y) (hz : Φ.Rep g z) : w746031 x y z := by
  rw [(w224517 hx hy).w584887, Φ.w360990 hz hx, Φ.w360990 hz hy]
  simp only [mul_neg, integral_neg, add_neg_cancel]

theorem w822614 (hx : Φ.Rep f x) (hy : Φ.Rep g y) (h : w880964 x y) : Φ.Rep (fun ω => -f ω) y := by
  obtain ⟨u, hu⟩ := Φ.ex (Φ.w766448 hx).neg (Φ.memLp hx).neg
  rwa [(w224517 hx hu).w219155 h (w990904 hx hu hy)]

variable [IsFiniteMeasure ν]
theorem w880934 (Φ : Flat L ν) : Φ.w820043 ∅ ⊥ := by
  obtain ⟨S, hS⟩ := Φ.w380268 .empty
  rwa [← w694147.w974805 (a := S) (by rw [hS.v994837, measureReal_empty])]

theorem w528643 (Φ : Flat L ν) : Φ.w820043 univ ⊤ := by
  obtain ⟨S, hS⟩ := Φ.w380268 .univ
  rwa [← w694147.w614521 (a := S) (by rw [hS.v994837, Φ.w571808])]

theorem w820043.v109439 {J : Type*} (s : Finset J) {E : J → Set Ω} {U : J → L} (h : ∀ j ∈ s, Φ.w820043 (E j) (U j)) :
    Φ.w820043 (⋃ j ∈ s, E j) (s.sup U) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.w880934
  | insert j s _ ih =>
    rw [Finset.set_biUnion_insert, Finset.sup_insert]
    exact (h j (Finset.mem_insert_self j s)).v479243 (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem w820043.v538817 (hS : Φ.w820043 A S) (hT : Φ.w820043 Aᶜ T) : IsCompl S T :=
  ⟨disjoint_iff.2 (((hS.v467638 hT).congr (inter_compl_self A)).v633342 Φ.w880934),
    codisjoint_iff.2 (((hS.v479243 hT).congr (union_compl_self A)).v633342 Φ.w528643)⟩

theorem w820043.split {U : L} (hS : Φ.w820043 A S) (hT : Φ.w820043 Aᶜ T) (hU : Φ.w820043 B U) : U = (U ⊓ S) ⊔ (U ⊓ T) :=
  hU.v633342 (((hU.v467638 hS).v479243 (hU.v467638 hT)).congr (inter_union_compl B A))

theorem w126467 (hf : Measurable f) (h2 : MemLp f 2 ν) (h : ∀ a, Φ.w820043 (f ⁻¹' Ici a) (x.step a)) : Φ.Rep f x := by
  obtain ⟨u, hu⟩ := Φ.ex hf h2
  rwa [show x = u from w560912.ext (funext fun a => (h a).v633342 (w379873 hu a))]

theorem v933416 (hx : Φ.Rep f x) (c : ℝ) : Φ.Rep (fun ω => f ω + c) (x.v933416 c) :=
  w126467 ((Φ.w766448 hx).add_const c) ((Φ.memLp hx).add (memLp_const c)) fun a =>
    (w379873 hx (a - c)).congr (by ext ω; simp)
end Flat

theorem w469112.w222637 {L : Type*} [w694147 L] {J : Type} [Fintype J] {x x' : J → w560912 L} (h : w469112 x x') :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω) (_ : IsFiniteMeasure ν) (Φ : Flat L ν) (f : J → Ω → ℝ),
      ∀ j, Φ.Rep (f j) (x j) ∧ Φ.Rep (fun ω => -f j ω) (x' j) := by
  have H : w469112 (Sum.elim x x') (Sum.elim x' x) := by
    refine ⟨fun j => ?_, fun i j => ?_⟩
    · cases j with
      | inl j => exact h.w224517 j
      | inr j => exact (h.w224517 j).symm
    · rcases i with i | i <;> rcases j with j | j
      exacts [h.w990904 i j, (h.w990904 i j).symm, (h.w990904 i j).imp w746031.symm w746031.symm,
        (h.w990904 i j).symm.imp w746031.symm w746031.symm]
  obtain ⟨ν, fin, Φ, rep⟩ := H.w079459
  exact ⟨_, _, ν, fin, Φ, fun j ω => ω (.inl j), fun j =>
    ⟨rep (.inl j), Flat.w822614 (rep (.inl j)) (rep (.inr j)) (h.w224517 j)⟩⟩

end w357961.w560912
