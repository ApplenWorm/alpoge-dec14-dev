module
public import P.M11735
public import P.M31633

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace w883580.Field
open w357961

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

namespace w782768

theorem w375606 (T : v556251) {ι κ : Type} [Fintype ι] [Fintype κ] (A A' : T.Sub ι) (C C' : T.Sub κ) :
    T.rel (A.w530411 C) (A'.w530411 C') ≤ T.rel A A' + T.rel C C' := by
  rw [v747052.Sub.w747032, v747052.Sub.w747032]
  refine (w632762 _ _ _).trans (add_le_add ?_ ?_)
  · exact (w610480 inf_le_left _).trans (w924590.w623030 _ _ _ _)
  · exact (w610480 inf_le_right _).trans (w924590.w623030 _ _ _ _)

open Classical in
theorem w557734 {T : v556251} {ω : Module.Basis D ℤ O} {f : ℕ} (w382319 : w823327 T ω f) (B : w490216 T ω f)
    (ι κ : Type) [Fintype ι] [Fintype κ] :
    B.u (ι ⊕ κ) = ((B.u ι).w530411 (B.u κ)).map (w805286 (Equiv.sumProdDistrib ι κ D).symm) := by
  rw [← w382319.w568007 B (ι ⊕ κ), w179441.w016701, w382319.w782324, w382319.w568007, w382319.w568007]

end w782768

namespace w194402
variable {T : v556251} {ω : Module.Basis D ℤ O} {f : ℕ} {w382319 : w823327 T ω f} {B : w490216 T ω f}

theorem w618227 {ι κ : Type} [Fintype ι] [Fintype κ] : ∀ S ∈ w176785 w382319 B ι, ∀ S' ∈ w176785 w382319 B κ,
    S.w530411 S' ∈ w176785 w382319 B (ι ⊕ κ) := by
  intro S hS S' hS'
  refine ⟨?_, ?_⟩ <;> rw [w382319.w782324]
  · exact T.w944867 _ _ (T.w576429 _ hS.1 _ hS'.1)
  · have h := hS.2.add hS'.2
    rw [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) (fun φ => ?_)
    dsimp only
    rw [w782768.w557734 w382319 B ι κ, v556251.w956639 _ _ (T.w576429 _ B.w206807 _ B.w206807),
      v556251.w309448 _ B.w206807 B.w206807]
    exact (w924590.w112482 _ _ _ _).trans (w782768.w375606 T _ _ _ _)

theorem w159310 {ι κ : Type} [Fintype ι] [Fintype κ] : ∀ A ∈ w164282 w382319 B ι, ∀ A' ∈ w164282 w382319 B κ,
    A.w530411 A' ∈ w164282 w382319 B (ι ⊕ κ) := by
  intro A hA A' hA'
  refine ⟨w618227 A hA.1 A' hA'.1, ?_⟩
  rw [w382319.w782324, w782768.w557734 w382319 B ι κ]
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hA.2, hA'.2⟩)
    ((w924590.w112482 _ _ _ _).trans (w782768.w375606 T _ _ _ _))

end w194402

end w883580.Field
