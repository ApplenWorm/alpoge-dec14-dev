module
public import P.M63571

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace w883580.Field
open w357961

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

namespace w194402
variable {T : v556251} {ω : Module.Basis D ℤ O} {f : ℕ} {w382319 : w823327 T ω f} {B : w490216 T ω f}
  {κ : Type} [Fintype κ]

theorem w335906 (s t : ℝ) {A : w382319.Q.tov747052.Sub κ} (hA : A ∈ w176785 w382319 B κ) :
    w144581 w382319 (s + t) A = w144581 w382319 s (w144581 w382319 t A) := by
  apply (w382319.J κ).injective
  rw [w596045 hA, w596045 (w808050 hA t), w596045 hA, v556251.w571527 _ _ hA.1]

theorem w168359 {A : w382319.Q.tov747052.Sub κ} (hA : A ∈ w176785 w382319 B κ) : w144581 w382319 0 A = A := by
  apply (w382319.J κ).injective
  rw [w596045 hA, v556251.w033000 hA.1]

theorem w258729 (r : ℝ) {A A' : w382319.Q.tov747052.Sub κ} (hA : A ∈ w176785 w382319 B κ) (hA' : A' ∈ w176785 w382319 B κ) :
    w144581 w382319 r A ≤ w144581 w382319 r A' ↔ A ≤ A' := by
  rw [← (w382319.J κ).le_iff_le, w596045 hA, w596045 hA', v556251.w369498 _ hA.1 hA'.1, (w382319.J κ).le_iff_le]

theorem w894706 (r : ℝ) : T.rel (B.u κ) (T.w857491 r (B.u κ)) ≠ ∞ := by
  rcases le_or_gt 0 r with hr | hr
  · rw [(B.pure κ).w530617 hr]
    exact ENNReal.ofReal_ne_top
  · have hle : B.u κ ≤ T.w857491 r (B.u κ) := by
      have e : B.u κ = T.w857491 (-r) (T.w857491 r (B.u κ)) := by
        rw [← v556251.w571527 _ _ B.w206807, neg_add_cancel, v556251.w033000 B.w206807]
      calc B.u κ = T.w857491 (-r) (T.w857491 r (B.u κ)) := e
        _ ≤ T.w857491 r (B.u κ) := T.w181628 (-r) (by linarith) _ (T.w647272 r _ B.w206807)
    rw [T.w644840 hle]
    exact ENNReal.zero_ne_top

theorem w406331 {A : w382319.Q.tov747052.Sub κ} (hA : A ∈ w164282 w382319 B κ) (r : ℝ) : w144581 w382319 r A ∈ w164282 w382319 B κ := by
  refine ⟨w808050 hA.1 r, ?_⟩
  rw [w596045 hA.1]
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨w894706 r, ?_⟩)
    (T.w668624 _ (T.w857491 r (B.u κ)) _)
  rw [v556251.w530617 r B.w206807 hA.1.1]
  exact hA.2

variable (w382319 B) in
def w211715 (s : ℝ) (κ : Type) [Fintype κ] : w164282 w382319 B κ ≃o w164282 w382319 B κ where
  toFun A := ⟨w144581 w382319 (-s) A.1, w406331 A.2 _⟩
  invFun A := ⟨w144581 w382319 s A.1, w406331 A.2 _⟩
  left_inv A := Subtype.ext (by
    change w144581 w382319 s (w144581 w382319 (-s) A.1) = A.1
    rw [← w335906 _ _ A.2.1, add_neg_cancel, w168359 A.2.1])
  right_inv A := Subtype.ext (by
    change w144581 w382319 (-s) (w144581 w382319 s A.1) = A.1
    rw [← w335906 _ _ A.2.1, neg_add_cancel, w168359 A.2.1])
  map_rel_iff' {A A'} := by
    change w144581 w382319 (-s) A.1 ≤ w144581 w382319 (-s) A'.1 ↔ A.1 ≤ A'.1
    exact w258729 _ A.2.1 A'.2.1

theorem w399310 (s : ℝ) (A : w164282 w382319 B κ) : (w211715 w382319 B s κ A).1 = w144581 w382319 (-s) A.1 := rfl

end w194402

end w883580.Field
