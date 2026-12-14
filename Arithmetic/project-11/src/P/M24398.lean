import P.M50007
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Rat.Star
import Mathlib.RingTheory.SimpleRing.Principal

noncomputable section
namespace w403962.w290609.Choice
open MvPolynomial Finset

def w488886 {k r : ℕ} (f : Fin k → Fin (r + 1)) : Fin k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)

theorem w095545 (k r : ℕ) : Function.Injective (w488886 (k := k) (r := r)) := by
  intro f g h
  funext i
  have := congrArg (fun s : Fin k →₀ ℕ => s i) h
  simp [w488886] at this
  exact Fin.ext this

def w383144 (k r : ℕ) (B : ℤ) : Finset (MvPolynomial (Fin k) ℤ) :=
  (Fintype.piFinset fun _ : Fin k → Fin (r + 1) => Icc (-B) B).image fun c => ∑ f,
      monomial (w488886 f) (c f)

theorem w826074 (k r : ℕ) (B : ℤ) : #(w383144 k r B) ≤ #(Icc (-B) B) ^ ((r + 1) ^ k) := by
  unfold w383144
  refine card_image_le.trans ?_
  simp

theorem w384974 {k r : ℕ} {B : ℤ} {P : MvPolynomial (Fin k) ℤ} (hP : P.totalDegree ≤ r)
    (hc : ∀ a, |P.coeff a| ≤ B) : P ∈ w383144 k r B := by
  classical
  unfold w383144
  refine mem_image.2 ⟨fun f => P.coeff (w488886 f), Fintype.mem_piFinset.2 fun f =>
      mem_Icc.2 (abs_le.1 (hc _)), ?_⟩
  have hsub : P.support ⊆ univ.image (w488886 (k := k) (r := r)) := by
    intro s hs
    have hle : ∀ i, s i < r + 1 := fun i =>
      Nat.lt_succ_of_le (((monomial_le_degreeOf i hs).trans (degreeOf_le_totalDegree P i)).trans hP)
    refine mem_image.2 ⟨fun i => ⟨s i, hle i⟩, mem_univ _, ?_⟩
    ext i
    simp [w488886]
  show ∑ f, monomial (w488886 f) (P.coeff (w488886 f)) = P
  calc ∑ f, monomial (w488886 f) (P.coeff (w488886 f))
      = ∑ s ∈ univ.image (w488886 (k := k) (r := r)), monomial s (P.coeff s) :=
        (sum_image (f := fun s => monomial s (P.coeff s)) fun f _ g _ h =>
            w095545 k r h).symm
    _ = ∑ s ∈ P.support, monomial s (P.coeff s) :=
        (sum_subset hsub fun s _ hs => by rw [notMem_support_iff.1 hs, monomial_zero]).symm
    _ = P := P.as_sum.symm

end w403962.w290609.Choice
