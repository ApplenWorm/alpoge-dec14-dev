module

public import P.M77331
public import P.M98024
import P.M52771

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
variable {K : Type} [Field K] [Infinite K] {Λ : w143928 K} {M : w322504.{0} K}

namespace w628217
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {ξ η : w628217 Λ M}
theorem w590836 (ξ η : w628217 Λ M) : v593690 (ξ ⊞₂ η) ≤ ξ.v593690 + η.v593690 := by
  by_cases h : ξ.v593690 + η.v593690 = ∞
  · exact h ▸ le_top
  obtain ⟨hξ, hη⟩ := ENNReal.add_ne_top.1 h
  obtain ⟨fin, le⟩ := w398523.w661804 ∅ (fun _ => 0) hξ hη
  simp only [w943908, v201174, Finset.sum_empty, zero_sub] at le
  rw [← ENNReal.toReal_le_toReal fin h, ENNReal.toReal_add hξ hη]
  linarith
theorem w106031.box (h : ξ.w106031) (h' : η.w106031) : w106031 (ξ ⊞₂ η) :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, h'⟩) (w590836 ξ η)
theorem w106031.smul (h : ξ.w106031) (a : ℝ≥0) : w106031 (a • ξ) :=
  (w366098 ξ a).trans_ne (ENNReal.mul_ne_top ENNReal.coe_ne_top h)
theorem w661804 (h : ξ.w106031) (h' : η.w106031) : w943908 N z ξ + w943908 N z η ≤ w943908 N z (ξ ⊞₂ η) :=
  (w398523.w661804 N z h h').2
theorem w443476 (a : ℝ≥0) (ξ : w628217 Λ M) : w943908 N z (a • ξ) = a * w943908 N z ξ := by
  simp only [w943908, v201174, w148742, w366098, ENNReal.toReal_mul, ENNReal.coe_toReal, mul_sub, Finset.mul_sum]
theorem w915378 (y : M.F) : w943908 N z (w220534 Λ y) = ∑ v ∈ N, w530770 (z v) y := by
  simp only [w943908, v201174, w075439, w060490, ENNReal.toReal_zero, sub_zero]
theorem w459458 {M' : w322504.{0} K} (d : w322504.w976979 M M') (h : ξ.w106031) :
    (ξ.w954380 d).w106031 ∧ w943908 N z ξ ≤ w943908 N (fun v => d.w392085 (z v)) (ξ.w954380 d) := w398523.w459458 N z d h
structure w421156 (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (h : w628217 Λ M) : Prop where
  fin : h.w106031
  le : ∀ ξ : w628217 Λ M, ξ.w106031 → w943908 N z ξ ≤ w530770 ξ h
  eq : w943908 N z h = w225675 h ^ 2
variable {N z} {h h' : w628217 Λ M}
theorem w421156.w822533 (H : w421156 N z h) (hξ : ξ.w106031) : 2 * w943908 N z ξ - w225675 ξ ^ 2 ≤ w225675 h ^ 2 - dist ξ h ^ 2 := by
  linarith [H.le ξ hξ, v758105 ξ h]
theorem w421156.v561332 (H : w421156 N z h) (hξ : ξ.w106031) (h₁ : w225675 h ^ 2 ≤ 2 * w943908 N z ξ - w225675 ξ ^ 2) : ξ = h :=
  dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith [H.w822533 hξ]) (sq_nonneg _)))
theorem w421156.v745285 (H : w421156 N z h) {x : w775528 Λ M} (hx : x.v201174 ≠ ∞) :
    ∑ v ∈ N, w775528.v748064 v (z v) x - x.v201174.toReal ≤ w530770 (w560912.v777704 x) h :=
  (w398523.w026904 N z hx).ge.trans (H.le _ (w398523.w846945 hx).w361703)
private theorem w969477 (N : Finset (OnePoint K)) (z z' : OnePoint K → M.F) (ξ η : w628217 Λ M) :
    (w943908 N z ξ - w943908 N z' ξ) - (w943908 N z η - w943908 N z' η) ≤ (∑ v ∈ N, dist (z v) (z' v)) * dist ξ η := by
  have := Finset.sum_le_sum fun v (_ : v ∈ N) => w169465 ξ η v (z v) (z' v)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul] at this
  simp only [w943908]
  linarith
theorem w421156.v591684 {z' : OnePoint K → M.F} (H : w421156 N z h) (H' : w421156 N z' h') :
    dist h h' ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  have sq : dist h h' * dist h h' ≤ (∑ v ∈ N, dist (z v) (z' v)) * dist h h' := by
    linarith [w969477 N z z' h h', H.eq, H'.eq, H.le h' H'.fin, H'.le h H.fin, v758105 h h', w044525 h h']
  rcases (dist_nonneg (x := h) (y := h')).eq_or_lt with e | pos
  · exact e ▸ Finset.sum_nonneg fun _ _ => dist_nonneg
  · exact le_of_mul_le_mul_right sq pos
theorem w421156.v888235 {z' : OnePoint K → M.F} (H : w421156 N z h) (H' : w421156 N z' h') :
    0 ≤ w225675 h' ^ 2 - w225675 h ^ 2 - 2 * (w943908 N z' h - w943908 N z h) ∧
      w225675 h' ^ 2 - w225675 h ^ 2 - 2 * (w943908 N z' h - w943908 N z h) ≤ 2 * (∑ v ∈ N, dist (z v) (z' v)) ^ 2 := by
  refine ⟨by linarith [H'.w822533 H.fin, H.eq, sq_nonneg (dist h h')], ?_⟩
  linarith [w969477 N z z' h h', H.eq, H'.eq, H.le h' H'.fin, v758105 h h', w044525 h h',
    sq_nonneg (∑ v ∈ N, dist (z v) (z' v) - dist h h'), sq_nonneg (∑ v ∈ N, dist (z v) (z' v))]
end w628217
theorem v999155.w882868 {k : ℕ} (D : v999155 M k) (Λ : w143928 K) (N : Finset (OnePoint K)) (z : OnePoint K → M.F)
    (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd) (hg : ∀ v, D.v957874 v (v749107 (nd v)) = 0)
    (hz : ∀ v, D.z v = z (nd v)) : w628217.w421156 N z (D.v565840.w034975 Λ 0) := by
  have enum : w398523.v409689 N nd := ⟨w398523.w535660 D hg, hN⟩
  have fin : (D.v565840.w034975 Λ 0).w106031 := (D.v565840.w601979 0).1
  exact ⟨fin, fun _ => w398523.w655702 D Λ hg enum hz,
    ((w398523.w655702 D Λ hg enum hz fin).trans_eq (w206583 _)).antisymm (w398523.w491445 D Λ hg enum hz)⟩
end w904492
end w357961
