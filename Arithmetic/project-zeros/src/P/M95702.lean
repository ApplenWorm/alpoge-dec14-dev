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
  rcases eq_or_ne ξ.v593690 ⊤ with h | h; · simp [h]
  rcases eq_or_ne η.v593690 ⊤ with h' | h'; · simp [h']
  obtain ⟨hf, hle⟩ := w398523.w661804 ∅ (fun _ => (0 : M.F)) h h'
  rw [← ENNReal.toReal_le_toReal hf (ENNReal.add_ne_top.2 ⟨h, h'⟩), ENNReal.toReal_add h h']
  simp only [w943908, v201174, Finset.sum_empty] at hle; linarith
theorem w106031.box (h : ξ.w106031) (h' : η.w106031) : w106031 (ξ ⊞₂ η) :=
  (w398523.w661804 ∅ (fun _ => (0 : M.F)) h h').1
theorem w106031.smul (h : ξ.w106031) (a : ℝ≥0) : w106031 (a • ξ) := by
  unfold w106031 at *; rw [w366098]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top h
theorem w661804 (h : ξ.w106031) (h' : η.w106031) : w943908 N z ξ + w943908 N z η ≤ w943908 N z (ξ ⊞₂ η) :=
  (w398523.w661804 N z h h').2
theorem w443476 (a : ℝ≥0) (ξ : w628217 Λ M) : w943908 N z (a • ξ) = a * w943908 N z ξ := by
  simp only [w943908, v201174, w148742, w366098, ← Finset.mul_sum, ENNReal.toReal_mul, ENNReal.coe_toReal, mul_sub]
theorem w915378 (y : M.F) : w943908 N z (w220534 Λ y) = ∑ v ∈ N, w530770 (z v) y := by
  simp [w943908, v201174, w075439, w060490]
theorem w459458 {M' : w322504.{0} K} (d : w322504.w976979 M M') (h : ξ.w106031) :
    (ξ.w954380 d).w106031 ∧ w943908 N z ξ ≤ w943908 N (fun v => d.w392085 (z v)) (ξ.w954380 d) := w398523.w459458 N z d h
structure w421156 (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (h : w628217 Λ M) : Prop where
  fin : h.w106031
  le : ∀ ξ : w628217 Λ M, ξ.w106031 → w943908 N z ξ ≤ w530770 ξ h
  eq : w943908 N z h = w225675 h ^ 2
variable {N z} {h h' : w628217 Λ M}
theorem w421156.w822533 (H : w421156 N z h) (hξ : ξ.w106031) : 2 * w943908 N z ξ - w225675 ξ ^ 2 ≤ w225675 h ^ 2 - dist ξ h ^ 2 := by
  linarith [H.le ξ hξ, w903466.v758105 ξ h]
theorem w421156.v561332 (H : w421156 N z h) (hξ : ξ.w106031) (h₁ : w225675 h ^ 2 ≤ 2 * w943908 N z ξ - w225675 ξ ^ 2) : ξ = h :=
  dist_le_zero.1 (by nlinarith [H.w822533 hξ, dist_nonneg (x := ξ) (y := h)])
theorem w421156.v745285 (H : w421156 N z h) {x : w775528 Λ M} (hx : x.v201174 ≠ ∞) :
    ∑ v ∈ N, w775528.v748064 v (z v) x - x.v201174.toReal ≤ w530770 (w560912.v777704 x) h := by
  have := H.le _ (w398523.w846945 hx).w361703
  rwa [w398523.w026904 N z hx] at this
private theorem w969477 (N : Finset (OnePoint K)) (z z' : OnePoint K → M.F) (ξ η : w628217 Λ M) :
    (w943908 N z ξ - w943908 N z' ξ) - (w943908 N z η - w943908 N z' η) ≤ (∑ v ∈ N, dist (z v) (z' v)) * dist ξ η := by
  have := Finset.sum_le_sum fun v (_ : v ∈ N) => w169465 ξ η v (z v) (z' v)
  simp only [w943908, Finset.sum_mul, Finset.sum_sub_distrib] at this ⊢; linarith
theorem w421156.v591684 {z' : OnePoint K → M.F} (H : w421156 N z h) (H' : w421156 N z' h') :
    dist h h' ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  have s1 := H.w822533 H'.fin; rw [dist_comm h' h] at s1
  have : dist h h' ^ 2 ≤ (∑ v ∈ N, dist (z v) (z' v)) * dist h h' := by
    linarith [H'.w822533 H.fin, w969477 N z z' h h', H.eq, H'.eq]
  nlinarith [dist_nonneg (x := h) (y := h'),
    Finset.sum_nonneg fun v (_ : v ∈ N) => dist_nonneg (x := z v) (y := z' v)]
theorem w421156.v888235 {z' : OnePoint K → M.F} (H : w421156 N z h) (H' : w421156 N z' h') :
    0 ≤ w225675 h' ^ 2 - w225675 h ^ 2 - 2 * (w943908 N z' h - w943908 N z h) ∧
      w225675 h' ^ 2 - w225675 h ^ 2 - 2 * (w943908 N z' h - w943908 N z h) ≤ 2 * (∑ v ∈ N, dist (z v) (z' v)) ^ 2 := by
  have s1 := H.w822533 H'.fin; rw [dist_comm h' h] at s1
  have s2 := H'.w822533 H.fin
  constructor
  · nlinarith [H.eq, sq_nonneg (dist h h')]
  · nlinarith [H.eq, H'.eq, w969477 N z z' h h', sq_nonneg ((∑ v ∈ N, dist (z v) (z' v)) - dist h h'),
      sq_nonneg (∑ v ∈ N, dist (z v) (z' v))]
end w628217
theorem v999155.w882868 {k : ℕ} (D : v999155 M k) (Λ : w143928 K) (N : Finset (OnePoint K)) (z : OnePoint K → M.F)
    (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd) (hg : ∀ v, D.v957874 v (v749107 (nd v)) = 0)
    (hz : ∀ v, D.z v = z (nd v)) : w628217.w421156 N z (D.v565840.w034975 Λ 0) := by
  have hE : w398523.v409689 N nd := ⟨w398523.w535660 D hg, hN⟩
  have le := fun (ξ : w628217 Λ M) (hξ : ξ.w106031) => w398523.w655702 D Λ hg hE hz hξ
  have fin := (D.v565840.w601979 (Λ := Λ) 0).1
  exact ⟨fin, le, le_antisymm ((le _ fin).trans_eq (w903466.w206583 _)) (w398523.w491445 D Λ hg hE hz)⟩
end w904492
end w357961
