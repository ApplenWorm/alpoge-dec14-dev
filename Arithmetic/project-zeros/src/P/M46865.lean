module

public import P.M67794
public import P.M00286
public import P.M08896
public import P.M50049

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w920300.v493898.w925054
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w920300.v493898

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w326514 {R : Type} [CommRing R] {r : ℕ} (a : R) (v : Fin (r + 1) → R) :
    w047857.w786356 (-a) (w047857.w786356 a v) = v := by
  simp only [w047857.w786356, Matrix.mulVec_mulVec, w047857.w700195, neg_add_cancel, w047857.w582252, Matrix.one_mulVec]

theorem w329984 {R : Type} [CommRing R] {r : ℕ} (a : R) (v : Fin (r + 1) → R) :
    w047857.w786356 a (w047857.w786356 (-a) v) = v := by
  simp only [w047857.w786356, Matrix.mulVec_mulVec, w047857.w700195, add_neg_cancel, w047857.w582252, Matrix.one_mulVec]

def w860332 {R : Type} [CommRing R] {ι G : Type} {r : ℕ} (s : G → R) :
    ((ι × Fin (r + 1)) × G → R) ≃ ((ι × Fin (r + 1)) × G → R) where
  toFun V ν := w047857.w786356 (s ν.2) (fun i => V ((ν.1.1, i), ν.2)) ν.1.2
  invFun V ν := w047857.w786356 (-s ν.2) (fun i => V ((ν.1.1, i), ν.2)) ν.1.2
  left_inv V := by
    funext ν
    exact congrFun (w326514 (s ν.2) fun i => V ((ν.1.1, i), ν.2)) ν.1.2
  right_inv V := by
    funext ν
    exact congrFun (w329984 (s ν.2) fun i => V ((ν.1.1, i), ν.2)) ν.1.2

open Classical in
theorem w753541 {P : Nat.Primes} {n : ℕ} {κ : Type} [Fintype κ] {r : ℕ}
    (s : (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) (E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n))
    (hE : w369767 (fun o i => E i o)) :
    w369767 (fun o (ν : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
      w047857.w786356 (s ν.2) (fun i => E ((ν.1.1, i), ν.2) o) ν.1.2) :=
  w063112.w523873 hE (w860332 s)

set_option maxHeartbeats 800000 in
open Classical in
theorem w447156 (w : w178017 L) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {κ : Type} [Fintype κ] {r : ℕ}
    (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hA : ∀ β i, w849085 n (A β i)) (t : ℝ≥0)
    (s : (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) (E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n))
    (hE : w369767 (fun o i => E i o)) :
    w855193 w P n (fun β i => t • A β i) s E = t • w855193 w P n A s E := by
  have h := w.v886128.w273869 P h7 (a := fun ν : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A ν.1.1 ν.1.2)
    (fun ν => hA ν.1.1 ν.1.2) t (w753541 s E hE)
  unfold w855193
  exact h

set_option maxHeartbeats 800000 in
open Classical in
theorem w991106 (w : w178017 L) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {κ : Type} [Fintype κ] {r : ℕ}
    (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hA : ∀ β i, w849085 n (A β i))
    (s : (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) (E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n))
    (hE : w369767 (fun o i => E i o)) :
    (w855193 w P n A s E).v463997 = 0 := by
  have h := w.v886128.w335658 P h7 (fun ν => hA ν.1.1 ν.1.2) (w753541 s E hE)
  unfold w855193
  exact h

theorem w800711 {K : Type} [Field K] {M : w322504.{0} K} (x y : M.F) (t : ℝ≥0) :
    dist (t • x) (t • y) = t * dist x y :=
  w357961.w903466.v039638 t x y

end w920300.v493898.w925054
