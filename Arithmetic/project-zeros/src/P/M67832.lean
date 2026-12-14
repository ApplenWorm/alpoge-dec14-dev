module
public import P.M98024

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560 w904492
section w904492
variable {K : Type} [Field K] (M : w322504.{0} K)
abbrev v885827 := M.Sub Unit
abbrev w559729 := w560912 (v885827 M)
variable {M}
theorem w404921 (N : Finset (OnePoint K)) : Pairwise fun v w : Fin N.card =>
    w004295 (N.equivFin.symm v).1 0 0 * w004295 (N.equivFin.symm w).1 0 1 ≠
      w004295 (N.equivFin.symm v).1 0 1 * w004295 (N.equivFin.symm w).1 0 0 := by
  intro v w hvw
  have w713276 : (N.equivFin.symm v).1 ≠ (N.equivFin.symm w).1 := fun h => hvw (by simpa using h)
  generalize (N.equivFin.symm v).1 = s, (N.equivFin.symm w).1 = t at w713276 ⊢
  induction s <;> induction t <;> simp_all [w004295, eq_comm]
def w272594 (N : Finset (OnePoint K)) (z : OnePoint K → w559729 M) (R : ℕ) : v999155 M N.card where
  g v := w004295 (N.equivFin.symm v).1
  det v := by rw [w554659]; exact one_ne_zero
  w560302 := w404921 N
  z v := w381057 R (z (N.equivFin.symm v).1)
  R _ := R
  int _ := w179018 R _
variable [Infinite K]
def w674138 (N : Finset (OnePoint K)) (z : OnePoint K → w559729 M) (R : ℕ) (s : OnePoint K) : w559729 M :=
  (w272594 N z R).v565840.v892529 (v749107 s)
open Classical in
def w215214 (Λ : w143928 K) (N : Finset (OnePoint K)) (z : OnePoint K → w559729 M) (f : ℕ) : v999155 M (N.image (Λ.v485831 f)).card :=
  w272594 (N.image (Λ.v485831 f)) (fun v => Λ.Q f • z (Λ.up f v)) (f * Λ.q ^ f)
def w397415 (Λ : w143928 K) (N : Finset (OnePoint K)) (z : OnePoint K → w559729 M) (s : OnePoint K) (f : ℕ) : w559729 M :=
  (Λ.Q f)⁻¹ • (w215214 Λ N z f).v565840.v892529 (v749107 (Λ.v485831 f s))
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
abbrev v485831 (e : ℕ) : OnePoint K → OnePoint K := (w143928.v254319 K p).v485831 e
def w926984 (N : Finset (OnePoint K)) (z : OnePoint K → w559729 M) (s : OnePoint K) : w559729 M :=
  haveI : Nonempty (w559729 M) := ⟨0⟩
  limUnder atTop (w397415 (w143928.v254319 K p) N z s)
omit [Infinite K] [CharP K p] [PerfectRing K p] in
theorem w217534 [Algebra (ZMod p) K] :
    Function.Injective (OnePoint.map (algebraMap (ZMod p) K)) := fun a b h => by
  induction a <;> induction b <;> simp_all [(algebraMap (ZMod p) K).injective.eq_iff]
def v343061 [Algebra (ZMod p) K] : OnePoint (ZMod p) ↪ OnePoint K := ⟨OnePoint.map (algebraMap _ _), w217534 p⟩

end w904492
end w357961.w080701
