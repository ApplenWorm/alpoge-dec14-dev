module
public import P.M90152
public import P.M56535

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace w357961.w080701.w072085
open w904492 w322504 w903466
variable {K : Type} [Field K] {M : w322504.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

omit [CharP K p] [IsAlgClosed K] in
theorem w291200 : v343061 (K := K) p (0 : ZMod p) = (0 : K) := by
  simp [v343061]
omit [CharP K p] [IsAlgClosed K] in
theorem w723175 : v343061 (K := K) p (1 : ZMod p) = (1 : K) := by
  simp [v343061]
omit [CharP K p] [IsAlgClosed K] in
theorem w221422 : v343061 (K := K) p OnePoint.infty = OnePoint.infty := by
  simp [v343061]

variable {L : OnePoint K → w559729 M}

open Classical in
theorem w556005 (hL : w182691 p L) (e : ℕ) :
    w926984 p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} (fun v => (p : ℝ≥0) ^ e • L v) (1 : K) =
      (p : ℝ≥0) ^ e • L (1 : K) := by
  let C : Finset (OnePoint (ZMod p)) :=
    {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty}
  have hN : C.map (v343061 p) = {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
    simp [C, Finset.map_insert, w291200, w723175, w221422]
  have h := w878228 p L (v343061 p ((1 : ZMod p) : OnePoint (ZMod p))) C e
  rw [(w314239 p e _).1, hN, hL.w368210, w723175] at h
  exact h

theorem w348189 (hL : w182691 p L) (e : ℕ) (T : w527648 M) : dist (T.v319415.v565840.v892529 (1, 1)) ((p : ℝ≥0) ^ e • L (1 : K)) ≤
    dist T.x₀ ((p : ℝ≥0) ^ e • L (0 : K)) + dist T.x₁ ((p : ℝ≥0) ^ e • L (1 : K)) +
      dist T.x' ((p : ℝ≥0) ^ e • L OnePoint.infty) := by
  classical
  let z : OnePoint K → w559729 M := fun v => if v = ((0 : K) : OnePoint K) then T.x₀ else
    if v = OnePoint.infty then T.x' else T.x₁
  have w423081 : w926984 p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} z (1 : K) =
      T.v319415.v565840.v892529 (1, 1) := by
    refine w986345 p _ z _ T.v319415 ![((0 : K) : OnePoint K), OnePoint.infty, ((1 : K) : OnePoint K)] ?_ ?_ ?_
    · intro v
      simp
      tauto
    · intro v
      fin_cases v <;> simp [w527648.v319415, w527648.v259673, v999155.v957874, v749107]
    · intro v
      fin_cases v <;> simp [w527648.v319415, z]
  rw [← w423081, ← w556005 p hL e]
  refine (w228926 p _ z _ _).trans (le_of_eq ?_)
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
    w556005 p hL e]
  simp only [z, OnePoint.coe_eq_coe, one_ne_zero, OnePoint.infty_ne_coe, OnePoint.coe_ne_infty, ite_true, ite_false]
  ring

end w357961.w080701.w072085
