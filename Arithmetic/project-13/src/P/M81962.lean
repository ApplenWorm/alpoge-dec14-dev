import P.M21912

open scoped ENNReal
noncomputable section
namespace w439130.w906888.v602443.w461137
open w357961 w439130.w906888 w439130.w906888.w682013

private theorem w569206 (A : v166225) (q : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.w199037 q (S ⊓ S') = A.B.w199037 q S ⊓ A.B.w199037 q S' := by
  classical
  simpa only [w790957.w672750, v747052.Sub.w814341] using A.B.w373948 q 1 S S'

private theorem w308687 (A : v166225) (q : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.w546686 q (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (S.w530411 S') =
      (A.B.pl q).T.rel (A.B.w199037 q (S ⊔ S')) (A.B.w199037 q S ⊔ A.B.w199037 q S') := by
  have cast : w837720 A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) =
      Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp
  simp only [w585747.w546686, cast, A.B.w789482, v747052.Sub.w182493, v747052.Sub.v117787]

private theorem w325322 (A : v166225) (q : Nat.Primes) {S S' : A.M.Sub Unit} (hS : A.v968609 S)
    (hS' : A.v968609 S') : (A.B.pl q).T.rel (A.B.w199037 q (S ⊔ S')) (A.B.w199037 q S ⊔ A.B.w199037 q S') ≠ ∞ := by
  have h := A.dg.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (S.w530411 S')
      (v747052.v968609.w530411 hS hS')
  have hq : ENNReal.ofReal (Real.log q) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast q.2.one_lt))).ne'
  rw [← w308687]
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h q (by rw [htop, ENNReal.mul_top hq])

theorem w481146 : w760073 := by
  intro A q S S' n hS hS'
  simp only [w585747.w689796, w585747.w640768, w569206]
  exact v556251.w772769 (A.B.w087250 q S).1 (A.B.w087250 q S').1 (A.B.w087250 q _).1
    ((A.B.w199037 q).mono.le_map_sup S S') (w325322 A q hS hS') n.pt.2

end w439130.w906888.v602443.w461137
