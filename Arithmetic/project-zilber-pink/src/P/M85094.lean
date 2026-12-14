import P.M24435
import P.M20503
import P.M41795

set_option autoImplicit false
noncomputable section
namespace w399838.K.w536022
open MvPolynomial
theorem w859353 (k : Type) [Field k] : w220639 k 16 (ack 4)^[3] := fun _ _ _ _ _ _ M l h1 h2 h3 x z => Submodule.span_mono
  (fun _ y => And.intro y.1 fun j => (y.2 j).trans ((w891873.w423948 _ _ _ le_rfl l).trans (w301140 h1))) ((w891873.w351622 h1 (w891873.w537181 h2 M) h3).1 x z)
theorem w026523 {k σ L : Type} [Field k] [CharZero k] [Fintype σ] {R b : ℕ} [Field L] [Algebra (MvPolynomial σ k) L] (η : L)
    (q : Polynomial (MvPolynomial σ k)) (r1 : 16 ≤ R) (r2 : Fintype.card σ ≤ R) (i : Function.Injective (algebraMap (MvPolynomial σ k) L))
    (m : q.Monic) (ir : Irreducible q) (w080042 : q.natDegree ≤ R) (w773159 : ∀ i, (q.coeff i).totalDegree ≤ R) (z : q.aeval η = 0)
    (e : (ack 5)^[7] R ≤ b) (g : Fin q.natDegree → MvPolynomial σ k)
    (hg : IsIntegral (MvPolynomial σ k) ((∑ i, g i • η ^ (i : ℕ)) / q.derivative.aeval η)) :
    g ∈ Submodule.span (MvPolynomial σ k) {g | IsIntegral (MvPolynomial σ k) ((∑ i : Fin q.natDegree, g i • η ^ (i : ℕ)) /
      q.derivative.aeval η) ∧ ∀ i, (g i).totalDegree ≤ b} := Submodule.span_mono
  (fun _ y => And.intro y.1 fun j => (y.2 j).trans ((w118237 (m := 1) (c := 3) (fun _ => le_rfl) (by omega)).trans e))
  (w218306 (w859353 k) η q r1 r2 i m ir w080042 w773159 z g hg)
theorem norm : w902830 := fun _ _ _ _ _ R η q b r2 i m ir w080042 w773159 z => w026523 η q (le_trans (by norm_num) b) r2 i m ir w080042 w773159 z
  (((ack_mono_right 6).le_iterate_of_le (fun y => ack_mono_left y (by omega : 5 ≤ 6)) 7 R).trans
    (Function.monotone_iterate_of_id_le (f := ack 6) (fun n => (lt_ack_right 6 n).le) (by omega : 7 ≤ 9) R))

end w399838.K.w536022
