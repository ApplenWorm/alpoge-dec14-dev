import P.M35447
import P.M50120

namespace w439130.w902588.w647378.w001147

open w439130.w902588

theorem w932929 {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]
    (hL : w325526) (Q : w877358 k F) (v : Fin 2 → F) (p : Fin 2 → k) {m : ℤ}
    (hreg : ∀ i, Q.v494659 0 (v i)) (w573381 : ∀ i, Q.v494659 m (v i - algebraMap k F (p i)))
    (g : MvPolynomial (Fin 2) k) :
    Q.v494659 m (MvPolynomial.aeval v g - algebraMap k F (MvPolynomial.eval p g)) := by
  induction g using MvPolynomial.induction_on with
  | C c => exact Or.inl (by simp)
  | add g h hg hh =>
    have e : MvPolynomial.aeval v (g + h) - algebraMap k F (MvPolynomial.eval p (g + h)) =
        (MvPolynomial.aeval v g - algebraMap k F (MvPolynomial.eval p g)) +
          (MvPolynomial.aeval v h - algebraMap k F (MvPolynomial.eval p h)) := by
      simp only [map_add]; ring
    rw [e]
    exact hL.w252861 k F Q m _ _ hg hh
  | mul_X g i hg =>
    have e : MvPolynomial.aeval v (g * MvPolynomial.X i) -
        algebraMap k F (MvPolynomial.eval p (g * MvPolynomial.X i)) =
        (MvPolynomial.aeval v g - algebraMap k F (MvPolynomial.eval p g)) * v i +
          algebraMap k F (MvPolynomial.eval p g) * (v i - algebraMap k F (p i)) := by
      simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X]; ring
    rw [e]
    refine hL.w252861 k F Q m _ _ ?_ ?_
    · simpa using Q.w058150 hL.w633397 hg (hreg i)
    · simpa using Q.w058150 hL.w633397 (Q.w133803 hL.w041664 _) (w573381 i)

theorem w849166 {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]
    (hL : w325526) (Q : w877358 k F) (v : Fin 2 → F) (hreg : ∀ i, Q.v494659 0 (v i))
    (g : MvPolynomial (Fin 2) k) : Q.v494659 0 (MvPolynomial.aeval v g) := by
  have h := w932929 hL Q v (fun _ => 0) hreg (fun i => by simpa using hreg i) g
  have e : MvPolynomial.aeval v g = (MvPolynomial.aeval v g -
      algebraMap k F (MvPolynomial.eval (fun _ => 0) g)) +
      algebraMap k F (MvPolynomial.eval (fun _ => 0) g) := by ring
  rw [e]
  exact hL.w252861 k F Q 0 _ _ h (Q.w133803 hL.w041664 _)

noncomputable def w443233 {k : Type} [Field k] (l : Fin 2) (g : MvPolynomial (Fin 2) k) :
    Polynomial (Polynomial k) :=
  MvPolynomial.aeval (fun i => if i = l then Polynomial.X else Polynomial.C Polynomial.X) g

end w439130.w902588.w647378.w001147
