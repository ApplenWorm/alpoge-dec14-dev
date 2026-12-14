import P.M30414

noncomputable section

namespace w439130.w893729.Val.w610029

open Module w902588 IntermediateField Polynomial
open scoped Classical

theorem w921950 {k L : Type} [Field k] [Field L] [Algebra k L] [w030724 k L] (hC : w325526)
    (P : w877358 k L) {t : L} {c : k} (ht : P.v494659 1 (t - algebraMap k L c)) (p : k[X]) :
    P.val (aeval t p) = p.eval c := by
  have w846707 : P.v494659 0 t := by
    have h2 : t = (t - algebraMap k L c) + algebraMap k L c := by ring
    rw [h2]
    exact hC.w252861 k L P 0 _ _ (P.w826404 (by norm_num) ht) (P.w133803 hC.w041664 c)
  have hq : ∀ q : k[X], P.v494659 0 (aeval t q) := by
    intro q
    induction q using Polynomial.induction_on with
    | C a => simpa using P.w133803 hC.w041664 a
    | add p q hp hq => simpa using hC.w252861 k L P 0 _ _ hp hq
    | monomial n a h =>
      have := P.w058150 hC.w633397 h w846707
      simpa [pow_succ, mul_assoc] using this
  apply P.v994837 hC.w633397 hC.w252861 hC.w041664 hC.w701526
  have hp : p = C (p.eval c) + (X - C c) * (p /ₘ (X - C c)) := by
    conv_lhs => rw [← modByMonic_add_div p (X - C c), modByMonic_X_sub_C_eq_C_eval]
  have he : aeval t p - algebraMap k L (p.eval c) =
      (t - algebraMap k L c) * aeval t (p /ₘ (X - C c)) := by
    conv_lhs => rw [hp]
    simp
  rw [he]
  simpa using P.w058150 hC.w633397 ht (hq _)

end w439130.w893729.Val.w610029
