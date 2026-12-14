import P.M21481
import P.M17711
import P.M56745
import P.M44981
import P.M51462
import P.M23324

namespace w403962.w560503
open w439130 w439130.v447140 w439130.v447140.v804606
open w338905 _root_.NumberField Module

theorem w399254 : w937552 :=
  w230480 (w142011 (w148056 w518264))
      (w899092 w900008)

theorem w268253 (r R n : ℕ) (K : Type) [Field K] [NumberField K]
    (L : Fin R → Fin r → K) (T : Finset (FinitePlace K)) (w254510 : InfinitePlace K → Fin r → Fin R)
    (w461042 : FinitePlace K → Fin r → Fin R) (hr : 2 ≤ r) (hF : v249888 L T w254510 w461042) (x : Fin r → K)
    (hx : x ≠ 0)
    (hle : lhs L T w254510 w461042 x ≤ Real.exp (-(r + 1 / ((n : ℝ) + 1)) * finrank ℚ K * v818239 x))
    (hlt : w311950 r R (finrank ℚ K) n * (1 + w224273 L + Real.log |(discr K : ℝ)| +
        ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) < v818239 x) :
    ∃ y : Fin r → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ v818239 y ≤ 4 ^ r * (r + 1) ^ 2 * (1 + w224273 L) := by
  have hd : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  obtain ⟨y, hy0, hy, hh⟩ := w399254 r R _ n hr K rfl L T w254510 w461042 hF x hx
    (by
      rw [Real.rpow_def_of_pos (w164605.2.2.1 K r x hx).1]
      refine hle.trans (le_of_eq (congrArg Real.exp ?_))
      rw [v818239]
      field_simp)
    (by
      rw [v674267, w285502, Real.log_prod fun v _ => Nat.cast_ne_zero.2
        (Ideal.absNorm_eq_zero_iff.not.2 v.maximalIdeal.ne_bot)]
      exact hlt)
  exact ⟨y, hy0, hy, by simpa using hh⟩

end w403962.w560503
