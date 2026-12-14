module
public import P.M48385
public import P.M10417

@[expose] public section

noncomputable section

open w563048.V w655421 Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F]

variable (p : ℕ) [Fact p.Prime] [CharP F p] {x : F}

theorem w991780 (hx : w903725 k x) (h : F) :
    x ^ (p - 1) + w093574 k x h ≠ 0 := by
  intro hsum
  have hneg : x ^ (p - 1) = w093574 k x (-h) := by
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_left hsum
  have h1 := w505093 p hx
  rw [hneg, w930913 p hx] at h1
  exact zero_ne_one h1

theorem w179864 (hx : w903725 k x) {f : F} (hf : w093574 k x f = 0) :
    ∃ c : F, f = c ^ p := by
  have hp : p.Prime := Fact.out
  obtain ⟨c, hc, -⟩ := w892709 p hx f
  have hD : ∀ i : ℕ, x * w093574 k x (x ^ i) = (i : F) * x ^ i := by
    intro i
    cases i with
    | zero => simp
    | succ n =>
      rw [Derivation.leibniz_pow, w853243 hx, nsmul_eq_mul, smul_eq_mul, mul_one,
        Nat.add_sub_cancel, pow_succ]
      push_cast
      ring
  have w613992 : ∀ n : ℕ, (n : F) ^ p = n := fun n => by rw [← frobenius_def, map_natCast]
  have hsum : x * w093574 k x f = ∑ i : Fin p, (((i : ℕ) : F) * c i) ^ p * x ^ (i : ℕ) := by
    conv_lhs => rw [hc]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz, w709298 p, smul_zero, add_zero, smul_eq_mul,
      mul_left_comm, hD, mul_pow, w613992]
    ring
  rw [hf, mul_zero] at hsum
  have w579418 : (0 : F) = ∑ i : Fin p, (fun _ : Fin p => (0 : F)) i ^ p * x ^ (i : ℕ) := by
    simp [zero_pow hp.ne_zero]
  have w639332 := (w892709 p hx 0).unique hsum w579418
  have hci : ∀ i : Fin p, (i : ℕ) ≠ 0 → c i = 0 := by
    intro i hi
    have h := congrFun w639332 i
    have w713276 : ((i : ℕ) : F) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff F p]
      exact fun hdvd => hi (Nat.eq_zero_of_dvd_of_lt hdvd i.isLt)
    exact (mul_eq_zero.mp h).resolve_left w713276
  refine ⟨c ⟨0, hp.pos⟩, ?_⟩
  rw [hc, Finset.sum_eq_single ⟨0, hp.pos⟩]
  · simp
  · intro i _ hi
    have hi' : (i : ℕ) ≠ 0 := fun h0 => hi (Fin.ext h0)
    rw [hci i hi', zero_pow hp.ne_zero, zero_mul]
  · intro h0
    exact absurd (Finset.mem_univ _) h0

end w439130.w250134
