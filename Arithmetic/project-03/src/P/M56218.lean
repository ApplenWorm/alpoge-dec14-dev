module
public import P.M36473

@[expose] public section

noncomputable section

open w563048.V IntermediateField
open scoped WithZero

namespace w655421

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F]

private theorem w696981 {x : ℤᵐ⁰} (hx : x < 1) : x ≤ WithZero.exp (-1) := by
  rcases eq_or_ne x 0 with rfl | h0
  · exact zero_le
  · rw [← WithZero.exp_log h0] at hx ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hx
    exact WithZero.exp_le_exp.2 (by omega)

private theorem w271880 (P : v921748 k F) {g f : F}
    (hg : P.1 g ≤ WithZero.exp 1) (hf : P.1 (f - P.u) = WithZero.exp (-2)) :
    P.1 (g - algebraMap k F (P.ev (g * P.u)) * (w093574 k P.u f / f)) ≤ 1 := by
  have hu0 : P.u ≠ 0 := P.w622521.2.2
  have hu : P.1 P.u = WithZero.exp (-1) := P.w622521.1
  set r := f - P.u with hr
  have hr0 : r ≠ 0 := fun e => by
    rw [e, map_zero] at hf
    exact WithZero.exp_ne_zero hf.symm
  have w226291 : P.v121985 r = 2 := by
    rw [v921748.v121985, hf, WithZero.log_exp]
    norm_num
  have hfu : f = P.u + r := by
    rw [hr]
    ring
  have hfv : P.1 f = WithZero.exp (-1) := by
    rw [hfu, P.1.map_add_eq_of_lt_left (by rw [hf, hu]; exact WithZero.exp_lt_exp.2 (by norm_num)),
      hu]
  have w029106 : f ≠ 0 := fun e => by
    rw [e, map_zero] at hfv
    exact WithZero.exp_ne_zero hfv.symm
  set s := w093574 k P.u r with w333378
  have hs : P.1 s ≤ WithZero.exp (-1) := by
    have := w852390 P hr0
    rw [w226291] at this
    exact this.trans (WithZero.exp_le_exp.2 (by norm_num))
  have w641150 : w093574 k P.u f = 1 + s := by
    rw [hfu, map_add, w853243 (w847504 P)]
  set A := algebraMap k F (P.ev (g * P.u)) with hA
  have key : g - A * (w093574 k P.u f / f) =
      (g * P.u - A) / P.u + A * (r - P.u * s) / (P.u * f) := by
    rw [w641150]
    field_simp
    rw [hfu]
    ring
  have hgu : P.1 (g * P.u) ≤ 1 := by
    rw [map_mul, hu]
    calc P.1 g * WithZero.exp (-1) ≤ WithZero.exp 1 * WithZero.exp (-1) := by gcongr
      _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
  rw [key]
  refine P.1.map_add_le ?_ ?_
  · have h1 := w696981 (P.w350113 hgu)
    rw [map_div₀, hu, div_eq_mul_inv, ← WithZero.exp_neg]
    calc P.1 (g * P.u - A) * WithZero.exp (-(-1)) ≤ WithZero.exp (-1) * WithZero.exp (-(-1)) :=
          by gcongr
      _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
  · have h2 : P.1 (r - P.u * s) ≤ WithZero.exp (-2) := by
      refine P.1.map_sub_le hf.le ?_
      rw [map_mul, hu]
      have hus : WithZero.exp (-1) * P.1 s ≤ WithZero.exp (-1) * WithZero.exp (-1) := by gcongr
      calc WithZero.exp (-1) * P.1 s ≤ WithZero.exp (-1) * WithZero.exp (-1) := hus
        _ = WithZero.exp (-2) := by rw [← WithZero.exp_add]; norm_num
    rw [map_div₀, map_mul, map_mul, hu, hfv, ← WithZero.exp_add, div_eq_mul_inv,
      ← WithZero.exp_neg]
    calc P.1 A * P.1 (r - P.u * s) * WithZero.exp (-(-1 + -1)) ≤
          1 * WithZero.exp (-2) * WithZero.exp (-(-1 + -1)) :=
          by gcongr; exact w425345 P _
      _ = 1 := by rw [one_mul, ← WithZero.exp_add]; norm_num

private theorem w475611 (P : v921748 k F) (a : k) {f : F} (hf : P.1 f = 1) :
    P.1 (algebraMap k F a * (w093574 k P.u f / f)) ≤ 1 := by
  rw [map_mul, map_div₀, hf, div_one]
  exact mul_le_one' (w425345 P a) (w182509 P hf.le)
theorem w298534 {w : F} (hw : w903725 k w) (S : Finset (v921748 k F)) {h : F}
    (hh : ∀ Q ∈ S, Q.1 (h * w093574 k Q.u w) ≤ WithZero.exp 1) :
    ∃ (f : v921748 k F → F) (a : v921748 k F → k), (∀ Q ∈ S, f Q ≠ 0) ∧ ∀ P ∈ S,
      P.1 ((h - ∑ Q ∈ S, algebraMap k F (a Q) * (w093574 k w (f Q) / f Q)) * w093574 k P.u w) ≤ 1 := by
  classical
  have w290617 : ∀ Q : v921748 k F, ∃ f : F, (Q ∈ S → Q.1 (f - Q.u) = WithZero.exp (-2)) ∧
      ∀ P ∈ S, P ≠ Q → P.1 (f - 1) = WithZero.exp (-1) := fun Q => by
    obtain ⟨f, hf⟩ := approx S (fun P => if P = Q then Q.u else 1)
      (fun P => if P = Q then -2 else -1)
    exact ⟨f, fun hQ => by simpa using hf Q hQ, fun P hP hPQ => by simpa [hPQ] using hf P hP⟩
  choose f w606310 hfP using w290617
  have w261930 : ∀ Q, ∀ P ∈ S, P ≠ Q → P.1 (f Q) = 1 := fun Q P hP hPQ => by
    have w573381 := hfP Q P hP hPQ
    have hsplit : f Q = 1 + (f Q - 1) := by ring
    have hlt : P.1 (f Q - 1) < P.1 1 := by
      rw [w573381, map_one]
      exact WithZero.exp_lt_exp.2 (by norm_num)
    rw [hsplit, P.1.map_add_eq_of_lt_left hlt, map_one]
  have ne_zero : ∀ Q ∈ S, f Q ≠ 0 := fun Q hQ e => by
    have w573381 := w606310 Q hQ
    rw [e, zero_sub, Valuation.map_neg, Q.w622521.1] at w573381
    have := congrArg WithZero.log w573381
    simp at this
  refine ⟨f, fun Q => Q.ev (h * w093574 k Q.u w * Q.u), ne_zero, fun P hP => ?_⟩
  have w220495 : ∀ Q, algebraMap k F (Q.ev (h * w093574 k Q.u w * Q.u)) * (w093574 k w (f Q) / f Q) *
      w093574 k P.u w = algebraMap k F (Q.ev (h * w093574 k Q.u w * Q.u)) *
        (w093574 k P.u (f Q) / f Q) := fun Q => by
    rw [w534764 (w847504 P) hw (f Q)]
    ring
  rw [sub_mul, Finset.sum_mul, Finset.sum_congr rfl fun Q _ => w220495 Q,
    ← Finset.add_sum_erase S _ hP, ← sub_sub]
  refine P.1.map_sub_le (w271880 P (hh P hP) (w606310 P hP))
    (P.1.map_sum_le fun Q hQ => w475611 P _
      (w261930 Q P hP (Finset.ne_of_mem_erase hQ).symm))

end w655421
