module
public import P.M74803

@[expose] public section

namespace w387988

open scoped Polynomial

variable {L : Type} [Field L]

private lemma w724120 {Q : L[X]} (hQ : Q ≠ 0) : algebraMap L[X] (RatFunc L) Q ≠ 0 := by
  intro h
  apply hQ
  apply RatFunc.algebraMap_injective L
  rw [h, map_zero]

private lemma w021980 (r : RatFunc L) :
    r * algebraMap L[X] (RatFunc L) r.denom = algebraMap L[X] (RatFunc L) r.num := by
  have h := RatFunc.num_div_denom r
  rw [div_eq_iff (w724120 r.denom_ne_zero)] at h
  exact h.symm

theorem w292121 (P Q : L[X]) (hQ : Q ≠ 0) :
    w719564 (algebraMap L[X] (RatFunc L) P / algebraMap L[X] (RatFunc L) Q) =
      (algebraMap L[X] (RatFunc L) (Polynomial.derivative P) * algebraMap L[X] (RatFunc L) Q -
          algebraMap L[X] (RatFunc L) P *
            algebraMap L[X] (RatFunc L) (Polynomial.derivative Q)) /
        algebraMap L[X] (RatFunc L) Q ^ 2 := by
  obtain ⟨r, hr⟩ : ∃ r : RatFunc L,
      r = algebraMap L[X] (RatFunc L) P / algebraMap L[X] (RatFunc L) Q := ⟨_, rfl⟩
  rw [← hr]
  have hQ' := w724120 hQ
  have hd' := w724120 r.denom_ne_zero
  have hm := w021980 r
  have hq : r * algebraMap L[X] (RatFunc L) Q = algebraMap L[X] (RatFunc L) P := by
    rw [hr, div_mul_cancel₀ _ hQ']
  have key : P * r.denom = r.num * Q := by
    apply RatFunc.algebraMap_injective L
    simp only [map_mul]
    linear_combination (-algebraMap L[X] (RatFunc L) r.denom) * hq +
      algebraMap L[X] (RatFunc L) Q * hm
  have w415429 : Polynomial.derivative P * r.denom + P * Polynomial.derivative r.denom =
      Polynomial.derivative r.num * Q + r.num * Polynomial.derivative Q := by
    have := congrArg Polynomial.derivative key
    simpa only [Polynomial.derivative_mul] using this
  have e1 := congrArg (algebraMap L[X] (RatFunc L)) key
  have e2 := congrArg (algebraMap L[X] (RatFunc L)) w415429
  simp only [map_mul, map_add] at e1 e2
  unfold w719564
  rw [div_eq_div_iff (pow_ne_zero 2 hd') (pow_ne_zero 2 hQ')]
  linear_combination (-(algebraMap L[X] (RatFunc L) r.denom * algebraMap L[X] (RatFunc L) Q)) * e2 +
    (algebraMap L[X] (RatFunc L) (Polynomial.derivative r.denom) * algebraMap L[X] (RatFunc L) Q +
      algebraMap L[X] (RatFunc L) r.denom *
        algebraMap L[X] (RatFunc L) (Polynomial.derivative Q)) * e1

theorem w333956 {r : RatFunc L} {P Q : L[X]} (hQ : Q ≠ 0)
    (h : r = algebraMap L[X] (RatFunc L) P / algebraMap L[X] (RatFunc L) Q) :
    w719564 r =
      (algebraMap L[X] (RatFunc L) (Polynomial.derivative P) * algebraMap L[X] (RatFunc L) Q -
          algebraMap L[X] (RatFunc L) P *
            algebraMap L[X] (RatFunc L) (Polynomial.derivative Q)) /
        algebraMap L[X] (RatFunc L) Q ^ 2 := by
  rw [h]
  exact w292121 P Q hQ

theorem w849158 (P : L[X]) :
    w719564 (algebraMap L[X] (RatFunc L) P) =
      algebraMap L[X] (RatFunc L) (Polynomial.derivative P) := by
  rw [w333956 (P := P) (Q := 1) one_ne_zero (by rw [map_one, div_one])]
  simp

theorem w176330 (c : L) : w719564 (RatFunc.C c) = 0 := by
  rw [← RatFunc.algebraMap_C, w849158]
  simp

theorem w796087 : w719564 (RatFunc.X : RatFunc L) = 1 := by
  rw [← RatFunc.algebraMap_X, w849158]
  simp

theorem w745635 : w719564 (0 : RatFunc L) = 0 := by
  have h := w849158 (0 : L[X])
  simpa using h

theorem w305591 (c : L) :
    w719564 (algebraMap L (RatFunc L) c) = 0 := by
  rw [IsScalarTower.algebraMap_apply L L[X] (RatFunc L) c, w849158]
  simp

private lemma w483623 (r : RatFunc L) :
    r = algebraMap L[X] (RatFunc L) r.num / algebraMap L[X] (RatFunc L) r.denom :=
  (RatFunc.num_div_denom r).symm

theorem w499109 (r s : RatFunc L) :
    w719564 (r + s) = w719564 r + w719564 s := by
  have h1 := r.denom_ne_zero
  have h2 := s.denom_ne_zero
  have a1 := w724120 h1
  have a2 := w724120 h2
  have hr := w021980 r
  have hs := w021980 s
  rw [w333956 h1 (w483623 r), w333956 h2 (w483623 s),
    w333956 (P := r.num * s.denom + s.num * r.denom) (mul_ne_zero h1 h2) (by
      rw [eq_div_iff (w724120 (mul_ne_zero h1 h2))]
      simp only [map_mul, map_add]
      linear_combination algebraMap L[X] (RatFunc L) s.denom * hr +
        algebraMap L[X] (RatFunc L) r.denom * hs)]
  simp only [Polynomial.derivative_mul, map_add, map_mul]
  field_simp
  ring

theorem w529972 (r s : RatFunc L) :
    w719564 (r * s) = w719564 r * s + r * w719564 s := by
  have h1 := r.denom_ne_zero
  have h2 := s.denom_ne_zero
  have a1 := w724120 h1
  have a2 := w724120 h2
  have hr := w021980 r
  have hs := w021980 s
  have w485201 := w483623 r
  have w410163 := w483623 s
  rw [w333956 h1 w485201, w333956 h2 w410163,
    w333956 (P := r.num * s.num) (mul_ne_zero h1 h2) (by
      rw [eq_div_iff (w724120 (mul_ne_zero h1 h2))]
      simp only [map_mul]
      linear_combination (s * algebraMap L[X] (RatFunc L) s.denom) * hr +
        algebraMap L[X] (RatFunc L) r.num * hs)]
  simp only [Polynomial.derivative_mul, map_add, map_mul]
  clear w485201 w410163
  set a := algebraMap L[X] (RatFunc L) r.num
  set b := algebraMap L[X] (RatFunc L) r.denom
  set c := algebraMap L[X] (RatFunc L) s.num
  set d := algebraMap L[X] (RatFunc L) s.denom
  set a' := algebraMap L[X] (RatFunc L) (Polynomial.derivative r.num)
  set b' := algebraMap L[X] (RatFunc L) (Polynomial.derivative r.denom)
  set c' := algebraMap L[X] (RatFunc L) (Polynomial.derivative s.num)
  set d' := algebraMap L[X] (RatFunc L) (Polynomial.derivative s.denom)
  clear_value a b c d a' b' c' d'
  rw [show r = a / b by rw [eq_div_iff a1]; exact hr,
    show s = c / d by rw [eq_div_iff a2]; exact hs]
  field_simp
  ring

theorem w618300 (c : L) (r : RatFunc L) :
    w719564 (RatFunc.C c * r) = RatFunc.C c * w719564 r := by
  rw [w529972, w176330, zero_mul, zero_add]

theorem w777018 (r : RatFunc L) : w719564 (-r) = -w719564 r := by
  have h := w499109 r (-r)
  rw [add_neg_cancel, w745635] at h
  linear_combination -h

theorem w350327 (r s : RatFunc L) :
    w719564 (r - s) = w719564 r - w719564 s := by
  rw [sub_eq_add_neg, w499109, w777018, ← sub_eq_add_neg]

theorem w001281 {ι : Type} (s : Finset ι) (f : ι → RatFunc L) :
    w719564 (∑ i ∈ s, f i) = ∑ i ∈ s, w719564 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, w745635]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, w499109, ih]

theorem w486848 (r : RatFunc L) (n : ℕ) :
    w719564 (r ^ n) = n * r ^ (n - 1) * w719564 r := by
  induction n with
  | zero =>
    rw [pow_zero, ← map_one (algebraMap L[X] (RatFunc L)), w849158]
    simp
  | succ n ih =>
    rw [pow_succ, w529972, ih]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
      ring

theorem w132228 (I : RatFunc L) (P : L[X]) :
    w719564 (Polynomial.aeval I P) =
      Polynomial.aeval I (Polynomial.derivative P) * w719564 I := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, w499109, hP, hQ, Polynomial.derivative_add, map_add,
      add_mul]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial,
      w529972, w486848, w305591]
    simp only [map_mul, map_natCast]
    ring

theorem w264580 (r s : RatFunc L) (hs : s ≠ 0) :
    w719564 (r / s) = (w719564 r * s - r * w719564 s) / s ^ 2 := by
  have h := w529972 (r / s) s
  have hc : r / s * s = r := div_mul_cancel₀ r hs
  rw [hc] at h
  rw [eq_div_iff (pow_ne_zero 2 hs)]
  linear_combination (-s) * h - w719564 s * hc

end w387988
