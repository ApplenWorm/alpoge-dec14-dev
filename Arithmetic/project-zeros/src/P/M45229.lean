module
public import P.M69642
public import P.M50779
public import P.M39231

@[expose] public section

open scoped ENNReal BigOperators
noncomputable section

namespace w920300.w403676.w593334

open w357961 w357961.w904492

theorem w101176 {A : v746865} (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
    {X Y Z : A.M.Sub ι} (hXY : X ≤ Y) (w079372 : Y ≤ Z) :
    (A.pl ℓ).T.rel ((A.w199037 ℓ Z).map t) ((A.w199037 ℓ X).map t) =
      (A.pl ℓ).T.rel ((A.w199037 ℓ Z).map t) ((A.w199037 ℓ Y).map t) +
        (A.pl ℓ).T.rel ((A.w199037 ℓ Y).map t) ((A.w199037 ℓ X).map t) := by
  have hb01 := (A.w199037 ℓ).monotone w079372
  have w353666 := (A.w199037 ℓ).monotone hXY
  have hsplit := w924590.w911570 (A.pl ℓ).T.tow924590
    (v747052.Sub.v146988 t (w353666.trans hb01)) ((A.w199037 ℓ Y).map t)
  rw [sup_eq_left.2 (v747052.Sub.v146988 _ hb01), sup_eq_right.2 (v747052.Sub.v146988 _ w353666),
    inf_eq_right.2 (v747052.Sub.v146988 _ hb01), inf_eq_left.2 (v747052.Sub.v146988 _ w353666)] at hsplit
  exact hsplit

theorem w689070 {A : v746865} {k : ℕ} (E : v746865.w494126 A k) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : E.w932892 (v385319 p)) (ℓ : Nat.Primes) (d : ℕ) (v : Fin k) (m : Multiset (Fin k)) (r : ℕ) :
    w883580.w111032 E.tov999155 (d + 1) m (d + 1) ≤
        w883580.w111032 E.tov999155 (d + 1) (m + Multiset.replicate r v) (d + 1) ∧
      ENNReal.ofReal (padicValInt ℓ (E.u v p) *
          (w322504.w553964 (w883580.w111032 E.tov999155 (d + 1) (m + Multiset.replicate r v) (d + 1)) -
            w322504.w553964 (w883580.w111032 E.tov999155 (d + 1) m (d + 1)))) ≤
        (A.pl ℓ).T.rel ((A.w199037 ℓ (w883580.w111032 E.tov999155 (d + 1) (m + Multiset.replicate r v) (d + 1))).map
            (w781849 p (d + 1)))
          ((A.w199037 ℓ (w883580.w111032 E.tov999155 (d + 1) m (d + 1))).map (w781849 p (d + 1))) := by
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨hle, hrel⟩ := ih
    have hcons : m + Multiset.replicate (r + 1) v = v ::ₘ (m + Multiset.replicate r v) := by
      rw [Multiset.replicate_succ, Multiset.add_cons]
    rw [hcons]
    have w254759 : w883580.w111032 E.tov999155 (d + 1) (m + Multiset.replicate r v) (d + 1) ≤
        w883580.w111032 E.tov999155 (d + 1) (v ::ₘ (m + Multiset.replicate r v)) (d + 1) :=
      w883580.w294547 E.tov999155 (by omega) v
    refine ⟨hle.trans w254759, ?_⟩
    have w424931 := w883580.w653189 E hp hoff ℓ d v (m + Multiset.replicate r v)
    rw [w101176 ℓ (w781849 p (d + 1)) hle w254759]
    have e1 : (padicValInt ℓ (E.u v p) : ℝ) *
        (w322504.w553964 (w883580.w111032 E.tov999155 (d + 1) (v ::ₘ (m + Multiset.replicate r v)) (d + 1)) -
          w322504.w553964 (w883580.w111032 E.tov999155 (d + 1) m (d + 1))) =
        padicValInt ℓ (E.u v p) *
          (w322504.w553964 (w883580.w111032 E.tov999155 (d + 1) (v ::ₘ (m + Multiset.replicate r v)) (d + 1)) -
            w322504.w553964 (w883580.w111032 E.tov999155 (d + 1) (m + Multiset.replicate r v) (d + 1))) +
        padicValInt ℓ (E.u v p) *
          (w322504.w553964 (w883580.w111032 E.tov999155 (d + 1) (m + Multiset.replicate r v) (d + 1)) -
            w322504.w553964 (w883580.w111032 E.tov999155 (d + 1) m (d + 1))) := by ring
    rw [e1]
    exact ENNReal.ofReal_add_le.trans (add_le_add w424931 hrel)

end w920300.w403676.w593334
