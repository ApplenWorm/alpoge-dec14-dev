module

public import P.M10332

@[expose] public section

namespace w387988

open WeierstrassCurve

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} {W : WeierstrassCurve K}

open Classical in
private lemma w479047 (P : W.toAffine.Point) :
    w824528 v W (-P) = w824528 v W P := by
  simp only [w824528, Affine.Point.xRep_neg]

private lemma w216444 (hW : w689465 v W) {P : W.toAffine.Point}
    (hP : 1 ≤ v (P.xRep 0)) : w824528 v W P = 1 := by
  have hr : √(v W.b₈) ≤ 1 := Real.sqrt_le_one.mpr hW.2.2.2.1.le
  rw [w824528, min_eq_right hP, max_eq_left hr]

open Classical in
private lemma w965729 {P Q : W.toAffine.Point} (h : w879016 v W P Q) :
    w879016 v W Q P := by
  unfold w879016 at h ⊢
  rw [add_comm, ← neg_sub, w479047, min_comm, max_comm (w824528 v W Q), mul_comm]
  exact h

open Classical in
private lemma w877211 (w294828 : w488583) (w573381 : IsNonarchimedean v)
    (hW : w689465 v W) {Q R : W.toAffine.Point} (hQ : 1 ≤ v (Q.xRep 0))
    (hR : w824528 v W (Q + R) = 1 ∨ w824528 v W (Q - R) = 1) : 1 ≤ v (R.xRep 0) := by
  by_contra! hlt
  have w451795 := w294828 K v W w573381 hW Q R hQ hlt
  have w146387 := w216444 hW hQ
  obtain ⟨-, -, -, w960011, w909395⟩ := hW
  have hβ : 0 < v W.b₈ := v.pos w909395
  have hr0 : 0 < √(v W.b₈) := Real.sqrt_pos.2 hβ
  have hr1 : √(v W.b₈) < 1 := (Real.sqrt_lt' one_pos).2 (by rwa [one_pow])
  have w227885 : √(v W.b₈) ^ 2 = v W.b₈ := Real.sq_sqrt hβ.le
  have hτ1 : w824528 v W R < 1 := max_lt ((min_le_left _ _).trans_lt hlt) hr1
  have w065057 : √(v W.b₈) ≤ w824528 v W R := le_max_right _ _
  have w551961 : 0 < w824528 v W R := hr0.trans_le w065057
  unfold w879016 at w451795
  rw [w146387, one_mul, min_eq_right hτ1.le, max_eq_left hτ1.le, div_one] at w451795
  have hmax : max (w824528 v W R) (v W.b₈ / w824528 v W R) < 1 :=
    max_lt hτ1 (by rw [div_lt_one w551961]; nlinarith)
  have key : ∀ z ∈ ({w824528 v W (Q + R), w824528 v W (Q - R)} : Multiset ℝ),
      z < 1 := by
    rw [w451795]
    intro z hz
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  rcases hR with h | h
  · exact (key _ (by simp)).ne h
  · exact (key _ (by simp)).ne h

theorem w746689 : w493076 := by
  classical
  intro w294828 w904036 hinner K _ v W w573381 hW P Q s t hs ht
  subst hs ht
  change w879016 v W P Q
  rcases le_or_gt 1 (v (P.xRep 0)) with hP | hP <;>
    rcases le_or_gt 1 (v (Q.xRep 0)) with hQ | hQ
  · have hsum : 1 ≤ v ((P + Q).xRep 0) := by
      refine w877211 w294828 w573381 hW hQ (.inr ?_)
      rw [show Q - (P + Q) = -P by abel, w479047, w216444 hW hP]
    have hdiff : 1 ≤ v ((P - Q).xRep 0) := by
      refine w877211 w294828 w573381 hW hQ (.inl ?_)
      rw [show Q + (P - Q) = P by abel, w216444 hW hP]
    unfold w879016
    rw [w216444 hW hP, w216444 hW hQ, w216444 hW hsum,
      w216444 hW hdiff]
    simp [hW.2.2.2.1.le]
  · exact w294828 K v W w573381 hW P Q hP hQ
  · exact w965729 (w294828 K v W w573381 hW Q P hQ hP)
  · rcases le_or_gt (v (Q.xRep 0)) √(v W.b₈) with w669174 | w669174
    · exact w904036 K v W w573381 hW P Q hP w669174
    rcases le_or_gt (v (P.xRep 0)) √(v W.b₈) with w895930 | w895930
    · exact w965729 (w904036 K v W w573381 hW Q P hQ w895930)
    rcases le_total (v (Q.xRep 0)) (v (P.xRep 0)) with h | h
    · exact hinner K v W w573381 hW P Q w669174 h hP
    · exact w965729 (hinner K v W w573381 hW Q P w895930 h hQ)

end w387988
