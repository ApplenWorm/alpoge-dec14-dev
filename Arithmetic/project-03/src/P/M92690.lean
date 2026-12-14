import P.M03846
import P.M12838
import P.M09985
import P.M35897
import P.M06321
import P.M84528
import P.M46960
import P.M67976
import P.M04335
import P.M02883
import P.M18308

namespace w439130.w002636
open w439130.V.w618655 w439130.V.w214750 w387988 w387988.w897473 w387988.w233111

structure w624524 (A B C : ℕ → ℕ) : Prop where
  w344131 : Integral.w089154 A
  degree : w101778 B
  w284285 : w174758 B
  w314168 : Integral.w145467 C
  line : w295499.w911438 (C 0)
  w225906 : w295499.w457166 (C 0)
  w447769 : w623502.w707277 (C 0)

theorem w026272 {G A B C : ℕ → ℕ} (h : w767388 G) (frames : w291154 G G) (hA : v383889 1 (w126701^[1] G) A)
    (hB : v383889 5 (w126701^[1] G) B) (hC : v383889 (0 + 1) (w126701^[6] G) C) : w624524 A B C := by
  have integral : Integral.w602133 := Integral.w194246 w493202
    (w830669 w165410 v394382) (w836144 v394382) v394382
  have up : ∀ i k n, k + i ≤ n → v383889 k (w126701^[i] G) (w126701^[n] G) := fun i k n hn => ⟨h.w812168 i, fun b => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [← Function.iterate_add_apply]
    exact h.w375972 (k + i) j b⟩
  have first : ∀ n, 1 ≤ n → w607234 (w126701^[n] G) := fun n hn =>
    (w837130 (by simpa only [Function.iterate_zero_apply] using up 0 1 n hn)).2 frames
  have c₆ := (w897473.w671944 _ _ (up 1 5 6 le_rfl)).2 (first 1 le_rfl)
  have c := (w897473.w671944 _ _ hB).2 (first 1 le_rfl)
  have f₆ := first 6 (by norm_num)
  have d := w623502.w948531 _ _ hC f₆ c₆.1 c₆.2
  exact ⟨(integral _ _ hA).2.1 (first 1 le_rfl), c.1, c.2, (integral _ _ hC).2.2 c₆.2, d.1, d.2,
    w623502.w915407 hC.lift f₆ c₆.1 c₆.2⟩

theorem w852761 : w624524 (fun g => ack 7 (g + 5)) (fun g => ack 11 (g + 5)) fun g => ack 12 (g + 5) :=
  w026272 w991991 V.w121505.w293031.1 (w540511 w991991 w902838 1 1 rfl)
    (w540511 w991991 w902838 5 1 rfl) (w540511 w991991 w902838 (0 + 1) 6 rfl)

theorem w540378 : w101778 fun g => ack 11 (g + 5) := w852761.degree

theorem w366164 : w174758 fun g => ack 11 (g + 5) := w852761.w284285

theorem w794164 : Integral.w089154 fun g => ack 7 (g + 5) := w852761.w344131

theorem w409718 : Integral.w145467 fun g => ack 12 (g + 5) := w852761.w314168

theorem w553735 : w295499.w911438 (ack 12 5) := by
  have h := w852761.line
  beta_reduce at h
  rwa [Nat.zero_add] at h

theorem w469345 : w295499.w457166 (ack 12 5) := by
  have h := w852761.w225906
  beta_reduce at h
  rwa [Nat.zero_add] at h

theorem w208326 : w623502.w707277 (ack 12 5) := by
  have h := w852761.w447769
  beta_reduce at h
  rwa [Nat.zero_add] at h

end w439130.w002636
