import P.M51103
import P.M84528
import P.M67976

namespace w439130.w839823
open w439130.V.w618655 w439130.V.w214750 w387988 w387988.w897473 w387988.w233111 Polynomial

def w451595 (g : ℕ) : ℕ := ack 18 (g + 5)

def w565234 : ℕ → ℕ := w126701^[16] fun b => ack (4 * b + 21) (b + 5)

theorem w992591 : w451595 = fun g => ack 18 (g + 5) := Eq.refl w451595

theorem w653496 : w565234 = w126701^[16] fun b => ack (4 * b + 21) (b + 5) := Eq.refl w565234

theorem w284731 : Computable w451595 := w506851.w958975 w992591

theorem w780474 {α : Type} (f : α → α) {x y z : α} (hz : z = f^[16] x) (hy : y = f^[9] x) : z = f^[7] y := by
  subst hz hy
  rfl

theorem w749144 {G B : ℕ → ℕ} (hB : B = w126701^[7] G) (h : Computable G) : Computable B := by
  subst hB
  generalize 7 = i
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact w109543 _ ih

theorem w438144 : w565234 = w126701^[7] w704379 :=
  w780474 w126701 w653496 w506851.w251423

theorem w059699 : Computable w565234 :=
  w749144 w438144 (w330367 w109543)

theorem w806237 : v383889 5 w593288 w451595 :=
  w506851.w067410 w992591 (by norm_num)

theorem w856445 {G B : ℕ → ℕ} (h : v383889 5 G B) (fibre : w054166 G) : w669514 B :=
  (w897473.w671944 _ _ h).1 fibre

theorem w915614 : w669514 w451595 := w856445 w806237 w536695

structure w594805 (B : ℕ → ℕ) : Prop where
  degree : w101778 B
  w284285 : w174758 B
  w314168 : Integral.w145467 B
  line : w295499.w911438 (B 0)
  w225906 : w295499.w457166 (B 0)
  w447769 : w623502.w707277 (B 0)

theorem w948147 {G B : ℕ → ℕ} (hB : B = w126701^[7] G) (h : w767388 G) (all : w236774 G) : w594805 B := by
  subst hB
  have frames := all.1
  have up : ∀ i k n, k + i ≤ n → v383889 k (w126701^[i] G) (w126701^[n] G) := fun i k n hn => ⟨h.w812168 i, fun b => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [← Function.iterate_add_apply]
    exact h.w375972 (k + i) j b⟩
  have first : ∀ n, 1 ≤ n → w607234 (w126701^[n] G) := fun n hn =>
    (w837130 (by simpa only [Function.iterate_zero_apply] using up 0 1 n hn)).2 frames
  have c₆ := (w897473.w671944 _ _ (up 1 5 6 le_rfl)).2 (first 1 le_rfl)
  have w114470 := (w897473.w671944 _ _ (up 1 5 7 (by norm_num))).2 (first 1 le_rfl)
  have f₆ := first 6 (by norm_num)
  have w800839 := w623502.w948531 _ _ (up 6 1 7 le_rfl) f₆ c₆.1 c₆.2
  exact ⟨w114470.1, w114470.2, (w506851.w671944 _ _ (up 6 1 7 le_rfl)).2.2 c₆.2, w800839.1, w800839.2,
    w623502.w915407 (up 6 (0 + 1) 7 le_rfl).lift f₆ c₆.1 c₆.2⟩

theorem w771921 : w594805 w565234 :=
  w948147 w438144 w506851.w599518 w373215.w904223

theorem w540378 : w101778 w565234 := w771921.degree

theorem w366164 : w174758 w565234 := w771921.w284285

theorem w409718 : Integral.w145467 w565234 := w771921.w314168

theorem w553735 : w295499.w911438 (w565234 0) := w771921.line

theorem w469345 : w295499.w457166 (w565234 0) := w771921.w225906

theorem w208326 : w623502.w707277 (w565234 0) := w771921.w447769

theorem w298847 : w500844 := w506851.w840855.1

theorem w787139 : w283900 := w506851.w840855.2

theorem w468282 (F : Type) [Field F] [CharZero F] {c : F} (hc : c ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (t y : K), w030724 F K ∧ 2 ≤ w236986 F K ∧
      w887255 (C (C 1) * X ^ 4 - C (X ^ 4 - C c)) t y := by
  have h : Integral.w285537 4 (X ^ 4 - C c : F[X]) :=
    ⟨(separable_X_pow_sub_C c (by norm_num) hc).squarefree, Or.inl natDegree_X_pow_sub_C⟩
  obtain ⟨K, _, _, t, y, -, hK, hm, -⟩ := Integral.w189878 F 4 (X ^ 4 - C c) 1 (by norm_num) one_ne_zero h.1
    (by rw [natDegree_X_pow_sub_C]; norm_num)
  exact ⟨K, _, _, t, y, hK, Integral.w408373 (w830669 w165410 v394382) (w836144 v394382)
    v394382 F K 4 _ 1 t y le_rfl one_ne_zero h hK hm, hm⟩

end w439130.w839823
