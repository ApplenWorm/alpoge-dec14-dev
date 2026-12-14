module
public import P.M32131
public import P.M20980

@[expose] public section

noncomputable section

namespace w439130.w250134
open w439130.V.w618655 NumberField Polynomial w563048.V w655421
open scoped Polynomial.Bivariate

namespace w194980

variable {g d c : ℕ} {X : w194980 g d} {J : ℝ} {e : Fin (w738265 g d) → X.K}
  {la : Fin 3 → Fin (w738265 g d) → Fin (c + 1)} {E : X.F[X][Y]} {G : ℕ → ℕ} {i b : ℕ}

private theorem w582305 (hG : w767388 G) (hgb : g ≤ G^[i] b) (hd : d ≤ G^[i] b) :
    w738265 g d ≤ G^[i + 4] b := by
  have h₁ : d + 1 ≤ G^[i + 3] b := hG.up (hG.v749740 hd) (by omega)
  have h₇ : 7 * (g - 1) ≤ G^[i + 3] b :=
    hG.v904578 (hG.v764192 (i := i) (by norm_num)) (hG.v796781 (hG.up hgb (by omega)))
  show (d + 1) * (7 * (g - 1)) ≤ G^[i + 4] b
  exact hG.v904578 h₁ h₇

variable (hG : w767388 G) (hg : 2 ≤ g) (hgb : g ≤ G^[i] b) (hd : d ≤ G^[i] b) (hc : c ≤ G^[i] b) (he : X.v047965 J e)
  (hE : X.w889952 e la E)
include hG hg hgb hd hc he hE

theorem w889952.w821275 (a : Fin (w738265 g d)) :
    w698571 X.F J (w125730 (w816767 e la)) (w949413 (w816767 e la)) (G^[i + 70] b)
      (e a / w816767 e la 0) := by
  have hs0 : w816767 e la 0 ≠ 0 := hE.v915263.1
  have w908112 : e a ∈ X.w404988 4 := he.span_eq ▸ Submodule.subset_span ⟨a, rfl⟩
  obtain ⟨A, w057948, w552858, hA⟩ := hE.w127794 hg w908112
  have w446516 : w856334 (8 * g - 8) E := hE.w641877 hg
  have w143865 : 8 * g - 8 ≠ 0 := by omega
  have w376869 : 8 * g ≤ G^[i + 3] b := hG.v904578 (hG.v764192 (by norm_num)) (hG.up hgb (by omega))
  have hn : 8 * g - 8 ≤ G^[i + 3] b := hG.v796781 w376869
  have w834648 : (w438057 X.F J).w284285.size E ≤ G^[i + 30] b := w889952.w344551 hG hg hgb hd hc he hE
  have hD : (w438057 X.F J).w284285.size (derivative E) ≤ G^[i + 30 + 4] b :=
    (w438057 X.F J).v185148.w264976 hG w834648
  have w365541 : w700619 X.F J e (8 * g - 8 - 1) (G^[i + 34 + 10] b)
      (w853463 (8 * g - 8 - 1) (derivative E) (w816767 e la 0) (w816767 e la 1) (w816767 e la 2)) :=
    w660208 (i := i + 34) hG (hG.up hc (by omega)) (hG.up ((Nat.sub_le _ _).trans hn) (by omega)) hD
  have w728137 : w700619 X.F J e (8 * g - 8) (G^[i + 44] b)
      (w853463 (8 * g - 8) A (w816767 e la 0) (w816767 e la 1) (w816767 e la 2)) := by
    have hm := (w700619.w688782 (F := X.F) (J := J) (e := e) (n := 0) a).mul w365541
    rw [zero_add, show 1 + (8 * g - 8 - 1) = 8 * g - 8 by omega] at hm
    convert hm using 1
    simp only [w125730, w949413] at hA
    rw [w552858.w442375 hs0, w446516.v367928.w442375 hs0, ← hA, ← pow_sub_one_mul w143865]
    field_simp
  have hAs : (w438057 X.F J).w284285.size A ≤ G^[i + 44 + 20] b :=
    w889952.w152629 (i := i + 44) hG hg (hG.up hgb (by omega)) (hG.up hd (by omega))
      (hG.up hc (by omega)) he hE w057948 w552858 w728137
  exact ⟨A, derivative E, hG.up hAs (by omega), hG.up hD (by omega), hE.v915263.2.1, hA⟩

theorem w889952.w420181 {c' : ℕ} (hc' : c' ≤ G^[i] b)
    (l l' : Fin (w738265 g d) → Fin (c' + 1)) :
    w698571 X.F J (w125730 (w816767 e la)) (w949413 (w816767 e la)) (G^[i + 74] b)
      (w807636 e l / w807636 e l') := by
  have hs0 : w816767 e la 0 ≠ 0 := hE.v915263.1
  have hcard : (Finset.univ : Finset (Fin (w738265 g d))).card ≤ G^[i + 71] b := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hG.up (w582305 hG hgb hd) (by omega)
  have hw : ∀ l'' : Fin (w738265 g d) → Fin (c' + 1),
      w698571 X.F J (w125730 (w816767 e la)) (w949413 (w816767 e la)) (G^[i + 71 + 1] b)
        (w807636 e l'' / w816767 e la 0) := by
    intro l''
    have hsum : w807636 e l'' / w816767 e la 0 = ∑ a, ((l'' a : ℕ) : X.K) * (e a / w816767 e la 0) := by
      simp only [w807636, Finset.sum_div, mul_div_assoc]
    rw [hsum]
    refine w698571.v078602 hG hcard fun a _ => ?_
    have hl : ((l'' a : ℕ)) ≤ G^[i + 70] b :=
      hG.up ((Nat.lt_succ_iff.mp (l'' a).isLt).trans hc') (by omega)
    exact w698571.mul hG (w698571.natCast hl)
      (w889952.w821275 hG hg hgb hd hc he hE a)
  rw [← div_div_div_cancel_right₀ hs0 (w807636 e l) (w807636 e l')]
  exact w698571.up hG (w698571.v964276 hG (hw l) (hw l')) (by omega)

theorem w889952.w758177 {c' : ℕ} (hc' : c' ≤ G^[i] b)
    (la' : Fin 3 → Fin (w738265 g d) → Fin (c' + 1)) :
    w698571 X.F J (w125730 (w816767 e la)) (w949413 (w816767 e la)) (G^[i + 74] b)
      (w125730 (w816767 e la')) :=
  w889952.w420181 hG hg hgb hd hc he hE hc' (la' 1) (la' 0)

theorem w889952.w155161 {c' : ℕ} (hc' : c' ≤ G^[i] b)
    (la' : Fin 3 → Fin (w738265 g d) → Fin (c' + 1)) :
    w698571 X.F J (w125730 (w816767 e la)) (w949413 (w816767 e la)) (G^[i + 74] b)
      (w949413 (w816767 e la')) :=
  w889952.w420181 hG hg hgb hd hc he hE hc' (la' 2) (la' 0)

end w194980

end w439130.w250134
