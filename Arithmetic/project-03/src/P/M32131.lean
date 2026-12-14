module
public import P.M29678

@[expose] public section

noncomputable section

namespace w439130.w250134
open w439130.V.w618655 NumberField Polynomial w563048.V w655421
open scoped Polynomial.Bivariate

namespace w194980

variable {g d c : ℕ} {X : w194980 g d} {J : ℝ} {e : Fin (w738265 g d) → X.K}
  {la : Fin 3 → Fin (w738265 g d) → Fin (c + 1)} {E : X.F[X][Y]} {G : ℕ → ℕ} {i b : ℕ}
variable (hG : w767388 G) (hg : 2 ≤ g) (hgb : g ≤ G^[i] b) (hd : d ≤ G^[i] b) (hc : c ≤ G^[i] b) (he : X.v047965 J e)
  (hE : X.w889952 e la E)
include hG hg hgb hd hc he hE

theorem w889952.w344551 : (w438057 X.F J).w284285.size E ≤ G^[i + 30] b := by
  have hP := hE.w342427
  have hs0 : w816767 e la 0 ≠ 0 := hE.v915263.1
  have w083233 : E.natDegree = 8 * g - 8 := hE.v416253 hg
  have w446516 : w856334 (8 * g - 8) E := hE.w641877 hg
  have w376869 : 8 * g ≤ G^[i + 3] b := hG.v904578 (hG.v764192 (by norm_num)) (hG.up hgb (by omega))
  have hn : 8 * g - 8 ≤ G^[i + 3] b := hG.up ((Nat.sub_le _ _).trans w376869) le_rfl
  have w146431 : (E - Y ^ (8 * g - 8)).degree < ((8 * g - 8 : ℕ) : WithBot ℕ) := by
    have w795580 : E.degree = ((8 * g - 8 : ℕ) : WithBot ℕ) := by
      rw [degree_eq_natDegree hP.monic.ne_zero, w083233]
    rw [← w795580]
    refine degree_sub_lt_left (by rw [w795580, degree_X_pow]) hP.monic.ne_zero ?_
    rw [hP.monic.leadingCoeff, leadingCoeff_X_pow]
  have w814094 : w856334 (8 * g - 8) (E - Y ^ (8 * g - 8)) := w446516.v121055 (((w914944 (R := X.F)).pow _).mono (by simp))
  have heq : w853463 (8 * g - 8) (E - Y ^ (8 * g - 8)) (w816767 e la 0) (w816767 e la 1) (w816767 e la 2) =
      (-1 : X.F) • w816767 e la 2 ^ (8 * g - 8) := by
    have h0 := hP.aeval_eq_zero
    simp only [w125730, w949413] at h0
    rw [w814094.w442375 hs0, map_sub, h0, map_pow, aevalAeval_Y, div_pow, zero_sub, mul_neg,
      mul_div_cancel₀ _ (pow_ne_zero _ hs0), neg_one_smul]
  have w745081 : w700619 X.F J e 1 (G^[i] b) (w816767 e la 2) := by
    have := w700619.v423472 (F := X.F) (J := J) (e := e) (l := fun a => (la 2 a : ℕ))
      (n := G^[i] b) fun a => (Nat.lt_succ_iff.mp (la 2 a).isLt).trans hc
    simpa only [w816767, w807636] using this
  have w462571 : (8 * g - 8) * G^[i] b ≤ G^[i + 4] b := hG.v904578 hn (hG.up le_rfl (by omega))
  have w313712 : (w438057 X.F J).size (-1 : X.F) ≤ G^[i + 4] b :=
    (w438057 X.F J).v472926 hG ((w438057 X.F J).v207317 hG)
  have w365541 : w700619 X.F J e (8 * g - 8) (G^[i + 5] b)
      (w853463 (8 * g - 8) (E - Y ^ (8 * g - 8)) (w816767 e la 0) (w816767 e la 1) (w816767 e la 2)) := by
    rw [heq]
    exact ((w745081.pow _).smul w313712).mono (hG.v707039 le_rfl w462571)
  have hq : (w438057 X.F J).w284285.size (E - Y ^ (8 * g - 8)) ≤ G^[i + 5 + 20] b :=
    w889952.w152629 (i := i + 5) hG hg (hG.up hgb (by omega)) (hG.up hd (by omega))
      (hG.up hc (by omega)) he hE w146431 w814094 w365541
  have hY : (w438057 X.F J).w284285.size ((Y : X.F[X][Y]) ^ (8 * g - 8)) ≤ G^[i + 5] b :=
    (w438057 X.F J).w284285.v049081 hG ((w438057 X.F J).v185148.w610292 hG (i := i + 3) (b := b))
      (hG.up hn (by omega))
  have hsum := (w438057 X.F J).w284285.v707039 hG hq (hG.up hY (show i + 5 ≤ i + 5 + 20 by omega))
  rw [sub_add_cancel] at hsum
  exact hG.up hsum (by omega)

end w194980

end w439130.w250134
