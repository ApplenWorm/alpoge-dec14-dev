module
public import P.M62941

@[expose] public section

namespace w387988.w206840

open w439130.V.w618655

variable {G : ℕ → ℕ} {g i : ℕ} {x y : ℚ}

private theorem w066631 (hG : w767388 G) (hx : w684569 (G^[i] g) x) {j : ℕ} (hij : i ≤ j) :
    w684569 (G^[j] g) x :=
  hx.mono (hG.w324033 hij le_rfl)

private theorem w977057 (hG : w767388 G) (hx : w684569 (G^[i] g) x)
    (hy : w684569 (G^[i] g) y) : w684569 (G^[i + 1] g) (x * y) :=
  (hx.mul hy).mono (hG.v904578 le_rfl le_rfl)

private theorem w165648 (hG : w767388 G) (hx : w684569 (G^[i] g) x) :
    w684569 (G^[i + 1] g) (x ^ 2) := by
  rw [sq]
  exact w977057 hG hx hx

private theorem w231529 (hG : w767388 G) (hx : w684569 (G^[i] g) x)
    (hy : w684569 (G^[i] g) y) : w684569 (G^[i + 1] g) (x / y) :=
  (hx.v964276 hy).mono (hG.v904578 le_rfl le_rfl)

private theorem w675908 (hG : w767388 G) (hx : w684569 (G^[i] g) x)
    (hy : w684569 (G^[i] g) y) : w684569 (G^[i + 2] g) (x + y) := by
  refine (hx.add hy).mono ?_
  have h := hG.v707039 (hG.v904578 (i := i) (b := g) (x := G^[i] g) (y := G^[i] g) le_rfl le_rfl)
    (hG.v904578 (i := i) (b := g) (x := G^[i] g) (y := G^[i] g) le_rfl le_rfl)
  rw [mul_assoc, two_mul]
  exact h

private theorem w023165 (hG : w767388 G) (hx : w684569 (G^[i] g) x)
    (hy : w684569 (G^[i] g) y) : w684569 (G^[i + 2] g) (x - y) := by
  rw [sub_eq_add_neg]
  exact w675908 hG hx hy.v480196

private theorem w610037 (hG : w767388 G) {n : ℕ} (hn : n ≤ 999) :
    w684569 (G^[2] g) n :=
  (w684569.natCast n).mono ((by omega : n + 1 ≤ 1000).trans (hG.w397981 g))

private theorem v758105 (p q : ℂ) : dist p q ^ 2 = (p.re - q.re) ^ 2 + (p.im - q.im) ^ 2 := by
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

private theorem w299996 (u₀ u₁ z o : ℂ) :
    (2 * dist u₀ u₁ ^ 2 * (dist z u₀ ^ 2 + dist o u₀ ^ 2 - dist z o ^ 2) -
        (dist z u₀ ^ 2 + dist u₀ u₁ ^ 2 - dist z u₁ ^ 2) *
          (dist o u₀ ^ 2 + dist u₀ u₁ ^ 2 - dist o u₁ ^ 2)) ^ 2 =
      (4 * dist z u₀ ^ 2 * dist u₀ u₁ ^ 2 - (dist z u₀ ^ 2 + dist u₀ u₁ ^ 2 - dist z u₁ ^ 2) ^ 2) *
        (4 * dist o u₀ ^ 2 * dist u₀ u₁ ^ 2 -
          (dist o u₀ ^ 2 + dist u₀ u₁ ^ 2 - dist o u₁ ^ 2) ^ 2) := by
  simp only [v758105]
  ring

theorem w875573 : w184508 := by
  rintro G G' hGG' g u₀ u₁ z o w713276 ⟨e, he, hde⟩ ⟨a, ha, hda⟩ ⟨c, hc, hdc⟩ ⟨b, hb, hdb⟩
    ⟨d, hd, w223204⟩ ⟨t, hdt⟩
  have hG := hGG'.1
  have he0 : e ≠ 0 := by
    rintro rfl
    exact w713276 (dist_eq_zero.1 (by exact_mod_cast hde))
  set A := a ^ 2 + e ^ 2 - c ^ 2 with hA
  set B := b ^ 2 + e ^ 2 - d ^ 2 with hB
  set P := (4 * a ^ 2 * e ^ 2 - A ^ 2) * (4 * b ^ 2 * e ^ 2 - B ^ 2) with hP
  set Q := 2 * e ^ 2 * (a ^ 2 + b ^ 2 - t ^ 2) - A * B with hQ
  have hQP : Q ^ 2 = P := by
    have h := w299996 u₀ u₁ z o
    rw [hde, hda, hdc, hdb, w223204, hdt] at h
    exact_mod_cast h
  have ht : t ^ 2 = a ^ 2 + b ^ 2 - (A * B + Q) / (2 * e ^ 2) := by
    rw [hQ]
    field_simp
    ring
  have hsq {x : ℚ} (hx : w684569 g x) : w684569 (G^[1] g) (x ^ 2) :=
    w165648 (i := 0) hG hx
  have w133273 : w684569 (G^[5] g) A :=
    w023165 hG (w675908 hG (hsq ha) (hsq he))
      (w066631 hG (hsq hc) (by norm_num))
  have w349498 : w684569 (G^[5] g) B :=
    w023165 hG (w675908 hG (hsq hb) (hsq he))
      (w066631 hG (hsq hd) (by norm_num))
  have h4 : w684569 (G^[5] g) 4 :=
    w066631 hG (w610037 (n := 4) hG (by norm_num)) (by norm_num)
  have hfac {x X : ℚ} (hx : w684569 g x) (hX : w684569 (G^[5] g) X) :
      w684569 (G^[8] g) (4 * x ^ 2 * e ^ 2 - X ^ 2) := by
    rw [mul_assoc]
    exact w023165 hG (w977057 hG h4
      (w066631 hG (w977057 hG (hsq hx) (hsq he)) (by norm_num))) (w165648 hG hX)
  have w987972 : w684569 (G^[9] g) Q := by
    refine w684569.w885592 ?_
    rw [hQP, hP]
    exact w977057 hG (hfac ha w133273) (hfac hb w349498)
  have hnum : w684569 (G^[11] g) (A * B + Q) :=
    w675908 hG (w066631 hG (w977057 hG w133273 w349498) (by norm_num)) w987972
  have hden : w684569 (G^[11] g) (2 * e ^ 2) := by
    refine w066631 hG (w977057 hG (w610037 (n := 2) hG (by norm_num))
      (w066631 hG (hsq he) (by norm_num))) (by norm_num)
  have w855265 : w684569 (G^[14] g) t := by
    refine w684569.w885592 ?_
    rw [ht]
    exact w023165 hG (w066631 hG (w675908 hG (hsq ha) (hsq hb)) (by norm_num))
      (w231529 hG hnum hden)
  exact ⟨t, w855265.mono (hGG'.le le_rfl (by norm_num)), hdt⟩

end w387988.w206840
