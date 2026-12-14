module
public import P.M20980
public import P.M35508
public import P.M82382
public import P.M53012

@[expose] public section

noncomputable section

namespace w439130.w250134
open w439130.V.w618655 NumberField Polynomial
open scoped Polynomial.Bivariate

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ} {x y : K}
  {G : ℕ → ℕ} (hG : w767388 G) {i b : ℕ} {E : F[X][Y]}
  (hE : w309741 x y E) (w845739 : (w438057 F J).w284285.size E ≤ G^[i] b)
include hG hE w845739

omit hG hE w845739 in
private theorem w312207 (d : Derivation F K K) (n : ℕ) :
    w698571 F J x y n (d x / d x) := by
  by_cases h0 : d x = 0
  · rw [h0, div_zero]
    exact w698571.v665726
  · rw [div_self h0]
    exact w698571.v122109

omit hG hE w845739 [NumberField F] in
private theorem w110020 (d : Derivation F K K) (R : F[X][Y]) :
    d (aevalAeval x y R) / d x =
      aevalAeval x y (w295056 R) * (d x / d x) + aevalAeval x y (derivative R) * (d y / d x) := by
  rw [w249817, add_div, mul_div_assoc, mul_div_assoc]

omit hE w845739 in
private theorem w209812 (d : Derivation F K K) {j : ℕ} {R : F[X][Y]}
    (hR : (w438057 F J).w284285.size R ≤ G^[j] b) (hy : w698571 F J x y (G^[j + 18] b) (d y / d x)) :
    w698571 F J x y (G^[j + 20] b) (d (aevalAeval x y R) / d x) := by
  rw [w110020]
  have w365658 : w698571 F J x y (G^[j + 18] b) (aevalAeval x y (w295056 R)) :=
    w698571.eval (hG.up ((w438057 F J).w101762 hG hR) (by omega))
  have w068575 : w698571 F J x y (G^[j + 18] b) (aevalAeval x y (derivative R)) :=
    w698571.eval (hG.up ((w438057 F J).v185148.w264976 hG hR) (by omega))
  exact w698571.add hG (w698571.mul hG w365658 (w312207 d _))
    (w698571.mul hG w068575 hy)

theorem w309741.w386898 (d : Derivation F K K) {w : K}
    (hw : w698571 F J x y (G^[i] b) w) : w698571 F J x y (G^[i + 26] b) (d w / d x) := by
  have w676859 : aevalAeval x y (derivative E) ≠ 0 := fun h0 => by
    have hd := hE.w135402 (by
      rw [← degree_eq_natDegree hE.monic.ne_zero]
      exact degree_derivative_lt hE.monic.ne_zero) h0
    exact hE.v708298.ne' (derivative_eq_zero.1 hd)
  have hdy : d y / d x = -(aevalAeval x y (w295056 E) / aevalAeval x y (derivative E)) * (d x / d x) := by
    have hc := w249817 d x y E
    rw [hE.aeval_eq_zero, map_zero] at hc
    have h2 : aevalAeval x y (derivative E) * (aevalAeval x y (w295056 E) / aevalAeval x y (derivative E)) =
        aevalAeval x y (w295056 E) := mul_div_cancel₀ _ w676859
    have h3 : d y = -(aevalAeval x y (w295056 E) / aevalAeval x y (derivative E)) * d x := by
      apply mul_left_cancel₀ w676859
      linear_combination (-1 : K) * hc + d x * h2
    rw [h3, mul_div_assoc]
  have w669738 : w698571 F J x y (G^[i + 16] b) (aevalAeval x y (w295056 E)) :=
    w698571.eval ((w438057 F J).w101762 hG w845739)
  have w433185 : w698571 F J x y (G^[i + 16] b) (aevalAeval x y (derivative E)) :=
    w698571.eval (hG.up ((w438057 F J).v185148.w264976 hG w845739) (by omega))
  have hy : w698571 F J x y (G^[i + 18] b) (d y / d x) := by
    rw [hdy]
    exact w698571.mul hG (w698571.v480196 (w698571.v964276 hG w669738 w433185))
      (w312207 d _)
  obtain ⟨P, Q, hP, hQ, w307765, w467475⟩ := hw
  have hw' : w698571 F J x y (G^[i] b) w := ⟨P, Q, hP, hQ, w307765, w467475⟩
  have hdP := w209812 hG d hP hy
  have w049608 := w209812 hG d hQ hy
  have w036682 : d w / d x = (d (aevalAeval x y P) / d x - w * (d (aevalAeval x y Q) / d x)) / aevalAeval x y Q := by
    rw [eq_div_iff w307765, ← w467475, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  rw [w036682]
  have hsub := w698571.v121055 hG (hdP.up hG (j := i + 21) (by omega)) (w698571.mul hG (hw'.up hG (j := i + 20) (by omega)) w049608)
  have hQs : w698571 F J x y (G^[i] b) (aevalAeval x y Q) := w698571.eval hQ
  exact (w698571.v964276 hG (hsub.up hG (j := i + 22) (by omega)) (hQs.up hG (by omega))).up hG (by omega)

end w439130.w250134
