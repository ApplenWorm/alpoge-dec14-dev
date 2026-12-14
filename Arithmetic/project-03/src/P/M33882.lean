module
public import P.M81804
public import P.M00066
public import P.M23640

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

theorem w889952.w686329 {c' : ℕ} (hc' : c' ≤ G^[i] b)
    (la' : Fin 3 → Fin (w738265 g d) → Fin (c' + 1)) :
    w698571 X.F J (w125730 (w816767 e la)) (w949413 (w816767 e la)) (G^[i + 100] b)
      (w093574 X.F X.x (w125730 (w816767 e la')) / w093574 X.F X.x (w125730 (w816767 e la))) := by
  have w845739 := hG.up (hE.w344551 hG hg hgb hd hc he) (show i + 30 ≤ i + 74 by omega)
  exact hE.w342427.w386898 hG w845739 (w093574 X.F X.x)
    (hE.w758177 hG hg hgb hd hc he hc' la')

end w194980

end w439130.w250134
