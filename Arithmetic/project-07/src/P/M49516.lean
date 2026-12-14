module
public import P.M94873
public import P.M36795

@[expose] public section
noncomputable section
namespace w357961.w560388.w043008
open w903466 w080701
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {n : ℕ} {x y z : w583508 W n}

private def w881442 (x y z : w583508 W n) (A D Z : w131897 → ZMod (p ^ n)) : W.M.F := x A ⊞₂ (y D ⊞₂ z Z)

section Triple
variable (hx : w762319 x) (hy : w762319 y) (hz : Eqv z) {A D Z : w131897 → ZMod (p ^ n)} (h : w894829.v810589 A D Z) (w512847 : w369767 Z)
include hx hy hz h w512847

private theorem w688785 : w881442 x y z A D Z = (x A ⊞₂ y D) ⊞₂ z Z :=
  (w408906 h.indA (hx.w252960 A h.w368121) (hx.eqv.v062926 h.w368121) ((hy.eqv.v062926 h.w947007).mono (w894829.w918754 D Z))
    ((hz.v062926 w512847).mono (w894829.w240671 D Z))).2

private theorem w883924 : w881442 x y z A D Z = y D ⊞₂ (x A ⊞₂ z Z) := by
  rw [w688785 hx hy hz h w512847, w661912 (x A)]
  exact (w408906 h.w638548 (hy.w252960 D h.w947007) (hy.eqv.v062926 h.w947007)
    ((hx.eqv.v062926 h.w368121).mono (w894829.w918754 A Z)) ((hz.v062926 w512847).mono (w894829.w240671 A Z))).2.symm

private theorem w127099 {κ : ZMod (p ^ n)} (s : w695525.w681938 κ x y) :
    w881442 x y z (fun ω => A ω + κ * D ω) D Z = w881442 x y z A D Z := by
  rw [w688785 hx hy hz h w512847, w688785 hx hy hz (h.left fun c => κ * c.1) w512847, s A D h.w405995]

omit [W.IsDense] hx hy hz in
private theorem w035252 {κ : ZMod (p ^ n)} (s : w695525.w681938 κ y z) (A' : w131897 → ZMod (p ^ n)) :
    w881442 x y z A' (fun ω => D ω + κ * Z ω) Z = w881442 x y z A' D Z := by
  rw [w881442, w881442, s D Z (w250976.2 ⟨h.w947007, w512847, h.w160686⟩)]

private theorem w725090 {κ κ' : ZMod (p ^ n)} (s : w695525.w681938 κ x y) (s' : w695525.w681938 κ' y z) :
    w881442 x y z (fun ω => A ω + κ * κ' * Z ω) D Z = w881442 x y z A D Z := by
  have back := h.left fun c => κ * -1 * c.1
  have e : (fun ω => A ω + κ * κ' * Z ω) = fun ω => (A ω + κ * -1 * D ω) + κ * (D ω + κ' * Z ω) :=
    funext fun ω => by ring
  have free : w894829.v810589 (fun ω => A ω + κ * -1 * D ω) (fun ω => D ω + κ' * Z ω) Z := back.right fun c => κ' * c
  rw [← w035252 h w512847 s', e, w127099 hx hy hz free w512847 s, w035252 h w512847 s',
    w127099 hx hy hz h w512847 (s.mul (-1))]
end Triple

theorem w011622 (hx : w762319 x) (hy : w762319 y) (hz : Eqv z) {κ κ' : ZMod (p ^ n)} (s : w695525.w681938 κ x y)
    (s' : w695525.w681938 κ' y z) : w695525.w681938 (κ * κ') x z := fun A Z w142865 => by
  obtain ⟨hA, w512847, ind⟩ := w250976.1 w142865
  obtain ⟨D, h⟩ := w894829.w445927 hA ind
  have h' := h.left fun c => κ * κ' * c.2
  have comm := w725090 hx hy hz h w512847 s s'
  rw [w883924 hx hy hz h w512847, w883924 hx hy hz h' w512847] at comm
  have cone := (w140289 (X := W.M.F) (v908891 A Z)).1
  have w915716 := (hz.v062926 w512847).mono (w894829.w240671 A Z)
  have cancel := (w408906 h.w638548 (hy.w252960 D h.w947007) (hy.eqv.v062926 h.w947007)
    (cone.box _ ((hx.eqv.v062926 h'.w368121).mono (w894829.w733382 (fun c => c.1 + κ * κ' * c.2) (v908891 A Z))) _ w915716)
    (cone.box _ ((hx.eqv.v062926 hA).mono (w894829.w918754 A Z)) _ w915716)).1
  rw [comm, dist_self] at cancel
  exact dist_eq_zero.1 cancel.symm

end w357961.w560388.w043008
