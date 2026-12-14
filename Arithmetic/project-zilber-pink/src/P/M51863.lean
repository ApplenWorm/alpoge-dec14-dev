module
public import P.M18918
public import P.M36795

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section
noncomputable section
namespace w357961.w534253.w357961.w560388.w043008
open _root_.w357961
open w903466 w080701
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {n : ℕ} {x y z : w583508 W n}

private def w881442 (x y z : w583508 W n) (A D Z : w131897 → ZMod (p ^ n)) : W.M.F := x A ⊞₂ (y D ⊞₂ z Z)

section Triple
variable (hx : w762319 x) (hy : w762319 y) (hz : Eqv z) {A D Z : w131897 → ZMod (p ^ n)}
  (h : w894829.v810589 A D Z) (w512847 : w369767 Z)
include hx hy hz h w512847

private theorem w688785 : w881442 x y z A D Z = (x A ⊞₂ y D) ⊞₂ z Z :=
  (w408906 h.indA (hx.w252960 A h.w368121) (hx.eqv.v062926 h.w368121)
    ((hy.eqv.v062926 h.w947007).mono (w894829.w918754 D Z))
    ((hz.v062926 w512847).mono (w894829.w240671 D Z))).2

private theorem w883924 : w881442 x y z A D Z = y D ⊞₂ (x A ⊞₂ z Z) := by
  rw [w688785 hx hy hz h w512847, w661912 (x A)]
  exact (w408906 h.w638548 (hy.w252960 D h.w947007) (hy.eqv.v062926 h.w947007)
    ((hx.eqv.v062926 h.w368121).mono (w894829.w918754 A Z))
    ((hz.v062926 w512847).mono (w894829.w240671 A Z))).2.symm

private theorem w127099 {κ : ZMod (p ^ n)} (s : w695525.w681938 κ x y) :
    w881442 x y z (fun ω => A ω + κ * D ω) D Z = w881442 x y z A D Z := by
  rw [w688785 hx hy hz (h.left fun q => κ * q.1) w512847, w688785 hx hy hz h w512847, s A D h.w405995]

omit [W.IsDense] hx hy hz in
private theorem w035252 {κ : ZMod (p ^ n)} (s : w695525.w681938 κ y z)
    (A' : w131897 → ZMod (p ^ n)) :
    w881442 x y z A' (fun ω => D ω + κ * Z ω) Z = w881442 x y z A' D Z := by
  rw [w881442, w881442, s D Z (w250976.2 ⟨h.w947007, w512847, h.w160686⟩)]

private theorem w725090 {κ κ' : ZMod (p ^ n)} (s : w695525.w681938 κ x y)
    (s' : w695525.w681938 κ' y z) :
    w881442 x y z (fun ω => A ω + κ * κ' * Z ω) D Z = w881442 x y z A D Z := by
  have h₁ : w894829.v810589 (fun ω => A ω + -κ * D ω) D Z := h.left fun q => -κ * q.1
  rw [show (fun ω => A ω + κ * κ' * Z ω) = fun ω => A ω + -κ * D ω + κ * (D ω + κ' * Z ω) from
    funext fun ω => by ring, ← w035252 h w512847 s',
    w127099 hx hy hz (h₁.right (κ' * ·)) w512847 s, w035252 h w512847 s',
    ← w127099 hx hy hz h₁ w512847 s]
  congr 1; funext ω; ring

end Triple

theorem w011622 (hx : w762319 x) (hy : w762319 y) (hz : Eqv z) {κ κ' : ZMod (p ^ n)}
    (s : w695525.w681938 κ x y) (s' : w695525.w681938 κ' y z) : w695525.w681938 (κ * κ') x z :=
  fun E E' hE => by
  obtain ⟨u, u', ind⟩ := w250976.1 hE
  obtain ⟨D, hD⟩ := w894829.w445927 u ind
  have key := w725090 hx hy hz hD u' s s'
  rw [w883924 hx hy hz (hD.left fun q => κ * κ' * q.2) u', w883924 hx hy hz hD u'] at key
  have fix : ∀ F, w369767 F → w704569 F (v908891 E E') → v050344 (v908891 E E') (x F ⊞₂ z E') := fun F hF hFE =>
    (w140289 _).1.box _ ((hx.eqv.v062926 hF).mono hFE) _ ((hz.v062926 u').mono (w894829.w240671 E E'))
  have c := (w408906 hD.w638548 (hy.w252960 D hD.w947007) (hy.eqv.v062926 hD.w947007)
    (fix _ (w250976.1 (w695525.w089268 hE (κ * κ'))).1
      fun ω ω' e => by simp_all [Prod.ext_iff]) (fix E u (w894829.w918754 E E'))).1
  simpa [key] using c

end w357961.w534253.w357961.w560388.w043008
