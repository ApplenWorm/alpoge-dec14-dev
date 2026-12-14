module
public import P.M72609
public import P.M21709
public import P.M10417

@[expose] public section

noncomputable section
namespace w439130.w250134
open w563048.V w655421 Polynomial w274735
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (w274735 p k) A] [CharP K p] [IsAlgClosed k] [w523590 k K]

namespace w038900
variable {M : w794575 p k K A} {E : α → A} {c : w038900 M E} {P : v921748 k K}

theorem w089908 (c : w038900 M E) : ∃ φ : M.Lift, φ.v645221 c.x = 0 :=
  M.w603344 (d := w093574 k (M.red c.x)) (by rw [w853243 c.w346957]; exact one_ne_zero)

theorem w767388.v131253 (h : c.w767388 P) : ∃ φ : M.Lift, M.v024771 E P φ := by
  obtain ⟨φ, hφ⟩ := c.w089908
  exact ⟨φ, h.v905599 (by rw [hφ, map_zero]; exact zero_le)⟩

omit [CharP K p] in
theorem w767388.w766203 (h : c.w767388 P) : w963748 k (M.red c.x) P = 0 := by
  rw [w038727 c.w346957]
  exact w966096.w098695 h (c.monic.map _) c.w149667 c.w477668

omit [CharP K p] in
theorem w767388.w747199 (hx : w903725 k M.v929462) (h : c.w767388 P) :
    P.1 (w093574 k M.v929462 (M.red c.x)) = WithZero.exp (w963748 k M.v929462 P) := by
  have hf : w093574 k M.v929462 (M.red c.x) ≠ 0 := (w646193 hx).1 c.w346957
  have h1 := DFunLike.congr_fun (w101210 hx c.w346957) P
  rw [Finsupp.add_apply, w042603, h.w766203] at h1
  rw [v921748.w719894 P hf]
  congr 1
  omega

theorem w767388.w705138 (hx : w903725 k M.v929462) (h : c.w767388 P) : M.w636625 E P :=
  ⟨c.x, h.w548865, h.w747199 hx⟩

omit [CharP K p] [IsAlgClosed k] [w523590 k K] in
theorem w289124 (hx : P.1 (M.red c.x) ≤ 1) {U : k[X][Y]} {n : K}
    (h : aevalAeval (M.red c.x) (M.red c.y) (derivative (w333576 c.G) * U) = n) (hn : P.1 n = 1) :
    c.w767388 P := by
  have hy := w001267 P (c.monic.map _) c.w149667 hx
  have hD := w090161 P hx hy (derivative (w333576 c.G))
  have hU := w090161 P hx hy U
  have hle : P.1 n ≤ P.1 (aevalAeval (M.red c.x) (M.red c.y) (derivative (w333576 c.G))) := by
    rw [← h, map_mul, map_mul]
    exact mul_le_of_le_one_right' hU
  unfold w767388 w966096
  rw [hn] at hle
  exact ⟨hx, le_antisymm hD hle⟩

end w038900
end w439130.w250134
