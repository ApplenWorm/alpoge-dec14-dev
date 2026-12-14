import P.M83051
import P.M32220

namespace w439130.w902588

theorem w446562 : w682734 := by
  intro w512847 hM hA hC hR k F _ _ _ hK
  obtain ⟨x, hx, -⟩ := hK.w059386
  have hnc : ∀ c d : k, x - algebraMap k F c ≠ algebraMap k F d := by
    intro c d h
    apply hx
    rw [sub_eq_iff_eq_add] at h
    rw [h, ← map_add]
    exact isAlgebraic_algebraMap _
  choose f hf using fun c : k => w512847 k F (x - algebraMap k F c) (hnc c)
  haveI := hK.w026728
  have hinj : Function.Injective f := by
    intro c c' h
    have h1 := hf c
    have h2 := hf c'
    rw [h] at h1
    have g1 : (f c').v494659 1 (x - algebraMap k F c) := Or.inr (by omega)
    have g2 : (f c').v494659 1 (x - algebraMap k F c') := Or.inr (by omega)
    have w731638 := (f c').w305260 hM hA g1 g2
    have e : x - algebraMap k F c - (x - algebraMap k F c') = algebraMap k F (c' - c) := by
      rw [map_sub]; ring
    rw [e] at w731638
    exact (sub_eq_zero.mp ((f c').w493646 hC w731638)).symm
  exact Infinite.of_injective f hinj

end w439130.w902588
