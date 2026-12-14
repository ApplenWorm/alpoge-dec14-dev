module
public import P.M14724

@[expose] public section

noncomputable section

namespace w439130.w611278

open Filter Topology

theorem w554608 : w227005 := by
  intro w703397 w993545 B A _ _ _ _ _ _ _ _ ι hι h hh y₀
  obtain ⟨u, hu, hlift⟩ := w703397 B A ι hι h hh
  obtain ⟨y, w003997, hy⟩ := w993545 B u hu y₀
  choose x hxh hx using fun n => hlift (y n) (w003997 n)
  refine ⟨x, hxh, fun b => ?_⟩
  have hxy : ∀ n, x n (ι b) = y n b := fun n => by
    rw [← AlgHom.comp_apply, hx n]
  simpa only [hxy] using hy b

end w439130.w611278
