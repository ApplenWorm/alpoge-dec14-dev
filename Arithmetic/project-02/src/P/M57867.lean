import P.M49028

noncomputable section
namespace w439130.w906888.w735106.v105787
open w357961 w357961.w560388.w846893 MvPolynomial

namespace w784514

theorem w327845 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ) (f : ι → ι')
    (l : ι) :
    w385978 K n f ((w317477 p (fun _ : ι => n) K l).coeff 0) = (w317477 p (fun _ : ι' => n) K (f l)).coeff 0 := by
  simp only [w317477, WittVector.coeff_mk]
  split_ifs with h
  · exact rename_X _ _
  · exact map_zero _

end w784514

theorem w130396 : w272497 := by
  intro p _ K _ ι ι' n f l
  rw [w199037, w199037, aeval_X, aeval_X, map_pow, w784514.w327845]

end w439130.w906888.w735106.v105787
