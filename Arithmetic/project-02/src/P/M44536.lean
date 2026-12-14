import P.M28157
import P.M52352
import P.M64409
import P.M12030

open NumberField Module
open scoped LaurentSeries

namespace w439130.w705092
open V.w618655

theorem w475221 : w421021 := by
  have good : w767388 (w906611 22) := by
    rw [w595772 21, w595772 20]
    exact Cone.w289661.w126701.w126701
  rw [w421021, w595772 22]
  exact ⟨w109543 _ w097608.1, fun _ _ three le =>
    w151119.w671477 w151119.v357201.2.2.1 good w097608.2 three le⟩

theorem w309356 : w650663 := w151119.w309992 w475221.2

theorem w318193 (s δ : ℕ) (three : 3 ≤ δ) (le : δ ≤ s) :
    w976747 δ (1 / (s + 1)) (Real.exp (w906611 23 s)) :=
  w365747 three (by omega) (by positivity) (w475221.2 s δ three le)

theorem w143598 : w207489 := w151119.v357201.2.2.2.2

theorem w754207 (s g : ℕ) (pos : 0 < g) (le : g ≤ s) (F : Type) [Field F] [NumberField F] (hF : finrank ℚ F ≤ s)
    (A : Subalgebra F F⸨X⸩) (hA : w742906 g A) : w493557 g A ((1 + 1 / (s + 1)) *
      (w563039 {w : FinitePlace F | ¬ w060234 g A w.1} + Real.log |(discr F : ℝ)|) + w906611 22 s) := by
  have fin := w143598 F g A pos hA
  have h := w097608.2 s g pos le F hF A fin.toFinset hA fun w hw =>
    not_not.1 fun w757149 => hw (fin.mem_toFinset.2 w757149)
  rwa [fin.coe_toFinset] at h

end w439130.w705092
