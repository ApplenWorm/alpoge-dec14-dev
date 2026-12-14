import P.M83199
import P.M60493
import P.M92543
import P.M12682
import P.M07165

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace w439130.w705092.w151119

open w438592.v100749.w148073

section Domain

variable {D : Type} [CommRing D] [IsDomain D]

private lemma w263399 (hB : w226772) (hK : v983226) {δ : ℕ} {G : w042895 D} {X : Fin 3 → D⸨X⸩}
    (hP : w747219 δ G X) {E : ℕ → w042895 D} (hE : w619216 δ X E) (hD : IsField D) :
    Submodule.span D (Set.range (w755467 δ E)) = ⊤ := by
  let := hD.toField
  exact w438592.v100749.w117659.w340228 hB hK hP hE fun c =>
    (w438592.v100749.w011400.w114246 hB hK hP hE c).mp

end Domain

theorem w870766 : w616477 := by
  intro hB hK δ R _ G X hP
  refine ⟨w755467 δ (fun n => w039218 hP (n + 1)), fun R' _ _ φ => ?_⟩
  have hP' := w759540 hB hP φ
  have hE := w362346 hB hP φ
  simp only [← w643097 hP φ]
  exact ⟨w438592.v100749.w011400.w114246 hB hK hP' hE,
    w438592.v100749.w457002.w599622 hB hK hP' hE, w263399 hB hK hP' hE⟩

end w439130.w705092.w151119
