import P.M56867
import P.M40077

namespace w439130.v262029.w374723.w410618
open w439130.E w439130.V.w618655 w439130.V.w214750 w439130.v262029.w374723.w374404

namespace w358024

theorem w494616 : Monotone w293674 := fun _ _ h => ack_le_ack (by omega) (by omega)

theorem w227093 (b : ℕ) : w958404 b ≤ w293674 b := ack_le_ack (by omega) le_rfl

end w358024

open w358024 in
theorem w770001 : w211980 → w358024 := by
  intro weak
  obtain ⟨h₀, hc⟩ := w451582 w858269 w949398 w041746 w054233
  have hA := w282072
  generalize w347205 w858269 w949398 = G at h₀ hc hA
  have w505422 : w855058 (w126701^[4] G) w771794 := fun _ h => w342179 w550878 _ _ ⟨h₀, h⟩ hc
  have w961102 := w894560 w519636 w214765 (h₀.w812168 4) (w059877 w505422)
  have h₈ := (h₀.w812168 4).w812168 4
  obtain ⟨hC, hle, -⟩ := w233444.w842031 w214765.mono _ h₈
  refine ⟨⟨w494616, fun b => (hC.2 b).trans (hA b)⟩, fun G' h => weak.2.2 G' fun b =>
    (w227093 b).trans (h b), fun G' h => w961102 G' fun b => ((hle b).trans (hA b)).trans (h b),
    fun G' h => w308749 w519636 w214765 w233444 h₈ w961102 G' fun b => (hA b).trans (h b)⟩

end w439130.v262029.w374723.w410618
