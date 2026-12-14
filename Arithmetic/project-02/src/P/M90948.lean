import P.M14448
import P.M14031
noncomputable section
namespace w439130.w893729.w052580
open Module NumberField KaehlerDifferential w285463
open Scheme (w799124)
open scoped ENNReal NNReal
theorem w738982 : w254611 := by
  intro _ hM hC E K _ _ _ _ hK d t m ht d1 hd hm σ n s
  obtain ⟨h1, h2, h3⟩ := hC E K hK d t m ht d1 hd hm σ n s
  refine ⟨h1, h2, fun hs => h3 hs.1 fun j => hM E K hK d t m ht d1 hd hm σ _ fun W hW => ?_⟩
  obtain ⟨z, hz, c, hc, h⟩ := (hs.2 (s j)).2 (Submodule.subset_span ⟨j, rfl⟩) W hW
  rw [h, mul_smul, ← Scheme.w367293.w193802, ← hd z]
  exact Submodule.subset_span ⟨c, hc, fun _ => z, fun _ => hz, rfl⟩
end w439130.w893729.w052580
