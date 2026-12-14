import P.M94713
import P.M78491
set_option autoImplicit false
open MvPolynomial
namespace w675311
theorem w954406 : w274341 → w181039 := fun gb N E J _ _ _ G d hd => by
  obtain ⟨e, he⟩ := w570399.w865349 (I := gen G) (S := v609327 (gen G)) (fun _ h => h) ((gb N E J G).2.1 d hd).1
  obtain ⟨l, hl⟩ := w570399.v489398 (S := v609327 (gen G)) fun f h i => by
    obtain ⟨u, hu⟩ := h i i
    exact ⟨u + 1, by rwa [pow_succ, mul_assoc]⟩
  exact ⟨l, e, fun k hk f hf h => he k hk f (hl f fun _ => ⟨0, by simpa using h⟩) hf⟩
end w675311
