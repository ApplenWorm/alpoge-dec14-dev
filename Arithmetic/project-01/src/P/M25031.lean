import P.M02876
import P.M24513
import P.M98380

set_option autoImplicit false

theorem w675311.W.w406939 : w675311.v119115 → w341306.w618655.w087046 → w675311.w826678 → w675311.W.Order → w675311.W.v717933 := fun o _ _ ord N n d a b K _ _ O I v m s _ G _ h w942729 e => by
  obtain ⟨π, ir⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨p, f, p', r⟩ := ord N n d a b K O I v m s π ir
  exact w554128.v537254 o.sat o.gen o.cramer o.w679575 o.closure O m (w858929.w830468 o.sat m) rfl ir p f p' r G h w942729 e
