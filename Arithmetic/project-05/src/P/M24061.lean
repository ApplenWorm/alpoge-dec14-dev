module
public import P.M65462
public import P.M75014

@[expose] public section

namespace w439130.w409989.w451509

open w351061 w387988

theorem w708362 {K : ℕ → ℕ} (hK : w320756 K) : w481361 1 (K 0) := by
  simpa using hK 0

theorem w258427 {K : ℕ → ℕ} (hK : w320756 K)
    (h₁ : w145154) (h₂ : w461056) (h₃ : w736448) :
    w062807 (w278045 (K 0)) :=
  h₃ h₁ h₂ (K 0) (w209091 one_pos (w708362 hK))

theorem w202328 {K : ℕ → ℕ} (hK : w320756 K)
    (h₁ : w145154) (h₂ : w165134) :
    w057618 (w667089 (K 0)) :=
  h₂ h₁ (K 0) (w381997 one_pos (w708362 hK))

theorem w756943 {K : ℕ → ℕ} (hK : w320756 K)
    (h₁ : w502391) (h₂ : w056118) (h₃ : w436362)
    (h₄ : w025231) (h₅ : w171172) :
    w676085 (w547443 K) :=
  h₅ K (h₄ h₁ h₂ h₃ K fun k _ => w819944 (by positivity) (hK (k - 1)))

end w439130.w409989.w451509
