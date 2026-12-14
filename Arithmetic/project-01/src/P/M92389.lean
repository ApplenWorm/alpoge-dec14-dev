import P.M72022
set_option autoImplicit false

namespace w740347.w886707
open MvPolynomial IntermediateField Filter w955610 E291425 ENNReal
noncomputable section

theorem v609327 : w404137 := fun σ _ c h =>
  (σ.v930599 (fun n i t => ∀ m ≤ n, c m i t) (fun _ _ _ _ l a m b => a m (b.trans l)) h).imp fun _ a n =>
    (a n).mono fun _ b => b n le_rfl

end
end w740347.w886707
