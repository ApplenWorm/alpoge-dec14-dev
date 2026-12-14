module

public import P.M85788
public import P.M22305

@[expose] public section

open Filter
noncomputable section
namespace w920300.w296662.w565755.v084879
open w357961 w357961.w080701

namespace w544697

def w915590 (p m i : ℕ) : w617383 p m ≃ₗ[ZMod (p ^ (m + 1))] w617383 p m :=
  Finsupp.domLCongr (Equiv.swap 0 i)

theorem w554859 (p m i l : ℕ) : w915590 p m i (v663444 l) = v663444 (Equiv.swap 0 i l) := by
  simp [w915590, v663444]

theorem w247222 (p m i : ℕ) : w915590 p m i ∈ w234091 p m := by
  show ∀ᶠ n in atTop, w915590 p m i (Finsupp.single n 1) = Finsupp.single n 1
  filter_upwards [eventually_gt_atTop (max 0 i)] with n hn
  have h0 : n ≠ 0 := by omega
  have hi : n ≠ i := by omega
  have := w554859 p m i n
  simpa [v663444, Equiv.swap_apply_of_ne_of_ne h0 hi] using this

end w544697

open w544697 in
theorem w230255 : w544697 := fun p _ m i =>
  ⟨⟨w915590 p m i, w247222 p m i⟩, fun l => w554859 p m i l⟩

end w920300.w296662.w565755.v084879
