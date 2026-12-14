module
public import P.M96927

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606

theorem w326956 : w174042 := by
  intro hB K _ _ a i
  rw [hB.1 K (a ^ i), hB.1 K a, Height.logHeight₁_zpow, Nat.cast_natAbs,
     Int.cast_abs, mul_div_assoc]

end w439130.v447140.v804606
