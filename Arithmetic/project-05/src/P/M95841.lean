module
public import P.M70360
public import P.M38845

@[expose] public section

noncomputable section

namespace w439130.w165611

theorem w632785 : w687077 := fun F _ δ f =>
  w594748 F (f.form 0) (f.form 1) δ δ (f.homogeneous 0) (f.homogeneous 1)
    fun x h₀ h₁ => f.coprime x fun e => by fin_cases e <;> assumption

end w439130.w165611
