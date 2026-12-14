import Statements.TorsionConjecture
import P.M29306

namespace w200431

open Module

theorem w685450 :
    @TorsionConjecture.AbelianSetting.Algebraic = @_root_.w630365.v864631 ∧
    @TorsionConjecture.AbelianSetting.Ground = @_root_.w630365.w186652 ∧
    @TorsionConjecture.AbelianSetting.specMap = @_root_.w630365.w756521 ∧
    @TorsionConjecture.TorsionPoints.bound = @_root_.w872523.bound ∧
    @TorsionConjecture.TorsionPoints.IsCM = @_root_.w872523.w974330 ∧
    @TorsionConjecture.TorsionPoints.CMFieldProperties = @_root_.w872523.w731238 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

noncomputable def w093495 {F : Type} [Field F] (A : TorsionConjecture.AbelianSetting.AbelianVariety F) : _root_.w630365.w864268 F where
  toGrp := A.toGrp
  proper := A.proper
  integral := A.integral

noncomputable def w885852 {F : Type} [Field F] (A : _root_.w630365.w864268 F) : TorsionConjecture.AbelianSetting.AbelianVariety F where
  toGrp := A.toGrp
  proper := A.proper
  integral := A.integral

theorem inverse {F : Type} [Field F] :
    (∀ A : TorsionConjecture.AbelianSetting.AbelianVariety F, w885852 (w093495 A) = A) ∧
      ∀ A : _root_.w630365.w864268 F, w093495 (w885852 A) = A :=
  ⟨fun _ => rfl, fun _ => rfl⟩

def Clause : Prop := ∀ g d (K : _root_.w630365.w186652) [NumberField K] (A : _root_.w630365.w864268 K),
  finrank ℚ K ≤ d → A.v931964 ≤ g → _root_.w872523.w490614 (_root_.w872523.bound g d) A

theorem w900578 : TorsionConjecture.Torsion ↔ Clause :=
  ⟨fun h g d K _ A => h g d K (w885852 A), fun h g d K _ A => h g d K (w093495 A)⟩

theorem w568608 (h : _root_.w872523.v227629) : Clause :=
  fun g d K _ A hd hg => (h g d K A A hd hg hg).2.2.2.2.1

theorem iff : TorsionConjecture.Statement ↔ (Clause ∧ (type_of% @w872523.w395860)) :=
  and_congr w900578 Iff.rfl

theorem w765667 : TorsionConjecture.Statement :=
  iff.2 ⟨w568608 w872523.w196243, w872523.w395860⟩

end w200431
