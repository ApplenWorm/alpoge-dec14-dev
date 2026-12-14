import Statements.SerreUniformityQuestion
import P.M38520

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

theorem w081103.w685450 :
    @SerreUniformityQuestion.GaloisImages.Points = @_root_.w908563.v819083 ∧
    @SerreUniformityQuestion.GaloisImages.arithmeticAction = @_root_.w908563.v089970 ∧
    @SerreUniformityQuestion.GaloisImages.WithoutComplexMultiplication = @_root_.w908563.w192991 ∧
    @SerreUniformityQuestion.GaloisImages.ContainsSpecialLinear = @_root_.w908563.w524132 ∧
    @SerreUniformityQuestion.GaloisImages.Full = @_root_.w908563.v359527 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem w081103.w118672 (c : ℕ) (h : _root_.w908563.v419420 c) : SerreUniformityQuestion.LargeImageAbove c =
    (type_of% fun F i j W k hW p hp => (@h F i j W k hW p hp).1) := rfl

theorem w081103.cut (c : ℕ) (h : _root_.w908563.v419420 c) : SerreUniformityQuestion.LargeImageAbove c :=
  fun F i j W k hW p hp => (@h F i j W k hW p hp).1

theorem w081103.w765667 : SerreUniformityQuestion.LargeImageAbove (2 ^ 2 ^ 2 ^ 20) := w081103.cut _ w461327.v656763
