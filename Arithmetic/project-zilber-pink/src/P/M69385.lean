import P.M03748

set_option autoImplicit false
namespace w993654
open w399838 w399838.J w494587
theorem w695530 (h : w386345.w632332) {P : Prop} (k : ∀ F, w290201 F → w561525.w866334 F → P) : P :=
  have o : v790910 := ⟨h⟩
  (w801752 (w039236 o)).elim fun S n => use 14 fun F e g l => k (w733626^[900] F)
    ⟨⟨w115076.at g l 900, w157386 e 900⟩, w039236 o, (w861929 o).at g l 900, (w903121 o S n).at g l 900, (w378881 o S n).at g l 900⟩
    ((w671738 o).at g l 900)
end w993654
