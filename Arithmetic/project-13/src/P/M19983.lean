import P.M23309

section

noncomputable section
namespace w439130
open v896959

section Calculus
variable {α : Type} [Primcodable α] {f g : α → ℕ}
theorem w947723 (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg
theorem w040872 (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg
theorem v100079 (hf : Computable f) (hg : Computable g) : Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
theorem w004186 (c : ℕ) : Computable fun _ : α => c := Computable.const c

end Calculus

end w439130
