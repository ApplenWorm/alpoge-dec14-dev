import P.M98206
import P.M05632
import P.M58490
import P.M77176

namespace w217432.w450817

open Height NumberField Polynomial Module IntermediateField w711555

theorem v100079 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n ^ g n := w043436.to_comp.comp hf hg

theorem w947723 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n + g n := Primrec.nat_add.to_comp.comp hf hg

theorem w040872 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n * g n := Primrec.nat_mul.to_comp.comp hf hg

end w217432.w450817
