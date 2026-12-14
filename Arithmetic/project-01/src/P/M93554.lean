import P.M54382
import P.M30395
import P.M61476
import P.M02075
import P.M19670
import P.M54587
import P.M73299
import P.M39912
import P.M22002
import P.M51844
import P.M00759
import P.M99727
import P.M81841
import P.M94383
import P.M95024
import P.M98650
import P.M12849
import P.M18412
import P.M75248
import P.M74552
import P.M78514
import P.M63370
import P.M34384
import P.M37245
import P.M06822
import P.M51623
import P.M62478
import P.M91911

namespace w439130.V.v817492
open w439130.V.w618655 w439130.V.w618655.v477383

theorem w284037 : w627152 :=
  ⟨w627152.w252161, w627152.w262877, w627152.w494228,
    w627152.w576739, w627152.w372455, w627152.w385462,
    w627152.w056466, w627152.w711094, w627152.w170295,
    w627152.w169941, w627152.w498749, w627152.w244359⟩

theorem w666487 (a : ℕ) : w686262 a (v538031 a 6) fun _ => True := by
  have up : ∀ i j, i < j → v155653 a (v538031 a i) (v538031 a j) := fun _ _ h => w647303 w862930 h
  have leaf : ∀ {P}, w426908 P → ∀ j, P (v538031 a (j + 1)) := fun h j => h a _ _ (up 0 _ j.succ_pos)
  have w609506 : ∀ b Q, v538031 a 2 (b + Q) ≤ (Q + 2) ^ v538031 a 2 b := fun b Q => by
    have := w501006 a (9 ^ 2 - 1) b Q
    rwa [Nat.sub_add_cancel (by norm_num)] at this
  have s := w284037
  have wi := w447963 a _ _ (up 1 2 (by norm_num))
    (leaf (w359745 w873140.w794403 w054233) 0)
  have st := w054273 a _ _ (up 2 3 (by norm_num)) w609506 wi (leaf s.algebra 1) (leaf s.short 1)
    (leaf s.w156835 1)
  have w845128 := w082065 a _ _ (up 3 4 (by norm_num)) (leaf s.w378697 2) (leaf s.w156835 2) st
  have w425014 := w548007 a _ _ (up 4 5 (by norm_num)) w845128 (leaf s.merge 3) (leaf s.w215121 3)
    (leaf s.input 3) (leaf s.w156835 3) (leaf s.height 3)
  have w723876 := w305945 a _ _ (up 0 1 (by norm_num))
  have de := w822218 a _ _ (up 2 5 (by norm_num))
    (w969231 a _ _ (up 1 2 (by norm_num)) w723876)
  exact w409289 w878301 a _ _ (up 5 6 (by norm_num)) (leaf s.weights 4) (leaf s.base 4) de w425014

theorem w984370 (clear : v621234.w309416) (elim : w846084.w711835) (a : ℕ) :
    w727102 a (v538031 a 3) :=
  w084572 clear elim a _ _ (w647303 (i := 0) w862930)

end w439130.V.v817492
