import P.M63038
import P.M31416
set_option autoImplicit false
namespace w258468.w329800.S
open Set IntermediateField
theorem w532554 (w269440 : w803620.w642110) (w102785 : w803620.w866873) (w500014 : w803620.w485410) (sub : w803620.w456900) (w384715 : w803620.w860388) : w258468.S.w164187 := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j _ fg fr π ρ σ _ _ _ β i p η w w' top le n w465623 w173738 _ gt
  have : IsScalarTower k (adjoin F (range w')) L := .of_algebraMap_eq fun _ => rfl
  exact v146156 w269440 w102785 w500014 sub w384715 fg fr top (fun P e => RingHom.mem_ker.1 (le (RingHom.mem_ker.2 e))) (w803620.w023148.gen w')
    (fun O u m h o => v500975 u m β (fun l => h (i (some o) l)) (fun l => h (i none l)) n) w465623 (fun q => w173738 (q.map' (f := (adjoin F (range w')).val) Subtype.val_injective)) gt
end w258468.w329800.S
