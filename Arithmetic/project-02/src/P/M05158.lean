import P.M33438
import P.M14962
import P.M41330
import P.M08516

namespace w439130.w285463

theorem w267157 : w245319 fun s => ack 19 (s + 5) :=
  w693962 (G' := fun s => ack 19 (s + 5)) w318829 w510766.w430693 (fun _ => le_rfl)
    (fun s n le F E _ _ _ _ _ P u f α S deg a b c => ((w670620 s).1 n le F E P u f α S deg a b c).trans
      (w014367 S le_rfl (Nat.cast_le.2 (ack_mono_left _ (by norm_num)))))
    fun s g n pos le => (((w670620 s).2 g pos).2 n le).1

theorem w639321 : w369725 fun s => ack 19 (s + 5) := w961551 w438591 w267157

end w439130.w285463
