import P.M45289
import P.M48221

set_option autoImplicit false

namespace w675311.E
open w419881.w351627 w367924

theorem w687302 : w806945 → w813794 := fun f =>
  have K := f.tow032377
  ⟨fun _ _ _ _ v => ⟨fun _ => w388578 K, fun _ => w443216 K,
    fun _ _ a b => ⟨w582676 K a b, w153602 K a b, w987003 K a b, fun _ => w486418 K a, fun _ => w130823 K v a⟩, fun _ _ => w960483 K v f.more,
    fun _ _ _ _ t h => ⟨w752326 K v t h, w002124 K v t h, fun _ => w366505 K v t h, fun _ _ _ => w073996 K v t h⟩⟩,
  fun _ _ _ _ t _ G n h => ⟨w157937 K (w616670 K n) t h, fun c hc =>
    w073996 K (G' := fun a (u : (Fin (c a) → _) × (Fin (c a) → _)) => v015178 (G a) u.1 u.2) (w616670 K n) t h (w720622 K (w616670 K n) h f.more hc)⟩⟩

end w675311.E
