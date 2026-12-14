import P.M76466
import P.M70808
import P.M31929
import P.M08422
import P.M59019
import P.M52317
import P.M29385
import P.M16310
import P.M74506
import P.M50339
import P.M44333
import P.M27009

set_option autoImplicit false
namespace w581521.v405338

theorem w556574 (v : w579524) (ch : v568754.w832119) (zp : w789668) (w040329 : ∃ S, w650551 S) : w042809 :=
  all v (w664428.v892529 v.w456038 v.w475049 v.w595371) (w474055.w367446 v.w109143 v.a2 v.n1 v.w595371 v.w303567 v.p2 v.w042049 v.w734003) (w474055.w511153 v.n1) (w472507.w225675 v.lv v.ho v.nu)
    (w472507.w318025 v.lv v.fr v.ho) w472507.w279251 (w472507.w125672 v.w924829 v.w497427 v.w485162 v.w811016 v.w883369 v.w942729) (w474055.w074208 v (v568754.w879371 v.lv ch v.ho v.nu))
    (w664428.v957260 v) (w554172 v.n1) (w472507.w498266 v (w472507.w318025 v.lv v.fr v.ho)) zp w040329
theorem finiteness (v : w579524) (ch : v568754.w832119) (zp : w789668) (w040329 : ∃ S, w650551 S) : v949511 := fun n L J Γ m a =>
  ⟨w040329.elim fun _ => w154299 (D := ⟨n, L, J, m⟩) v a (w472507.w225675 v.lv v.ho v.nu) (w472507.w318025 v.lv v.fr v.ho) w472507.w876657,
    w852761 (D := ⟨n, L, J, m⟩) v a (w556574 v ch zp w040329 n L J Γ m a).2.2.2.1,
    w671018 v zp (w441847 (D := ⟨n, L, J, m⟩) v a)⟩

end w581521.v405338
