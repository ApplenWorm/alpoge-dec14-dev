import P.M54152
import P.M06189
import P.M56635
import P.M54977
import P.M18682
import P.M89640
import P.M84024
import P.M76973
import P.M44228
import P.M32525
set_option autoImplicit false
noncomputable section
namespace w056784.L
open w810138 w228282 w228282.w205746
theorem w606240 (h : w130799) : w642562.w551820 := I.w441918 h.h0 h.h1 w557246.w672100 I.w419095 h.nz
theorem w437703 (x : Ext) (h : w130799) : w870040 :=
  have w975834 := w818781.w076510 w556393.w653873
  w461593 x h.h0 h.h1 (w557246.w516914 x h.h0 h.h1 h.w983981) (w899773.w751347 h.h0) (w557246.w894644 h.nz x h.h0 h.h1 h.w983981 (w580425.w125000 x.fr.w831488))
    (w787881.w808203 w975834) (w022702 x) (w060591 x) (w433351 w556393.w653873 x.w222759.1 x.w222759.2.1) (w156046 x h.h0 h.h1 (w606240 h) h.w983981 w517357 h.pt
      (w826329 (w230523.v414535 w230523.w468026)) (w425735 h.h0 h.h1 (w606240 h) h.w570428 h.nz h.w182631 (w589631 h.h1 h.p1 h.w087246) h.w358612)
      (w381412 x.fr w299695.w201251) (w215510 x) (w664589.w444029 x.fr.w229907 w975834))
theorem w499476 (go : w638137) {g M : ℕ} (l : v080436 6 g M) : w164232 g M (w299695.E 95 M) :=
  ⟨(go g M l).pure.1.1, (go g M l).low, ⟨_, _, (go g M l).good⟩,
    _, _, (go g _ (l.v375454 (pow_pos l.1 2) (dvd_pow_self M two_ne_zero))).good⟩
theorem w313392 (x : Ext) (h : w130799) (go : w638137) : w727173 := by
  intro g M l r R w785716 T k _ y hy
  obtain ⟨c, b, lc⟩ := w437703 x h g M _ (w499476 go (l.mono (by norm_num) le_rfl)) r R w785716.1 ((Nat.le_add_left r g).trans w785716.2)
  refine (lc T k y hy).imp fun N a => ⟨a.1, a.2.trans (pow_le_pow_right₀ ?_ (w299695.up b))⟩
  have : 0 ≤ w642562.ht y := div_nonneg (Finset.sum_nonneg fun i _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)]
theorem w818671 (x : Ext) (h : w130799) (go : w638137) {g M : ℕ} (l : v080436 6 g M) : w642562.w603488 g M := fun r =>
  (w437703 x h g M _ (w499476 go l) r _ (Nat.le_add_right _ r) (Nat.le_add_left r _)).imp fun _ a => a.2
end w056784.L
