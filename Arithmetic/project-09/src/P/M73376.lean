import P.M37641
import P.M09139
import P.M96520
import P.M72905
import P.M35271
import P.M51526
import P.M89411
import P.M34122
import P.M82384
import P.M60107
import P.M77621
import P.M25468
import P.M79664
import P.M39539
import P.M61878
import P.M46577
import P.M33063
import P.M68078
import P.M13257
import P.M98733
import P.M76159
import P.M88644

namespace w439130.w824234

open V.w052580 V.w618655

theorem w347299 : w323431 := w175587 w545722 w071427

theorem w590671 : w717639 := w912455 w545722 w347299

theorem w350089 : w032250 := w897952 w545722 w347299 w590671

theorem w751228.mono {G G' : ℕ → ℕ} (h : w751228 G) (le : ∀ g, G g ≤ G' g) : w751228 G' :=
  fun g P T m f a b c d e i j k l F _ _ y s => (h g P T m f a b c d e i j k l F y s).imp
    (Exists.imp fun H p => ⟨p.1, (w951798 _ Unit _ _ H H).1 (le g) p.2.1, p.2.2⟩) fun p =>
      p.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le _))
        (add_nonneg zero_le_one ((Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm)))

theorem w023045 {k : ℕ} (bound : w751228 fun g => ack k (g + 5)) (log : w520654)
    (basis : w394570) (w382262 : w892421) (model : w960877) : v587365 :=
  have dual := w180213 w545722 basis
  have clear := w290712 w545722
  w050920 ⟨_, computable₂_ack.comp (.const k) (Primrec.nat_add.comp .id (.const 5)).to_comp,
      fun _ _ h => ack_mono_right k (Nat.add_le_add_right h 5), bound⟩ w951798 w071427
    (w954971 w545722 w951798 w347299 w071427) w734926
    (w192296 w545722 w951798 w347299 w071427 w590671 w350089 clear
      (w909081 w545722 w347299 w071427 w590671 w350089 clear)
      (w278528 w347299 w590671 w350089)
      (w109872 w545722 w951798 w347299 log dual)
      (w664822 w545722 dual (w372815 w382262 model))
      (w959385 w545722) (w060208 w545722))

end w439130.w824234
