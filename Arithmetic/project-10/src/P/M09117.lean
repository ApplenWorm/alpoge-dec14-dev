import P.M62625
import P.M77746
import P.M67024

namespace w439130.w966260.v534810
open w439130.E.v692232

theorem w198785 {S N S' N' : ℕ} (hS : S ≤ S') (hN : N ≤ N') : w038215 S N ≤ w038215 S' N' :=
  (Function.monotone_iterate_of_id_le w206743 hS N).trans
    (Monotone.iterate (f := w269027) (fun _ _ h => Nat.mul_le_mul (Nat.succ_le_succ h) h) S' hN)

theorem w086891 (S N S' N' : ℕ) (hS : S ≤ S') (hN : N ≤ N') : w279396.w727626 S N (w038215 S' N') := by
  intro p _ hp K _ _ _ ι _ _ dep Q γ h1 h2 h3 h4 h5
  obtain ⟨h, δ, a, b, c, d⟩ := w439130.E.v692232.w727035.w966926 S N p ((w198785 hS hN).trans_lt hp) K ι dep Q γ h1 h2 h3 h4 h5
  exact ⟨h, δ, a, b, c.trans (w198785 hS hN), d⟩

theorem w094842 : w059584 (w443803 w038215) (w978928 w038215) :=
  w550418 w279396.w160492 w279396.w144818 w279396.w284137 w279396.w463631 w279396.w361602
    w249689.v193183 w564485 (v973028.w435389 w645005) w249689.w488786 w249689.w077123
    w249689.w894452 w249689.w345416 w086891

theorem w555989 : w132650 w150123 :=
  w896704 w564485 w249689.w904469 w249689.w985709 w249689.w039898 w249689.w317629 w249689.v975481 w249689.w514579
    w249689.w345416

end w439130.w966260.v534810
