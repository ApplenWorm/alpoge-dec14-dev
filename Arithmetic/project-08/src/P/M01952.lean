import P.M00775
import P.M40608
import P.M60974

open MvPolynomial Finsupp
noncomputable section
namespace w439130.w846084

theorem w701910 : w917105 := by
  intro hc l
  have hpc : E.v692232.w215511 (E.v692232.w929975 + 2) (E.v692232.w053105 l) l :=
    E.v692232.w727035.w784449 _ _ _ (E.v692232.w727035.w162354 2 3 _ _ _ (E.v692232.w727035.w128818 2 4 E.v692232.w932599 E.v692232.w591178
      (by norm_num [E.v692232.w932599]) (by norm_num [E.v692232.w932599, E.v692232.w591178]) l))
  refine hc (E.v692232.w929975 + 2) (E.v692232.w053105 l) l (Nat.succ_pos _) fun p _ K _ _ _ r hr => ?_
  exact hpc p K r _ hr (by nlinarith)

end w439130.w846084
