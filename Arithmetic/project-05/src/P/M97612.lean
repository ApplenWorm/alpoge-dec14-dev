module
public import P.M24061
public import P.M62765
public import P.M70427
public import P.M81138
public import P.M65239
public import P.M89250
public import P.M76258
public import P.M32414
public import P.M70504
public import P.M12449
public import P.M83571

@[expose] public section

namespace w439130.w409989.w451509

open w351061 w387988

theorem w148236 {K : ℕ → ℕ} (hK : w320756 K) :
    w062807 (w278045 (K 0)) :=
  w258427 hK w712168 w671244
    w626510

theorem w781445 {K : ℕ → ℕ} (hK : w320756 K) :
    w057618 (w667089 (K 0)) :=
  w202328 hK w712168 w887812

theorem w303791 {K : ℕ → ℕ} (hK : w320756 K) :
    w676085 (w547443 K) :=
  w756943 hK w609465 w259968 w830351
    w688727 w238936

theorem w410902 {K : ℕ → ℕ} (hK : Computable K) :
    Computable (w278045 (K 0)) ∧ Computable₂ (w667089 (K 0)) ∧
      Computable (w547443 K) := by
  obtain ⟨hF, hP⟩ := w798834
  refine ⟨(hF.comp (Primrec.const (K 0)) Primrec.id).to_comp, ?_,
    w973197.2 K hK⟩
  exact (hP.comp (Primrec.pair (Primrec.const (K 0)) Primrec.id)).to_comp

end w439130.w409989.w451509
