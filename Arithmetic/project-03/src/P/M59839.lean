import P.M21545
import P.M85133

namespace w439130.v447140.v804606

noncomputable def w981212 (N M : ℕ) : ℕ :=
  w692589 (w710467 (w645805 w407521) w331184) w645293 N M

private theorem w217561 :
    Computable fun q : ℕ × ℕ × ℕ => w710467 (w645805 w407521) w331184 q.1 q.2.1 q.2.2 :=
  (w064232 _ w331184 (w552131 _ w780964)
    w409282).of_eq fun _ => rfl

private theorem w076162 : Computable fun q : ℕ × ℕ => w645293 q.1 q.2 :=
  (Primrec.nat_mul.to_comp.comp (Computable.const 2)
    (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp Computable.snd Computable.snd)
      Computable.snd)).of_eq fun p => by simp only [w645293]; ring

theorem w873792 :
    w619953 w558593
      (w315025 (w710467 (w645805 w407521) w331184) w645293) :=
  w197150 _ _ w933479 w555761

theorem w553258 : w859300 w981212 :=
  w129356 _ _ w933479 w555761

theorem w746035 : Computable₂ w981212 :=
  (w969478 _ _ w217561 w076162).2.2

theorem w096055 : w012189 :=
  ⟨w981212, w746035, w553258⟩

theorem w633003 : w903774 :=
  w569129 w623125 _ w746035 w553258

theorem w094446 : w328611 := by
  have hc := w969478 _ _ w217561 w076162
  exact w933520 w623125 _ _ hc.1 hc.2.1 w873792

end w439130.v447140.v804606
