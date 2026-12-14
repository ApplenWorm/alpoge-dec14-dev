import P.M56867
import P.M69451

namespace w439130.v262029.w374723.w410618
open w439130.V.w618655 w439130.V.w214750 v126221

theorem w102356 : w341568 := by
  intro A hA
  have h₀ : w767388 A := hA.1
  have w626589 : w332159 A^[99 ^ 0] := (hA.2.2.1 _ fun _ => le_rfl).1.2.2.1
  have ke : w855058 A^[99 ^ 1] w325181 :=
    h₀.w858901 0 fun _ h => w439130.v262029.w374723.w374404.w214765.kernel _ _ h w626589
  have w485201 : w855058 A^[99 ^ 2] w447898 :=
    h₀.w858901 1 fun _ h => w439130.v262029.w374723.w374404.w214765.relative _ _ h (ke.at h₀ 1)
  exact w485201.next h₀

end w439130.v262029.w374723.w410618
