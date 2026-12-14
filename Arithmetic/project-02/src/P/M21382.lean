import P.M56867
import P.M76392
import P.M69451

namespace w439130.v262029.w374723.w410618
open w439130.V.w618655 w439130.V.w214750 v126221

namespace w218343

private theorem w476198 {A : ℕ → ℕ} (hA : w546638 A) {n : ℕ} (hn : 0 < n) : v349236 A^[n] :=
  hA.2.2.1 _ fun _ => hA.1.w324033 (i := 1) hn le_rfl

end w218343

open w218343 in
theorem w447652 : w218343 := by
  intro A hA G' hG'
  have hG := hA.1
  have ke : w325181 A^[99 ^ 1] :=
    w374404.w214765.kernel _ _ (hG.w059522 0 fun _ => le_rfl) (w476198 hA (by positivity)).1.2.2.1
  have w485201 : w447898 A^[99 ^ 2] :=
    w374404.w214765.relative _ _ (hG.w059522 1 fun _ => le_rfl) ke
  exact w374404.w214765.push w374404.w519636.w543663 w374404.w519636.expansion _ _
    (hG.w059522 2 fun b => (hG.w111181 (i := 3) (by norm_num) b).trans (hG' b))
    (w476198 hA (by positivity)).1.1 (w476198 hA (by positivity)).2.1 w485201

end w439130.v262029.w374723.w410618
