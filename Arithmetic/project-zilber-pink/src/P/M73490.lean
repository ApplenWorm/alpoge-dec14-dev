import P.M07551
import P.M02356

set_option autoImplicit false

namespace w056784.G
open w228282

theorem w877735 (al : w824166 9) (sz : ∀ g M r 𝔲 (D : v974137 g r M 𝔲) R, v080436 9 g M → w863139 g r M R →
    D.w632472 (w982834 g r) (w299695.E 9 R)) : w865545 := fun g M l =>
  ⟨l.w744622, l.mono (by norm_num) le_rfl, fun r 𝔲 D => ⟨(al g M l r 𝔲 D).1, fun R h => sz g M r 𝔲 D R l h⟩⟩

end w056784.G
