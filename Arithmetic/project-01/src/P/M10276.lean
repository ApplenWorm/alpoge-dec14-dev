import P.M10298
import P.M69913
set_option autoImplicit false

theorem w249175.P.row (w661475 : w249175.w573538) (w626225 : w249175.w392073) : w249175.w275434 := fun _ _ _ _ _ _ _ _ _ _ _ _ m =>
  m.tor.exact.elim fun L h ν a b hb => w249175.P.w230929.v537254 w661475 w626225 (m.ext L h) m.cut m.le.1 ν a b hb
