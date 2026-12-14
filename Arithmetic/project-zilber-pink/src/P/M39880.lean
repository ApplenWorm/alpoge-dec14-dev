import P.M75002
import P.M54767
import P.M44305

set_option autoImplicit false
namespace w837530.w695462
open w056784.C w299695 w299695.P

theorem w721814 (w664351 : w878967) (w075181 : w230998) (w410163 : w914625) (adj : w243231) (w055909 : w844193) (w104990 : v208488) (ch : w722121) (w620623 : w496632) (nz : w070671) (coe : w264051)
    (w077239 : w875138) (w628094 : w394847) (lim : w719631) : w837530.C.w746444 := fun g r a M b R w113447 hb hr => by
  have w669257 : 65536 ≤ R := w113447.w641148.mono hb
  obtain ⟨I, w674330, w399631, L, Y, z, s, h1, h2, h3, h4, h5, w911673, h7⟩ := w923332 w664351 w075181 w410163 adj w055909 w104990 ch w620623 nz coe w077239 w628094 lim w113447 hb hr
    (B := w399838.A 9 R) ((w837530.w978724 (by omega) (by omega)).trans (w837530.w599283 (m := 1) (by norm_num) R))
  exact ⟨I, w674330, w399631, L, Y, z, s, h1, w399838.v999912.w615762.w461929 h2 (by norm_num), h3, h4, h5,
    fun p hp => w911673 p ⟨hp.1, p, hp, fun i j => by simp⟩, h7⟩

end w837530.w695462
