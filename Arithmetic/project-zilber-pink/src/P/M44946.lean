import P.M49093
import P.M48986
import P.M83926

set_option autoImplicit false
namespace w399838.w020585
open w581521

theorem exit (kf : K.w663842) (w733006 : w693945.w529003) (sg : w149537) {F : ℕ → ℕ} {S : w911996} (f : w417289 S) (g : w265480 F) (lc : w682172.w001338 F) (i : X.w615816 F S)
    (e : X.w881677 F S) : w651187.w415423 (w733626 F) S := fun D U₀ R h => by
  have i := i D U₀ R h
  obtain ⟨-, _, _, ⟨s, -⟩, -⟩ := h
  exact (w880383 kf w733006 sg f g lc D U₀ _ (le_trans (w693945.w641148 s.1) (g.le R)) i (e D R s)).imp fun _ p =>
    ⟨p.1.trans_eq (Function.iterate_succ_apply F 98 R).symm, p.2⟩
end w399838.w020585
