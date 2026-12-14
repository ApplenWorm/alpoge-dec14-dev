import P.M40368
import P.M74800
import P.M21137

set_option autoImplicit false
namespace w837530.R
open w581521 w399838 w399838.w693945
theorem w924218 (w133764 : ∀ (S : w911996) D, H.w170503 (S.C D)) (w888608 : w399838.H.w444038) (w570589 : w289185) {F : ℕ → ℕ} (g : w265480 F) {S : w911996}
    (h : ∀ D R, w224615 D R → w399838.H.w231743 S D (F R)) : w269973 (w733626 F) S := fun D R s a a2 y y' k _ ξ p q => by
  have i := h D R s
  have w774495 := i.w833574.w641148
  have u : F R ≤ A 20 (F R) := v381367 le_rfl
  obtain ⟨ζ, al, z, e, m, b, w942729⟩ := w888608 D _ _ w774495 i.r i.cl i.w942729
  obtain ⟨c, l, w⟩ := v687841 (i := 380) (w570589 S D ζ _ m ⟨i.w833574.up u, z, ⟨w641148 w774495, i.r.trans u, al, w399838.H.w769968 i.cl u⟩, w702372 i.w222759, w702372 i.w596958, e⟩
    (w133764 S D) (b.trans u) (w702372 w942729))
  have := pow_le_pow_right₀ (one_le_two.trans a2) (l.trans (w620359 g (by decide)))
  exact (w a a2 y y' k ξ p q).imp (H.U.w259692 · this) (w175273.R.C.w322135 · (fun _ => id) (add_le_add le_rfl this))
end w837530.R
