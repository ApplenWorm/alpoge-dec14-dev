import P.M91209
import P.M96859

set_option autoImplicit false
namespace w341306
open MvPolynomial

theorem w596812 : w101886 → w799124 → w740875 := by
  intro fb w510753 n d N s e k K _ _ _ _ x g F hd hx _ hF hs hm
  have : CharZero k := (algebraMap k ℂ).charZero
  have key := w108164.w963742 e x (fun l => aeval x (g l)) hx
  obtain ⟨p, m, τ, f, h, h1, h2, h3, h4⟩ := fb n d k K F _ hd hF hs (w108164.w900893 e x fun l => aeval x (g l))
    fun T hT O hO w382930 => hm O hO ((key O).1 ⟨T, hT, w382930⟩)
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact Or.inl ⟨h, fun α => w108164.w046219 _ _ (h3 α)⟩
  refine Or.inr ⟨p, m, τ, fun i => f * v122109 τ i, hp, (w510753 k K p m τ f).1 h1 h2, fun i O hO => ?_⟩
  obtain ⟨ρ, h5, w911673⟩ := h4 O hO
  obtain ⟨t, c, z, h7, w376869, w004267⟩ := (w510753 k K p m τ (f * v122109 τ i)).2 O _ ρ hO h5 (w911673 i)
  exact ⟨t, c, z, h7, fun a e i => ⟨(w376869 a e i).1, fun hb => (w376869 a e i).2 ((key O).2 hb)⟩, w004267⟩

end w341306
