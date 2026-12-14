import P.M96345
import P.M53254
import P.M83796
import P.M49056
import P.M89826
import P.M42012
import P.M54230

set_option autoImplicit false
noncomputable section
namespace w581521.w243304.w822690
open w581521.w397618 w581521.w397618.w534253 Matrix

theorem v706521 (hc : Lie.w725101) (ce : Lie.w264051) (cn : w964983.w731612) (w130284 : v783488.w832119) (w457948 : v783488.v824674) (w924829 : F.w311857) (w599009 : F.w997614) (w059456 : F.w406020)
    (w858088 : F.w600746) (w187008 : w581521.w701186.w978799) (a2 : w810138.F.w410957) (wo : v783488.w580855) (wz : w234091.w023450) (w732350 : w234091.w563233) (sl : w964983.w388141) (du : F.w982208)
    (w899098 : v568754.w950072) (w603763 : v568754.w812411) (pc : w234091.w516496) (hk : w234091.w678707) : v132643.G.w947202 :=
  ⟨hc, ce, cn, w130284, w457948, w924829, w599009, w059456, w858088, w187008, a2, wo, wz, w732350, sl, du, w899098, w603763, pc, hk⟩
theorem w404101 (c : w240050.w838718) (h : ∀ S, w933418.w588762 S) : w572068.w820824 := fun D C => by
  classical
  obtain ⟨S, rfl⟩ : ∃ S : w911996, S.C D = C := ⟨⟨Function.update (fun D => (c D).some) D C⟩, by simp⟩
  obtain ⟨N, w314287, a⟩ := h S D D
  exact ⟨N, w314287, fun p hp nd V _ lt => (a p hp nd ⟨V, lt⟩).2.1⟩
theorem w336430 (w109143 : w810138.F.w410957) (w059456 : F.w406020) (w858088 : F.w600746) (S : w911996) : w464112.w653736 S := fun D c 𝔱 T o m b is => by
  have le : D.v804134 c ≤ 𝔱 := sInf_le b.1.2
  have cm : D.w296332 c := ⟨b.1.1, Submodule.span_eq_bot.2 (by
    rintro _ ⟨a, ha, a', hb, rfl⟩; exact (b.2.1 a).1 (le ha) a' (le hb))⟩
  obtain ⟨a, e, h, -⟩ := is.w644741
  obtain ⟨s, h⟩ := h (o.sec c)
  have t : w933418.v159054 (D := D) (D' := D) 1 c = c := by rw [w933418.v159054, Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]
  rw [(o.sc c b.1.1).1, t] at h
  by_cases z : ∀ i, T.ev (o.sec c) (m.z i) = 0
  · exact ⟨_, (o.sc c b.1.1).1, fun i => z i ▸ zero_mem _⟩
  obtain ⟨i, n⟩ := not_forall.1 z
  refine ⟨(Units.mk0 _ n)⁻¹ • o.sec c, ((o.im.2 _ _).2 ⟨_, rfl⟩).symm.trans (o.sc c b.1.1).1, fun l => ?_⟩
  have := m.w617143 l (Units.mk0 _ n)⁻¹ (o.sec c)
  simp only [pow_one, Units.val_inv_eq_inv_val, Units.val_mk0] at this
  rw [this, inv_mul_eq_div, h l, h i, mul_div_mul_left _ _ (left_ne_zero_of_mul (h i ▸ n)), ← Finset.prod_div_distrib]
  exact prod_mem fun j _ => w581521.w234091.v747052.w183156 w109143 w059456 w858088 _ three_pos dvd_rfl cm _ _

end w581521.w243304.w822690
