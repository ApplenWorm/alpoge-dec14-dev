import P.M96979
import P.M95820

set_option autoImplicit false
noncomputable section
namespace w581521.H.w858420
open Matrix
open scoped IntermediateField

theorem w606828 : w334258 := by
  intro D C ζ z σ c₀ x h x' h' n0 s e
  obtain ⟨⟨x₁, u, m, w991243⟩, k⟩ := (C.ex 3 σ three_pos dvd_rfl (IntermediateField.adjoin_induction ℚ
    (p := fun a _ => σ a = a) (fun a (h : a = ζ) => h ▸ s) (fun a => map_ratCast σ a) (fun a b _ _ p q => by rw [map_add, p, q])
    (fun a _ p => by rw [map_inv₀, p]) (fun a b _ _ p q => by rw [map_mul, p, q]) z.2)).imp_left (· x h)
  obtain ⟨-, h₁, t, t0, ht⟩ := k x x₁ u m w991243
  simp only [w810138.F.v343061, map_div₀] at e
  have n1 := (map_ne_zero σ).2 n0
  have w570428 : C.θ 3 x' c₀ ≠ 0 := fun q => one_ne_zero ((div_self n1).symm.trans ((e c₀).trans (by rw [q, div_zero])))
  obtain ⟨γ, g, rfl⟩ := ((C.base 3 three_pos dvd_rfl).1.sep x₁ h₁ x' h').1 ⟨C.θ 3 x' c₀ / σ (C.θ 3 x c₀) / t,
    div_ne_zero (div_ne_zero w570428 n1) t0, funext fun c => by
      rw [ht, smul_smul, div_mul_cancel₀ _ t0, Pi.smul_apply, smul_eq_mul, div_mul_comm, e c, div_mul_cancel₀ _ w570428]⟩
  exact ⟨_, ((w234091.v674970 D (w234091.w964141 C) σ x x₁ u m).2.2.1 γ g).1⟩

theorem w222759 (w526082 : w790329) : w878357 := by
  intro D C
  have b := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨𝒞, f, h, -⟩ := b.low
  choose K K0 hK using w526082 D _ _ _ b
  obtain ⟨c, hc⟩ := (f.image fun a => K a * (1 + K a)).bddAbove
  refine ⟨c, fun y m Y w279962 e => ?_⟩
  obtain ⟨γ, g, a, ha, s⟩ := h y m
  obtain ⟨t, t0, ht⟩ := (b.sep y m _ s.choose_spec.2.choose_spec.2.1).2 ⟨γ, g, rfl⟩
  have k := (hK a _ s).2
  simp only [w987572, ht, Pi.smul_apply, norm_smul, mul_div_mul_left _ _ (norm_ne_zero_iff.2 t0)] at k
  have p := K0 a
  have l := Real.exp_le_exp.1 ((e.trans (k.trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp _)) (Real.exp_pos _).le))).trans_eq (Real.exp_add _ _).symm)
  refine ⟨γ, g, ((div_le_iff₀' p).1 (show _ ≤ (1 + K a) * (1 + Y) by nlinarith [mul_nonneg p.le w279962])).trans ?_⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc ⟨a, ha, rfl⟩) (by linarith)

end w581521.H.w858420
