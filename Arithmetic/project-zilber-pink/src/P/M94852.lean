import P.M34877
import P.M83979
import P.M32620

set_option autoImplicit false
namespace w837530.w678882
open w581521 w175273 w175273.w892357

theorem w492887 (a : w481439) (y : w037870) (d : w262357) (w914363 : w918180) (al : w809032) : w995626 := fun g => w228282.w143928.mono (w228282.w143928.v873474 (a.b.w043067 g)
    (w228282.w143928.v873474 (w914363 g) (w084031 a d w914363 al g))) fun M M0 ⟨⟨c, w085098, w113447⟩, w914363, a0⟩ w654583 r B κ _ θ 𝒯 b => by
  have w841755 := a.b.w860498 g r M c w085098 w113447
  obtain ⟨⟨w942810, w457948⟩, -⟩ := a.b.w409611 g r M c w085098 w113447
  obtain ⟨𝒟, -⟩ := w056784.v542856.w775107 a.l.w556812 w841755 w457948
  obtain ⟨w111452, w097175⟩ := (w914363 r ⊥ 𝒟 w654583 B κ θ 𝒯 b).1
  refine ⟨⟨M0, w654583, ⟨c, w085098, w113447⟩, 𝒯, b⟩, ⟨w111452, w097175⟩, fun x m z m' => ⟨fun ⟨s, s0, e⟩ => ?_, ?_⟩, a0 r ⊥ 𝒟 w654583 B κ θ 𝒯 b⟩
  · obtain ⟨k, n⟩ := Function.ne_iff.1 (w097175.ne z m')
    obtain ⟨n1, w570428⟩ := mul_ne_zero_iff.1 n
    obtain ⟨w074350, w809400⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul ((congrFun e k).symm.trans_ne n))
    obtain ⟨γ, u, e1⟩ := w841755.sep _ m.1 _ m'.1 ⟨_, div_ne_zero (mul_ne_zero s0 w809400) w570428, funext fun i =>
      (eq_div_of_mul_eq w570428 (congrFun e (i, k.2))).trans (by simp only [w228768, Pi.smul_apply, smul_eq_mul]; ring)⟩
    obtain ⟨δ, v, e2⟩ := (b.sep _ m.2 _ m'.2).1 ⟨_, div_ne_zero (mul_ne_zero s0 w074350) n1, funext fun i =>
      (eq_div_of_mul_eq n1 ((mul_comm _ _).trans (congrFun e (k.1, i)))).trans (by simp only [w228768, Pi.smul_apply, smul_eq_mul]; ring)⟩
    exact ⟨γ, u, δ, v, x, rfl, Prod.ext e1 e2⟩
  · rintro ⟨γ, u, δ, v, _, rfl, rfl⟩
    obtain ⟨s, s0, e⟩ := ((w841755.mem γ).1 u).2 _ m.1
    obtain ⟨t, t0, e'⟩ := (b.sep _ m.2 _ m'.2).2 ⟨δ, v, rfl⟩
    exact ⟨s * t, mul_ne_zero s0 t0, funext fun i => (congrArg₂ (· * ·) (congrFun e i.1) (congrFun e' i.2)).trans (mul_mul_mul_comm _ _ _ _)⟩
end w837530.w678882
