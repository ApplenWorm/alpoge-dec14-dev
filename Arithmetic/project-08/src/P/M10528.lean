module
public import P.M63409
public import P.M10717

@[expose] public section

namespace w387988

open w351061 w875162

theorem w165380 (hκ : w447816) (hρ : w884543) (hM : w308295)
    (hL : w984305) (hI : w188075) (hC : v287046) (hT : w334250)
    (hE : w726007) (hG : w516882) (hχ : w026628) (hV : w562987)
    (hF : w491819) (hP : w746386) (hB : w756843) (hW : w170134)
    (hU : w412508) (hA : w352182) (hθ : w223695) (hN : w330697)
    (hR : w682324) (loop : w419614) (change : w954536) (basis : w293809)
    (group : w113605) (ratio : w959810) : w956258 ∧ w339591 :=
  have hg := hG hC hT hM group basis
  ⟨hg, hR (hθ hκ hρ hM (hI hL) hC hE hg (hF (hV hχ) hM (hI hL)) (hP loop change basis hg hκ hρ hE)
    (hA hB hW hU)) (hN ratio basis change hg hκ hρ hE)⟩

theorem w258123 (hS : w652378) (hM : w791783) (hN : w770798)
    (hE : w831160) (hI : w014913) (hΛ : w925277) (hH : w414399)
    (hC : w293751) (hD : w294324) (hV : w985231) (hR : w003172)
    (hF : w040766) (hP : w763427) (w513829 : w542315) (hL : w704303)
    (strip : w955934) (w739387 : w680348) (w041279 : w549608) (box : w596909)
    (hA : w283222) (zero : w470843) (w405995 : w778656) (short : w023566)
    (group : w113605) (basis : w293809) (dichotomy : w912795)
    (dickson : w634010) : w482588 :=
  have hd := hD group short hH hI (hC w405995 group short hΛ hH)
  hE (hM w405995 group basis (hS dichotomy dickson))
    (hL hΛ short hd (hV hH hd) (hF hR hΛ) (w513829 hP hd) (hA strip w739387 (w041279 hΛ) box) zero) hN

theorem w113128 (hS : w311023) (hI : w212785)
    (hF : w731494) (hE : w482588) (A : ℕ → ℕ) (hA : ∀ d, w588642 d (1 / 100) (A d)) :
    w716228 (fun d D => w266255 (10 ^ 700) 120 d (A d) D) ∧
      w856922 (w266255 (10 ^ 700) 120 1 (A 1) 1) :=
  hS hI hF _ _ A (le_trans (by norm_num : 360 ≤ 10 ^ 3) (Nat.pow_le_pow_right (by norm_num) (by norm_num)))
    (by norm_num) hE.1 hA

end w387988
