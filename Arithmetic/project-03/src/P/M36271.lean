module
public import P.M53251

@[expose] public section

noncomputable section
namespace w439130.v447140.w851393
open w357961 w357961.w560388.w846893 MvPolynomial

theorem w946371 (hB : w409826) (hD : w372629) (h2 : w329879) (hS : w716917) (hE : w878540) (h3 : w290315) : w990496 := by
  intro a b δ Φ hΦ
  obtain ⟨D, hD0, w785565, hg⟩ := hB a b δ Φ hΦ
  refine ⟨D, hD0, w785565, ?_⟩
  intro ν hν p hp w105227 w785927 x hx
  have w729210 : δ + 2 < p := by
    have h1 : δ + ν + 2 ≤ (δ + ν + 2) ^ 5 := Nat.le_self_pow (by norm_num) _
    omega
  have w926297 : w032595 p a b Φ := hg p hp w105227 (by omega)
  obtain ⟨l₁, m₁, l₂, m₂, w₁, w₂, -, -, hr₁, hd₁, -, -, -, -, -⟩ := hD p a b δ Φ hΦ w926297 w729210
  obtain ⟨Q, E, T, hT, w789912, hiso, w148147, hind, w713276⟩ := h2 p a b δ ν l₁ m₁ Φ x hΦ w926297 hν w785927 hr₁ hd₁ hx
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  refine ⟨v602423 p a b Q, (E : ℝ) / p, ?_, hE p a b E Q hiso, w713276, ?_⟩
  · rw [div_le_iff₀ hpos]
    linarith [mul_comm (p : ℝ) (Real.sqrt (δ * (a + b)) * (ν + 1 / 2) + 1)]
  · exact h3 p a b δ ν E T Φ Q hΦ w926297 hν w785927 hT w789912 hiso
      (fun l m hr hd => hS p a b δ (p * ν) Φ l₁ m₁ l m Q hΦ w926297 w729210 hr₁ hd₁ hr hd hind)

end w439130.v447140.w851393
