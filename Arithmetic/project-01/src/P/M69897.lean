import P.M83515

noncomputable section
namespace w439130.w078010
open NumberField w439130.V.v817492 w439130.v274497
open w439130.One (w255620)

theorem w561290 (hq : w319058) (hf : w735159)
    (hm : w067652) (hc : w790334) (hs : w511836) (hp : w057685) :
    w973124 := by
  intro hF hB hBD hQ hP hLK hM hD F _ _ K k s r D W T θ y g 𝓛 c x V A J hk hs0 hK w432260 w602375 hKW
    hθ hT w948687 hL w552858 w513829 hx w401429
  have hx0 := w552858.ne_zero
  have : Nonempty (Fin s ⊕ Fin r) := ⟨.inl ⟨0, hs0⟩⟩
  have w507384 : K ≤ W := le_trans (Nat.lt_pow_self (by omega : 1 < K + 1)).le hKW
  obtain ⟨u, w568087, κ₁, S, hk'⟩ := hLK F (Fin s ⊕ Fin r) K D W x J (by simpa using hK) (by omega)
    (by omega) hx0 (hs hF F K W g 𝓛.γ c J w507384 w948687 w513829) hx
  have hΦ := hf F _ K D W x J u w568087 κ₁ S hx0 hk'
  obtain ⟨ν, L, hν, hL'⟩ := hm hM F k s r x V _ S J hk hx0 w552858.dual hΦ w401429
  exact hp hF hB hBD hQ hP hD hc F K k s r D W T θ y g 𝓛 c x V A J u w568087 κ₁ S ν L hk hs0 hK w432260
    w602375 hKW hθ hT w948687 hL w552858 w513829 hx w401429 (hq F s r g 𝓛 c x V A hL (by omega) w552858) hk' hν hL'

end w439130.w078010
