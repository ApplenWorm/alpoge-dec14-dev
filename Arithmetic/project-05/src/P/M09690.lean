module
public import P.M06390
public import P.M76691
public import P.M66017
public import P.M98403

@[expose] public section

namespace w439130.V

theorem v477383.mono {𝒟 w767104 : Set ℕ} (h : v477383 𝒟) (sub : w767104 ⊆ 𝒟) : v477383 w767104 := fun X hs B _ ξ h₀ h₁ =>
  let ⟨S, G, hS, hG, hT, H⟩ := h X hs B ξ h₀ h₁
  ⟨S, G, hS, hG, hT, fun δ hδ C => let ⟨e, he⟩ := H δ hδ C; ⟨e, fun d hd => he d (sub hd)⟩⟩

namespace w564828

theorem w097223 (gate : v477383 {1}) : w139311 :=
  v131027.w097223 w772755.w418132
    (w501200.w068036 v131027.w160900.2.2 (v786994.v006164.2.2 w850248.w130639 gate))

theorem w066790 (gate : v477383 {1}) : w351061.w818979 := v879065.w422736 (w097223 gate)

end w564828
end w439130.V
