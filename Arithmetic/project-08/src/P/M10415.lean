module
public import P.M01572
public import P.M68453
public import P.M37771
public import P.M10102

@[expose] public section

noncomputable section
namespace w387988.w897473

private theorem w230499 : w059205 := by
  intro w024075 w452177 w988771 hV _ G G' w922230 w188411 F K _ _ _ _ 𝓑 P₀ y g H q P z hS hPl hN hE
  obtain ⟨S, hcard, w965514, hint⟩ :=
    w452177 hV (w024075 hV) G G' w922230 w188411 F K 𝓑 P₀ y g H q hS hPl hN
  refine ⟨S, hcard, w965514, fun w L hw w429428 hL e he D β hD => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hint w hw w429428
  exact w988771 F K 𝓑 y H q P z w L hPl hN hE hw hL h1 h2 h3 h4 e he D β hD

theorem w279019 : w020448 :=
  w230499 w226493 w878062
    w202924

end w387988.w897473
