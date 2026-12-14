module
public import P.M27743
public import P.M65484

@[expose] public section

noncomputable section
namespace w439130.w056610.w659653

open w351061 NumberField Height MvPolynomial Module w439130.V w439130.V.w618655

theorem w923643 (hF : w794688) (G : ℕ → ℕ) (h : w910345 G) :
    w604355 := by
  intro P m f _ w463900 hind
  obtain ⟨g, T, hb, hfr⟩ := hF P m 0 (P.n + 1) f w463900
  obtain ⟨U, _, hU⟩ := w359627 P f T hb.1.2.1 (G g) (q := 1) one_ne_zero
  refine ⟨U, (G g : ℝ), fun d => ⟨(G (g + d) : ℝ), ?_⟩⟩
  intro F _ _ hd φ
  subst hd
  rcases h g P T m f hb hfr hind F _ (w068481 P U φ) with hex | hle
  · exact absurd hex (hU F φ).2
  · exact hle

end w439130.w056610.w659653
