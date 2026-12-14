module
public import P.M78151
public import P.M80001

@[expose] public section

noncomputable section
namespace w439130.w611278.w681870.w217716
open NumberField IsDedekindDomain

theorem w221231 (w133999 : w039529) (w093256 : w796349) :
    w237219 := by
  intro w214339 w719167 w860386 w644306 hUp w577631 w947722 g M hM L _ _ y F _ _ ρ m m₀ a N₁ δ w401770 hy _ hInt
    w498103 w365541 halg
  have w802162 : ∃ x : Fin g → w508860 hM ρ, IsTranscendenceBasis L x :=
    ⟨fun i => (m₀.coord i : w508860 hM ρ), m₀.isTranscendenceBasis⟩
  obtain ⟨S, hS⟩ := w133999 w214339 w719167 w644306 hUp g M hM L F ρ δ w401770 w498103 halg w802162
  obtain ⟨L₁, _, _, a₁, h⟩ := w243687 L (w508860 hM ρ)
    (fun L' K' _ _ _ _ _ _ w' => w612347 hM ρ δ K' w') S hS
    (fun w _ => w093256 w719167 hUp w577631 w947722 g M hM L F ρ δ w401770 w498103 halg w802162 w)
  refine ⟨L₁, inferInstance, inferInstance, a₁, fun L' K' _ _ _ _ _ b hb c hc j hj w' => ?_⟩
  have w246939 : j = b.comp a₁ :=
    RingHom.ext fun x => (algebraMap L' K').injective (RingHom.congr_fun (hj.trans hb.1) x)
  subst w246939
  exact w115538.w341941 w860386 g M hM L y F ρ m m₀ a N₁ δ hy hInt w365541 halg L' K' _ hb w'
    (h L' K' b hb _ hj w') c hc

end w439130.w611278.w681870.w217716
