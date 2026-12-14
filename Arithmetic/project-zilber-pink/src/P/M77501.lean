import P.M58032
import P.M68861

set_option autoImplicit false
noncomputable section
namespace w228282
open Matrix Complex w810138 Filter Topology Set

theorem w543190 (h4 : w781981) (w376869 : w858415) (w004267 : w149117) : w122004 := by
  intro g r κ _ D β 𝒳 hD w058356 hβ hc hX w257099 w732136
  obtain ⟨w, hw, hg⟩ := w732136
  have hm : ∀ u ∈ D, β u ∈ w982834 g r := fun u hu => w257099 ⟨u, hu, rfl⟩
  have w005232 : ∀ X ∈ 𝒳, ∀ y ∈ w982834 g r, y ∈ closure X → y ∈ X := by
    intro X hXm y hy hyc
    obtain ⟨𝔩, T, hN, rfl⟩ := hX X hXm
    exact (w004267 g r 𝔩 T hN).2.2.1 y hy hyc
  have w238854 : ∀ x ∈ D, ContinuousAt β x := fun x hx =>
    continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => (hβ i j x hx).continuousAt
  have w971392 : ContinuousOn β D := fun x hx => (w238854 x hx).continuousWithinAt
  obtain ⟨X, hXm, V, hVo, hVn, w415589, w693917⟩ := w404910.w320114 hD w971392 hm hc w005232 hw hg
  refine ⟨X, hXm, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨𝔩, T, hN, rfl⟩ := hX X hXm
  refine w404910.v039636 hD w058356.isPreconnected hVo hVn w415589 w693917 ?_ u hu
  intro w' hw' hacc
  have hbw : β w' ∈ v460018 𝔩 T := by
    refine w005232 _ hXm (β w') (hm w' hw') ?_
    have k := mem_closure_image (w238854 w' hw') hacc
    refine closure_mono ?_ k
    rintro _ ⟨u', hu', rfl⟩
    exact hu'.self_of_nhds
  obtain ⟨-, w087898, -⟩ := w004267 g r 𝔩 T hN
  obtain ⟨hN', hws, -⟩ := w087898 (β w') hbw
  obtain ⟨D', Φ, Ξ, hC⟩ := w376869 g r 𝔩 (β w') hN'
  have w102701 : v460018 𝔩 T = Φ '' D' := by rw [← hws, hC.op.2.2.2.2]
  rw [w102701] at hacc ⊢
  have w557112 : (w676138 (β w')).det ≠ 0 := (h4 g r (β w') (hm w' hw')).1
  exact w404910.w594659 hD hβ (w676138 (β w')) w557112 hC.op.1 hC.op.2.2.1 Φ Ξ hC.ind
    (fun c hc => by
      obtain ⟨k, w578897, w053627⟩ := hC.rat c hc
      exact ⟨k, w578897, w053627⟩) hw' hC.op.2.2.2.1 hacc

end w228282
