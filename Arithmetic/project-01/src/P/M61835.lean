import P.M61294

noncomputable section
namespace w439130.w078010
open MvPolynomial w439130.V w439130.V.v817492 w439130.V.w618655 w545473

theorem w166452 (hcard : w163286) (hfb : w388015)
    (w108786 : w368317) (hdb : w987452) (hln : w405494)
    (w621878 : w171711) (hgn : w462424) (w877478 : w734558) (w758808 : w963669)
    (hfe : w989151) (hfr : w377626) (w862095 : w666284) (w795422 : w024467)
    (hul : w367963) (huf : w502084) (w046248 : w673163)
    (w391890 : w270349) (w219420 : w625564) (w916552 : w820714) (hfp : w653146)
    (hfd : w244392) (hfl : w114333) (hfc : w521553) : w266220 := by
  intro hL s r D W T θ e t g φ _ P 𝓛 hN hS hg
  classical
  have w181343 : w359020 D W T θ e t g P 𝓛 := ⟨hN, hS, hg⟩
  obtain ⟨hD, w762077⟩ := hdb hL hfb w108786 s r D W T θ e t g φ P 𝓛 w181343
  obtain ⟨-, -, hu, w573381, w631905, w062432, hloc, hinv, w890221⟩ := hln hL s r D W T θ e t g φ P 𝓛 w181343
  obtain ⟨w023342, w169087⟩ := w758808 s r D W T θ e t g φ P 𝓛 w762077 hu w573381 w631905 w062432 hloc hinv w890221
    (w621878 hL s r D W T θ e t g φ P 𝓛 w181343) (hgn hL s r D W T θ e t g φ P 𝓛 w181343)
  refine ⟨w033810 s r φ, inferInstance, v425603 P 𝓛 D W T e t g, hcard s r φ,
    ⟨hD, fun j f i => w023342 _ _ _, fun j f => w169087 _ _, w877478 hL s r D W T θ e t g φ P 𝓛 w181343⟩,
    ?_, ?_⟩
  · intro R _ c x E hE q q'
    have hl := hul hfe s r D W T θ e t g φ P 𝓛 w181343 R c x E hE
    have hf := huf hfe hfr s r D W T θ e t g φ P 𝓛 w181343 R c x E hE
    have w393615 := w046248 hfe s r D W T θ e t g φ P 𝓛 w181343 R c x E hE
    have hu' := w391890 hfe hfr w862095 s r D W T θ e t g φ P 𝓛 w181343 w762077 R c x E hE
    refine ⟨w515368 P 𝓛 D W T e t g c x E,
      ⟨hl.1, fun f => ⟨(hl.2 f).1, (hl.2 f).2, fun j => ⟨(hf f j).1, (hf f j).2.1, (hf f j).2.2,
        w393615 f j⟩⟩⟩, hu'.1, hu'.2,
      w219420 hfe s r D W T θ e t g φ P 𝓛 w181343 w762077 w023342 R c x E hE,
      w916552 hfe s r D W T θ e t g φ P 𝓛 w181343 R c x E hE,
      w795422 s r φ R 𝓛 c x _ (fun _ => rfl) (fun _ _ => rfl)⟩
  · intro F _ c z q hF hU w513829 hE
    have hδ := hfd hfr w862095 s r D W T θ e t g φ P 𝓛 w181343 F c z hU w513829
    have w503237 := hfl hfe hfr w862095 hfd s r D W T θ e t g φ P 𝓛 w181343 F c z hF hU w513829
    have hcol := hfc hfe hfr w862095 hfd s r D W T θ e t g φ P 𝓛 w181343 F c z hF hU w513829
    refine ⟨w452128 z, hfp s r φ F P z q hE, hδ, fun j f => ⟨(w503237 (j.getD 0) f).2.2.2.2 j, ?_⟩,
      fun i => (w795422 s r φ F 𝓛 c (w452128 z) z (fun l => ?_) (fun l k => ?_) i).symm⟩
    · rintro (((o | l) | ⟨_ | l, i⟩) | o)
      · exact (w503237 (j.getD 0) f).1 o
      · exact (w503237 (j.getD 0) f).2.1 l
      · exact (w503237 (j.getD 0) f).2.2.1 i
      · exact hcol (j.getD 0) f l i
      · exact (w503237 (j.getD 0) f).2.2.2.1 o
    · simp [v724479, w452128, w021680]
    · simp [w697876, w452128, w021680]

end w439130.w078010
