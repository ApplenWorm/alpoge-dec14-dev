import P.M66940

namespace w439130.w705092.w494574.v383891

theorem w716194 : w356721 := by
  intro g r ε B w690911 F E _ _ _ _ _ hr A S w459568 w418967 m hm
  obtain ⟨χ', -, hle⟩ := w690911 F E hr A Fin.elim0 S w459568 (fun i => Fin.elim0 i)
    (fun w hw => by
      obtain ⟨ι, μ, O, R, hdisc, hO, hR, w477261, hsmooth⟩ := w418967 w hw
      exact ⟨ι, μ, O, R, hdisc, hO, hR, w477261, hsmooth, fun i => Fin.elim0 i⟩)
  intro η θ hη hθ hfin
  refine hle m hm η θ (fun v => ?_) (fun v => ?_) hfin
  · obtain ⟨⟨hneg, w477261⟩, h0, w749115⟩ := hη v
    exact ⟨⟨hneg, 0, fun _ _ => by simpa using w477261⟩, h0, w749115⟩
  · obtain ⟨⟨hneg, w477261⟩, h0, hint⟩ := hθ v
    exact ⟨⟨hneg, 0, fun c _ => by simpa using w477261⟩, h0, hint⟩

end w439130.w705092.w494574.v383891
