import P.M74068

namespace w439130.v447140.v804606

theorem w695144 : w619953 w558593 w490258 := fun N M c u0 hc hu => by
  obtain ⟨h0, h⟩ := w197150 w425891 w645293 w464577 w555761
    N M c u0 hc hu
  have h1 := w363232.w425465 N M
  unfold w692589 at h1
  have hB : w315025 w425891 w645293 N M ≤ w490258 N M :=
    (Nat.le_add_right _ _).trans h1
  exact ⟨h0, fun k k' hk hk' => h k k' (hB.trans_lt hk) (hB.trans_lt hk')⟩

end w439130.v447140.v804606
