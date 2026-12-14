import P.M36841

namespace w439130.w902588.Height

open v581810
open scoped Classical NNReal

theorem w812460 : w469972 := by
  intro cl w222759 w590779 co _ us L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB x
  obtain ⟨y, hy, w253539, w981868⟩ := us L S hB (M.sp x)
  obtain ⟨s, hs, h1, rfl⟩ := w222759.w069986 L Ω F t ht hg X b S M hM hB 3 (by omega) y hy
  obtain ⟨g1, g2, w731638⟩ := w334136.gen cl w590779 co ht hg hM x (by omega) hs h1
  obtain ⟨v1, -, w802905⟩ := (w590779 L Ω F t ht hg X b S M hM).2.2.1 (M.sp x)
  obtain ⟨h2, h3⟩ := hM.value _ _ g1
  have w575353 : M.w785338 X (-1) (M.gen X (M.sp x)) (M.sp x).1 ≠ 0 := (hM.tow398337.w978195 v1.le).1 v1
  have s0 := ((w222759.skel L S).2.2.1 (M.sp x)).1
  have := w623087.v157865 (h3 x (M.w827493 x)) ((w877358.v385516 _ cl
    (g2 ▸ mul_ne_zero w253539 (zpow_ne_zero _ w575353)) h2).2 (by
      rw [w877358.w620740 _ cl.w633397 w575353 s0] at w802905
      rw [cl.w633397 _ _ _ _ _ w253539 (pow_ne_zero _ s0), w877358.v182947 _ cl.w633397 s0] at w981868
      rw [g2, cl.w633397 _ _ _ _ _ w253539 (zpow_ne_zero _ w575353), w877358.w674486 _ cl.w633397 w575353]
      push_cast at w981868
      omega))
  rw [(co Ω F X x _ (x.w768506 cl.w477299)).2.2.2.2.2.2.1 _ (g1.1 x (M.w827493 x)),
    (w731638 0 (by simpa using (w183966 cl).1 hs x)).2, map_mul, map_zpow₀, zpow_ofNat] at this
  exact ⟨s, hs, h1, this⟩

end w439130.w902588.Height
