module

public import P.M29338

@[expose] public section

namespace w439130.w611278.v160468

private theorem w722159 (hS : w925734) (p : ℕ) [Fact p.Prime] {k : Type}
    [Field k] {𝒮 : w192698 k} {R : Type} [CommRing R] [Algebra k R] [CharP R p]
    (M : v827334 𝒮 R) : ∃ δ : M.w270233 → R, w221475 p M.w335355.base 1 δ := by
  have := M.smooth
  have h : M.w335355.base.comp (algebraMap ℤ M.w270233) = Int.castRingHom R := RingHom.ext_int _ _
  obtain ⟨δ, hδ, -⟩ := hS p ℤ M.w270233 R M.w335355.base 1 _ (h ▸ w822107)
  exact ⟨δ, hδ⟩

theorem w899770 : w102075 := by
  intro hS hF hE p _ k _ _ 𝒮 R _ _ _ M
  have : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  have : CharP M.Total p := charP_of_injective_algebraMap M.w335355.injective p
  obtain ⟨δ, hδ⟩ := w722159 hS p M
  have w513829 f := hF p M.w270233 R 𝒮.Coord _ _ (M.w802952 f) M.w335355.base δ hδ
  choose w287526 w031836 using fun f => hE p _ _ _ _ _ _ _ _ M.w335355 _ _ (w513829 f).1
  choose ϖ hϖ using fun f i => hE p _ _ _ _ _ _ _ _ M.w335355 _ _ ((w513829 f).2.1 i)
  exact ⟨fun l f => M.w823243.polynomial l.1 l.2 (w287526 f) (ϖ f), δ, w287526, ϖ, hδ,
    fun f => ⟨w031836 f, hϖ f⟩, fun _ _ => rfl⟩

end w439130.w611278.v160468
