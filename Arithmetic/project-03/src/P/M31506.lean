module

public import P.M29338

@[expose] public section

namespace w439130.w611278.v160468

open MvPolynomial

private theorem w248358 {A : Type} [CommRing A] {s : Set A} (hs : Ideal.span s = ⊤)
    {u v : A} (h : ∀ c ∈ s, algebraMap A (Localization.Away c) u = algebraMap A _ v) :
    u = v :=
  Localization.algebraMap_injective_of_span_eq_top s hs (funext fun c => h c c.2)

private theorem w598477 (w513829 : w925734) (hP : w142632) {p : ℕ}
    [hp : Fact p.Prime] {k : Type} [Field k] [CharP k p] {𝒮 : w192698 k} {𝒜 : v420879 𝒮}
    {P : 𝒮.v493898 → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red} (hD : 𝒜.w116216 p P) (l : 𝒮.v493898)
    {A : Type} [CommRing A] (x : 𝒮.Red →+* A) (δ : 𝒮.Base → A)
    (hδ : w221475 p (x.comp 𝒮.red) 1 δ) (c : A) (a : 𝒜.Index)
    (y : 𝒜.Loc a →+* Localization.Away c)
    (hy : ∀ w, y ((𝒜.loc a).coord w) = algebraMap A _ (x w)) (f f' : 𝒮.Frame) :
    algebraMap A (Localization.Away c)
        (x (𝒮.red (𝒮.jacobian f')) ^ (p * 𝒮.dim) * 𝒮.v080867 x δ f (P l f)) =
      algebraMap A (Localization.Away c)
        (x (𝒮.red (𝒮.jacobian f)) ^ (p * 𝒮.dim) * 𝒮.v080867 x δ f' (P l f')) := by
  nontriviality Localization.Away c
  have := y.domain_nontrivial
  have : CharP (𝒜.Loc a) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  have : CharP (Localization.Away c) p := (CharP.charP_iff_prime_eq_zero hp.out).2 <| by
    rw [← map_natCast y, CharP.cast_eq_zero, map_zero]
  have : CharP (𝒜.loc a).Total p := charP_of_injective_ringHom (𝒜.loc a).w335355.injective p
  have := (𝒜.loc a).w778950
  have hyx : y.comp ((𝒜.loc a).coord : 𝒮.Red →+* 𝒜.Loc a) =
      (algebraMap A (Localization.Away c)).comp x := RingHom.ext hy
  obtain ⟨δ', w472162, w855606⟩ := w513829 p 𝒮.Base (𝒜.loc a).w270233 (Localization.Away c)
    (y.comp (𝒜.loc a).w335355.base) 1 (fun t => algebraMap A _ (δ t)) <| by
      convert hδ.map (algebraMap A (Localization.Away c)) using 2
      · ext t; simp [(𝒜.loc a).w698718, hy]
      · exact (map_one _).symm
  obtain ⟨δ₀, w287526, ϖ, hδ₀, hF, w944823⟩ := hD.2 a
  have key := hP p _ _ _ _ _ _ _ _ _ _ _ _ _ (𝒜.loc a).w335355 (𝒜.loc a).w823243 _ _ _ _
    ((𝒜.loc a).w802952 f) ((𝒜.loc a).w802952 f') δ₀ (w287526 f) (w287526 f') (ϖ f) (ϖ f') y δ' l.1 l.2
    (𝒜.loc a).w903289 hδ₀ (hF f) (hF f') w472162
  rw [← w944823, ← w944823, eval₂_map, eval₂_map, hyx] at key
  simp only [(𝒜.loc a).w698718, hy, w855606] at key
  simpa only [map_mul, map_pow, w192698.v080867, eval₂_comp_left, Function.comp_def] using key

theorem w779957 : w717116 := by
  intro w513829 hP p _ k _ _ 𝒮 𝒜 P hD l A _ x δ ⟨s, hs, hc⟩ hδ f f'
  refine w248358 hs fun c hcs => ?_
  obtain ⟨a, y, hy⟩ := hc c hcs
  exact w598477 w513829 hP hD l x δ hδ c a y hy f f'

end w439130.w611278.v160468
