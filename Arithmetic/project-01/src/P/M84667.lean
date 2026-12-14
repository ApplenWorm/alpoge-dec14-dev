module

public import P.M19866

@[expose] public section

noncomputable section

namespace w439130.w611278.w141474

open w439130.v587466 TensorProduct v160468

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : w558219 R K g}
  {B T : Type} [CommRing B] [Algebra B K] [CommRing T] [Algebra B T]

private theorem w361200 (β : Fin F.order → F.w069212) :
    ∏ i, (w191057 F B T (β i) : T ⊗[B] w208618 B F.coord) =
      (1 : T) ⊗ₜ[B] w342159 B F.coord F.origin F.order
        ⟨w383236 F.coord β, w378628 _ _ _⟩ := by
  have h : w342159 B F.coord F.origin F.order
      ⟨w383236 F.coord β, w378628 _ _ _⟩ =
        ∏ i, (w475831 B F.w867504 F.origin (β i) : w208618 B F.coord) := by
    apply Subtype.ext
    simp [w342159, w475831, w383236, Finset.prod_div_distrib]
  rw [h, ← Algebra.TensorProduct.includeRight_apply, map_prod]
  rfl

theorem w141658 : w638962 := by
  intro w365541 w290885 R K _ _ _ g F B T _ _ _ _ _ π 𝒟 μ w926297 w592180 w015246 A _ x w373821
  refine ⟨?_, ?_⟩
  · obtain ⟨e, he⟩ := π.exists_point A (x.comp (algebraMap B T))
    obtain ⟨e', w681963⟩ :=
      w290885 B K F.w069212 T A F.coord F.w867504 F.origin x e w926297.2.1 he
    have w003287 : 𝒟.w667821 𝒟.origin = w709580 T (w191057 F B T) F.origin := by
      rw [w592180.2.2.2.1, w592180.2.2.2.2.2.1]
    refine ⟨e'.comp (Subalgebra.equivOfEq _ _ w003287 : _ →+* _), fun w => ?_⟩
    simpa using w681963 w
  · obtain ⟨β, hβ⟩ := π.independent A (x.comp (algebraMap B T)) w373821
    refine ⟨β, ?_⟩
    convert hβ using 1
    funext b ⟨E, j, l⟩
    exact congrArg x (w365541 R K g F B T π 𝒟 μ w592180 w015246 _ _
      ((w015246.1 (β b)).trans (w361200 (β b))) E j l)

end w439130.w611278.w141474
