import P.M67243
import P.M91952
import P.M84747

set_option autoImplicit false
noncomputable section
namespace w581521.w851932
open IntermediateField

theorem v392561 (w391106 : w573373) (w059456 : F.w406020) (S : w911996) : w101002 := w843126 fun D C x hx i j => by
  classical
  obtain ⟨S, rfl⟩ : ∃ S : w911996, S.C D = C := ⟨⟨Function.update S.C D C⟩, Function.update_self D C S.C⟩
  have := adjoin.finiteDimensional ((S.C D).base 3 three_pos dvd_rfl).2.isIntegral
  refine isIntegral_trans (A := ℚ⟮(S.C D).ζ 3⟯) _ (IsAlgebraic.isIntegral ((w810138.F.w774639 w810138.F.w094303 ℚ⟮(S.C D).ζ 3⟯.toSubfield
    (Module.finBasis ℚ ℚ⟮(S.C D).ζ 3⟯).equivFun.injective.countable).2.1 _
    (((w059456 D).1.image fun y => (S.C D).θ 3 y i / (S.C D).θ 3 y j).mono ?_)))
  rintro _ ⟨σ, f, rfl⟩
  obtain ⟨a, b⟩ := (S.C D).ex 3 σ three_pos dvd_rfl (f _ (mem_adjoin_simple_self ℚ _))
  obtain ⟨x', u, m, c⟩ := a x hx.1
  exact ⟨x', ((w059456 D).2.1 x' (b _ _ _ m c).2.1).2 ((w391106 S D σ x x' u m).1.trans (((w059456 D).2.1 x hx.1).1 hx)),
    (w109302 (b _ _ _ m c).2.2 i j).trans (map_div₀ σ _ _).symm⟩

end w581521.w851932
