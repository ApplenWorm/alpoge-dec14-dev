module
public import P.M19866

public section

namespace w439130.w611278.w141474

open w439130.v587466

variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

private theorem w041752 {A : Subalgebra R K} {h : R}
    [IsLocalization.Away h (v108557 K h)] (hle : A ≤ v108557 K h) :
    letI := (Subalgebra.inclusion hle).toAlgebra
    IsLocalization.Away (algebraMap R A h) (v108557 K h) := by
  let := (Subalgebra.inclusion hle).toAlgebra
  have w428092 : ∀ r : R, algebraMap A (v108557 K h) (algebraMap R A r) = algebraMap R (v108557 K h) r :=
    fun _ ↦ rfl
  refine IsLocalization.Away.mk _ ?_ (fun z ↦ ?_) (fun a b hab ↦ ⟨0, ?_⟩)
  · rw [w428092]
    exact IsLocalization.Away.algebraMap_isUnit h
  · obtain ⟨⟨a, -, n, rfl⟩, hz⟩ := IsLocalization.surj (Submonoid.powers h) z
    exact ⟨n, algebraMap R A a, by simpa [w428092] using hz⟩
  · simpa using (Subalgebra.inclusion_injective hle) hab

theorem w412169 : w451956 := by
  intro hloc w947525 R K _ _ _ g F k _ ρ i h L _ _ _ _ hh hd hL
  obtain ⟨_, hmono⟩ := hloc R K F.injective h hh
  have hle : v108557 K (F.den i) ≤ v108557 K h := hmono _ hd
  let : Algebra (v108557 K (F.den i)) (v108557 K h) := (Subalgebra.inclusion hle).toAlgebra
  have : IsScalarTower (v108557 K (F.den i)) (v108557 K h) K :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Algebra (v108557 K (F.den i)) L :=
    ((algebraMap (v108557 K h) L).comp (algebraMap (v108557 K (F.den i)) (v108557 K h))).toAlgebra
  have : IsScalarTower (v108557 K (F.den i)) (v108557 K h) L :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have := w041752 hle
  exact (w947525 _ _ K _ (Submonoid.powers (algebraMap R _ h)) F.coord).2.1 L
    (ρ.regular i L hL)

end w439130.w611278.w141474
