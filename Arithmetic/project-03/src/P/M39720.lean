module
public import P.M94985

@[expose] public section

namespace w439130.w611278.v160468

variable {g n n' : ℕ} {ι B S R K : Type} [CommRing B] [CommRing S] [CommRing R] [CommRing K]
  [Algebra B S] [Algebra R K]

private theorem w478349 (p : ℕ) [CharP K p] (C : Subalgebra R K) : CharP C p :=
  ⟨fun x ↦ by rw [← CharP.cast_eq_zero_iff K p x, ← Subtype.val_inj]; rfl⟩

private theorem w412789 (𝒟 : w194980 g n n' ι B S R K) (c : ι) :
    IsLocalization ((IsUnit.submonoid S).comap (algebraMap (𝒟.w360106 c) S)) S where
  map_units τ := τ.2
  surj z := by
    obtain ⟨τ, hτ, hu, hz⟩ := 𝒟.exists_unit c z
    exact ⟨(⟨τ * z, hz⟩, ⟨⟨τ, hτ⟩, hu⟩), mul_comm z τ⟩
  exists_of_eq h := ⟨1, by rw [Subtype.val_injective h]⟩

theorem w240203 : w490839 := by
  intro w513829 p _ g n n' ι B S R K _ _ _ _ _ _ _ 𝒟 ε δ hδ c
  let L := 𝒟.w360106 c
  let C := 𝒟.w667821 c
  have := w478349 p C
  have := 𝒟.smooth c
  let π : L →+* C := (𝒟.red.comp L.val.toRingHom).codRestrict C fun v ↦ 𝒟.w851562 c v v.2
  have hπ : π.comp (algebraMap B L) = (algebraMap R C).comp 𝒟.base :=
    RingHom.ext fun b ↦ Subtype.ext (𝒟.w539188 b)
  obtain ⟨δ₁, hδ₁, e₁⟩ := w513829 p B L C π (algebraMap R C ε) (fun b ↦ algebraMap R C (δ b))
    (hπ ▸ hδ.map (algebraMap R C))
  have := w412789 𝒟 c
  have := Algebra.FormallySmooth.of_isLocalization
    (Rₘ := S) ((IsUnit.submonoid S).comap (algebraMap L S))
  obtain ⟨δ', w472162, e'⟩ := w513829 p L S K 𝒟.red (algebraMap R K ε) (fun v ↦ δ₁ v) (hδ₁.map (algebraMap C K))
  refine ⟨δ', w472162, fun b ↦ ?_, fun v w573381 ↦ ?_⟩
  · exact (e' (algebraMap B L b)).trans (congrArg Subtype.val (e₁ b))
  · exact (e' ⟨v, w573381⟩) ▸ (δ₁ ⟨v, w573381⟩).2

end w439130.w611278.v160468
