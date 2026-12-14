import P.M10354

noncomputable section
namespace w439130.w285463.w733139
open Module IntermediateField
open LaurentSeries (derivative)
open scoped LaurentSeries

namespace w901442

theorem w711162 {K L : Type} [Field K] [Field L] [Algebra K L] (S : IntermediateField K L) (T : Set S)
    (h : adjoin K (Subtype.val '' T) = S) : adjoin K T = ⊤ :=
  S.lift_injective (by rw [lift_adjoin, lift_top, h])

theorem v971903 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (h : v510282 F K) :
    Countable K := by
  obtain ⟨t, -, hfin⟩ := h
  have : Countable F := (finBasis ℚ F).equivFun.injective.countable
  have : Countable F⟮t⟯ := Cardinal.mk_le_aleph0_iff.1 ((cardinalMk_adjoin_le F _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  exact (finBasis F⟮t⟯ K).equivFun.injective.countable

theorem w095359 {K L L' : Type} [Field K] [Field L] [Field L'] [Algebra K L] [Algebra K L'] (j : L →ₐ[K] L')
    {D k : ℕ} {y z u : L} (h : w451553 K D k y z u) : w451553 K D k (j y) (j z) (j u) := by
  obtain ⟨p, q, h0, h⟩ := h
  refine ⟨p, q, h0, ?_⟩
  simpa only [v279246, map_mul, map_sum, map_pow, AlgHom.commutes] using congrArg j h

end w901442

open w901442 in
theorem w901442 : w776843 := by
  classical
  intro g three pair move chain w447769 k m M N hk
  obtain ⟨D, hD⟩ := three k (max (k + 1) M)
  obtain ⟨c, c1, hc⟩ := w447769 k D M m N hk
  refine ⟨c, c1, ?_⟩
  rintro F K _ _ _ _ hK B ev σ Θ y z s τ hB hΘ hy hz hA htop hτ hη ⟨Z, w512847, slope, w050328⟩
  have := v971903 hK.1
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨hfin, -, hbij⟩ := g.w572472 F K hK.1
  have _ := hfin τ hτ
  have hinj := (hbij τ ⟨hτ, inferInstance⟩).1
  have hmem : ∀ f, Θ f ∈ ℂ⟮y, z⟯ := fun f => htop ▸ subset_adjoin ℂ _ ⟨f, rfl⟩
  let ψ : K →+* ℂ⟮y, z⟯ := Θ.codRestrict _ hmem
  let y' : ℂ⟮y, z⟯ := ⟨y, subset_adjoin ℂ _ (by simp)⟩
  let z' : ℂ⟮y, z⟯ := ⟨z, subset_adjoin ℂ _ (by simp)⟩
  obtain ⟨ry, w744206⟩ := pair ℂ ℂ⟮y, z⟯ (ℂ⟮y, z⟯).val k y' z' hk hy.1 hz.1 (fun f hf => hA _ (by
    have h := Subalgebra.mem_map.2 ⟨f, hf, (rfl : (ℂ⟮y, z⟯).val f = _)⟩
    rwa [AlgHom.map_adjoin, Set.image_pair] at h)) (w711162 _ _ (by rw [Set.image_pair]))
  have hψ : adjoin ℂ (Set.range ψ) = ⊤ := w711162 _ _ (by rw [← Set.range_comp]; exact htop)
  refine hc B ev y z _ K Θ (Z.image fun x => (Θ x.1, s * (x.1 / x.2) ^ m)) hB hy hz hmem hη
    (Finset.card_image_le.trans w512847) ?_ ?_
  · intro x hx
    obtain ⟨⟨u, d⟩, hx', rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨h1, h2, h3⟩ := slope _ hx'
    have hu : Transcendental F u := fun h => by
      obtain ⟨a, rfl⟩ := hK.2 u h
      refine h2 (hinj ?_)
      simp only [zero_smul]
      rw [← h1]
      exact Derivation.map_algebraMap _ a
    have u0 : Θ u ≠ 0 := (map_ne_zero Θ).2 fun h => hu (h ▸ isAlgebraic_zero)
    have d0 : Θ d ≠ 0 := (map_ne_zero Θ).2 h2
    have w484899 := move F K ℂ ℂ⟮y, z⟯ σ ψ u (max (k + 1) M)
      (RingHom.ext fun a => Subtype.ext (RingHom.congr_fun hΘ a)) hψ ⟨y', ry.1⟩
      ⟨hu, hfin u hu, h3.trans (le_max_right _ _)⟩
    have hq := w095359 (ℂ⟮y, z⟯).val (hD ℂ ℂ⟮y, z⟯ y' z' (ψ u) ry
      ⟨w744206.1, w744206.2.1, w744206.2.2.trans (le_max_left _ _)⟩ w484899)
    rw [show (ℂ⟮y, z⟯).val y' = y from rfl, show (ℂ⟮y, z⟯).val z' = z from rfl,
      show (ℂ⟮y, z⟯).val (ψ u) = Θ u from rfl] at hq
    simp only
    refine ⟨u0, hq, ?_⟩
    rw [chain F K ℂ σ Θ τ u d hΘ h1, map_mul, map_pow, map_div₀, mul_assoc, ← mul_pow]
    congr 2
    field_simp
  · intro χ hχ
    obtain ⟨x, hx, h⟩ := w050328 ⟨χ, RingHom.ext fun a => hχ _ _ (RingHom.congr_fun hΘ a)⟩
    exact ⟨_, Finset.mem_image_of_mem _ hx, h⟩

end w439130.w285463.w733139
