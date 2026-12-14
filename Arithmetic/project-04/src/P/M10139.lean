module
public import P.M77983
public import P.M22356

@[expose] public section
namespace w439130.v875870.w310896

private def w021680 {K : Type} [Field K] [CharZero K] (y : K) : Derivation ℚ K K →ₗ[K] K where
  toFun d := d y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem w909421 {K : Type} [Field K] [CharZero K] {ι : Type} [DecidableEq ι]
    {D : ι → Derivation ℚ K K} {x : ι → K} (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) :
    LinearIndependent K D := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h := congrArg (w021680 (x i)) hg
  rw [map_sum, map_zero, Finset.sum_eq_single i] at h
  · simpa [w021680, hD] using h
  · intro j _ hji
    simp [w021680, hD, hji]
  · intro h'
    exact absurd hi h'

theorem w739660 {K : Type} [Field K] [CharZero K] {n : ℕ} (b : Module.Basis (Fin n) K (Derivation ℚ K K))
    (hD : w439130.V.w850248.w248227) (τ : Fin n → K) (hτ : AlgebraicIndependent ℚ τ) :
    IsTranscendenceBasis ℚ τ ∧
      ∃ w107538 : Module.Basis (Fin n) K (Derivation ℚ K K), ∀ a c, w107538 c (τ a) = if a = c then 1 else 0 := by
  classical
  have : Module.Finite K (Derivation ℚ K K) := Module.Finite.of_basis b
  have hrank : Module.finrank K (Derivation ℚ K K) = n := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  obtain ⟨T, hsub, hT⟩ := exists_isTranscendenceBasis_superset hτ.to_subtype_range
  obtain ⟨D, -, w432260⟩ := hD K ⊥ T (↑) ((w831726 _).mpr hT)
  have w745081 : LinearIndependent K D := w909421 (x := (↑)) w432260
  have hrange : Set.range τ = T := by
    refine hsub.antisymm fun t ht => ?_
    by_contra hnot
    let f : Option (Fin n) → T := fun o => o.elim ⟨t, ht⟩ fun i => ⟨τ i, hsub ⟨i, rfl⟩⟩
    have hf : Function.Injective f := by
      rintro (_ | i) (_ | j) hij <;> simp only [f, Option.elim, Subtype.mk.injEq] at hij
      · rfl
      · exact absurd ⟨j, hij.symm⟩ hnot
      · exact absurd ⟨i, hij⟩ hnot
      · rw [hτ.injective hij]
    have hle := (w745081.comp f hf).fintype_card_le_finrank
    rw [hrank, Fintype.card_option, Fintype.card_fin] at hle
    omega
  have w951511 : IsTranscendenceBasis ℚ τ := by
    refine ⟨hτ, fun s hs w925897 => ?_⟩
    rw [hrange] at w925897 ⊢
    simpa using hT.2 s hs (by simpa using w925897)
  obtain ⟨E, -, hE⟩ := hD K ⊥ (Fin n) τ ((w831726 _).mpr w951511)
  refine ⟨w951511, basisOfLinearIndependentOfCardEqFinrank' E (w909421 hE)
    (by rw [Fintype.card_fin, hrank]), fun a c => ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank', hE]
  exact if_congr eq_comm rfl rfl

end w439130.v875870.w310896
