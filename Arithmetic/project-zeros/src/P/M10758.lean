module

public import P.M37317
public import P.M15587
public import P.M01851

@[expose] public section

namespace w920300.v335278.w149180

open NumberField IsDedekindDomain

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

open scoped Pointwise

theorem w601922 (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) :
    (w856676 (L := L) v j).Finite := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  refine ((IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 L)).prod Set.finite_univ).subset ?_
  rintro ⟨P, g⟩ ⟨h1, h2, -⟩
  exact ⟨⟨h1, ⟨h2.symm⟩⟩, Set.mem_univ _⟩

theorem w212560 [IsGalois K L] (v : HeightOneSpectrum (𝓞 K)) (j : ℕ)
    (y : Ideal (𝓞 L) × Gal(L/K)) : (w561177 M v j y).Finite :=
  (w601922 (L := M) v j).subset fun _ hx => hx.1

theorem w238129 [IsGalois K L] [IsGalois K M] (v : HeightOneSpectrum (𝓞 K)) (j : ℕ)
    {y : Ideal (𝓞 L) × Gal(L/K)} (hy : y ∈ w856676 (L := L) v j) :
    (w561177 M v j y).Nonempty := by
  obtain ⟨P, h⟩ := y
  obtain ⟨hP, w403388, hh⟩ := hy
  have hinj : Function.Injective (algebraMap (𝓞 L) (𝓞 M)) :=
    FaithfulSMul.algebraMap_injective (𝓞 L) (𝓞 M)
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 M) P
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 hinj]; exact bot_le)
  have w877342 : Q.comap (algebraMap (𝓞 L) (𝓞 M)) = P := hQP
  have w715335 : Q.comap (algebraMap (𝓞 K) (𝓞 M)) = v.asIdeal := by
    rw [IsScalarTower.algebraMap_eq (𝓞 K) (𝓞 L) (𝓞 M), ← Ideal.comap_comap, w877342, w403388]
  obtain ⟨g, hg, w101753⟩ := w687179 (L := L) v j Q w715335 h (by rw [w877342]; exact hh)
  exact ⟨(Q, g), ⟨hQ, w715335, w101753⟩, Prod.ext w877342 hg⟩

theorem w664636 [IsGalois K L] [IsGalois K M] (v : HeightOneSpectrum (𝓞 K))
    (j : ℕ) : ∃ c : ℕ, 0 < c ∧ ∀ y ∈ w856676 (L := L) v j, (w561177 M v j y).ncard = c := by
  have hpos : ∀ y ∈ w856676 (L := L) v j, 0 < (w561177 M v j y).ncard := fun y hy =>
    (Set.ncard_pos (w212560 v j y)).2 (w238129 v j hy)
  by_cases w713276 : (w856676 (L := L) v j).Nonempty
  swap
  · exact ⟨1, one_pos, fun y hy => (w713276 ⟨y, hy⟩).elim⟩
  obtain ⟨y₀, hy₀⟩ := w713276
  refine ⟨(w561177 M v j y₀).ncard, hpos y₀ hy₀, fun y hy => ?_⟩
  have w563765 : y₀.1.under (𝓞 K) = y.1.under (𝓞 K) := hy₀.2.1.trans hy.2.1.symm
  have : y₀.1.IsPrime := hy₀.1
  have : y.1.IsPrime := hy.1
  obtain ⟨γ, hγ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 L) Gal(L/K) y₀.1 y.1 w563765
  obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) M γ
  have hc := w410927 (M := M) v j y₀ τ
  have hy' : (v163401 L τ • y₀.1, v163401 L τ * y₀.2 * (v163401 L τ)⁻¹) ∈ w856676 (L := L) v j := by
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (hc ▸ (hpos y₀ hy₀).ne')
    exact hx.2 ▸ w897912 hx.1
  rw [w769615 v j hy hy' hγ, hc]

end w920300.v335278.w149180
