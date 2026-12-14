module

public import P.M82919
public import P.M10758

@[expose] public section

namespace w920300.v335278

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem w625588 {M : Type} [Field M] [NumberField M] [Algebra K M] [Algebra L M]
    [IsScalarTower K L M] [IsGalois K L] [IsGalois K M] (φ : Gal(L/K) → ℂ)
    (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) (hj : 1 ≤ j) :
    w008144 (L := M) (fun g => φ (AlgEquiv.restrictNormalHom L g)) v j = w008144 φ v j := by
  classical
  obtain ⟨c, hc, w423081⟩ := w149180.w664636 (L := L) (M := M) v j
  have hA := w149180.w601922 (L := M) v j
  have hB := w149180.w601922 (L := L) v j
  have hmaps : ∀ x ∈ hA.toFinset, w149180.w275930 L x ∈ hB.toFinset := fun x hx => by
    rw [Set.Finite.mem_toFinset] at hx ⊢
    exact w149180.w897912 hx
  have hcard : ∀ y ∈ hB.toFinset,
      (hA.toFinset.filter (fun x => w149180.w275930 L x = y)).card = c := by
    intro y hy
    rw [Set.Finite.mem_toFinset] at hy
    rw [← w423081 y hy, ← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [w149180.w561177]
  have hsum : ∀ y ∈ hB.toFinset, ∑ x ∈ hA.toFinset with w149180.w275930 L x = y,
      φ (AlgEquiv.restrictNormalHom L x.2) = (c : ℂ) * φ y.2 := by
    intro y hy
    rw [Finset.sum_congr rfl (g := fun _ => φ y.2) (fun x hx => by
      rw [← (Finset.mem_filter.1 hx).2]; rfl), Finset.sum_const, hcard y hy, nsmul_eq_mul]
  unfold w008144
  rw [finsum_mem_eq_finite_toFinset_sum _ hA, finsum_mem_eq_finite_toFinset_sum _ hB,
    Set.ncard_eq_toFinset_card _ hA, Set.ncard_eq_toFinset_card _ hB,
    ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.card_eq_sum_card_fiberwise hmaps,
    Finset.sum_congr rfl hsum, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul,
    ← Finset.mul_sum, Nat.cast_mul]
  rw [mul_comm (hB.toFinset.card : ℂ)]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.2 hc.ne' : (c : ℂ) ≠ 0)

end w920300.v335278
