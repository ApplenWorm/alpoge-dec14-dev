module

public import P.M82919

@[expose] public section

namespace w920300.v335278.w836546

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

namespace w812033

variable [IsGalois K L]

theorem w082359 {Q : Ideal (𝓞 L)} {σ : Gal(L/K)} (hσ : IsArithFrobAt (𝓞 K) σ Q)
    (j : ℕ) (y : 𝓞 L) :
    σ ^ j • y - y ^ (Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) ^ j) ∈ Q := by
  rw [← Ideal.Quotient.eq]
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : Ideal.Quotient.mk Q (σ • (σ ^ j • y)) =
        Ideal.Quotient.mk Q ((σ ^ j • y) ^ Nat.card (𝓞 K ⧸ Q.under (𝓞 K))) :=
      Ideal.Quotient.eq.mpr (by simpa using hσ (σ ^ j • y))
    rw [pow_succ', mul_smul, h1, map_pow, ih, ← map_pow, ← pow_mul, ← pow_succ]

theorem w598867 {Q : Ideal (𝓞 L)} {n : ℕ} {g τ : Gal(L/K)}
    (hg : ∀ y : 𝓞 L, g • y - y ^ n ∈ Q) (hτ : ∀ y : 𝓞 L, τ • y - y ^ n ∈ Q) :
    g * τ⁻¹ ∈ Q.inertia Gal(L/K) := by
  intro x
  simpa [mul_smul] using sub_mem (hg (τ⁻¹ • x)) (hτ (τ⁻¹ • x))

theorem w060102 {Q : Ideal (𝓞 L)} {n : ℕ} {g h : Gal(L/K)}
    (hg : ∀ y : 𝓞 L, g • y - y ^ n ∈ Q) (hh : h ∈ Q.inertia Gal(L/K)) :
    ∀ y : 𝓞 L, (h * g) • y - y ^ n ∈ Q := by
  intro y
  have h2 := add_mem (hh (g • y)) (hg y)
  rwa [sub_add_sub_cancel, ← mul_smul] at h2

theorem w252802 (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) (Q : Ideal (𝓞 L))
    [Q.IsPrime] (w715335 : Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal) :
    Nat.card {g : Gal(L/K) // ∀ y : 𝓞 L, g • y - y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈ Q} =
      Nat.card (Q.inertia Gal(L/K)) := by
  have w563765 : Q.under (𝓞 K) = v.asIdeal := w715335
  haveI : Q.IsMaximal :=
    Ideal.isMaximal_of_isIntegral_of_isMaximal_under Q (by rw [w563765]; exact v.isMaximal)
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q
  have h0 : ∀ y : 𝓞 L, σ ^ j • y - y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈ Q := by
    intro y
    have h := w082359 hσ j y
    rwa [w563765] at h
  exact Nat.card_congr
    { toFun := fun g => ⟨g.1 * (σ ^ j)⁻¹, w598867 g.2 h0⟩
      invFun := fun h => ⟨h.1 * σ ^ j, w060102 h0 h.2⟩
      left_inv := fun g => Subtype.ext (inv_mul_cancel_right _ _)
      right_inv := fun h => Subtype.ext (mul_inv_cancel_right _ _) }

theorem w910971 (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) :
    (w856676 (L := L) v j).ncard =
      (v.asIdeal.primesOver (𝓞 L)).ncard * v.asIdeal.ramificationIdxIn (𝓞 L) := by
  classical
  haveI : Finite (v.asIdeal.primesOver (𝓞 L)) :=
    (IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 L)).to_subtype
  letI := Fintype.ofFinite (v.asIdeal.primesOver (𝓞 L))
  let e : w856676 (L := L) v j ≃ Σ Q : v.asIdeal.primesOver (𝓞 L),
      {g : Gal(L/K) // ∀ y : 𝓞 L, g • y - y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈
        (Q : Ideal (𝓞 L))} :=
    { toFun := fun x => ⟨⟨x.1.1, x.2.1, ⟨x.2.2.1.symm⟩⟩, ⟨x.1.2, x.2.2.2⟩⟩
      invFun := fun s => ⟨(s.1.1, s.2.1), s.1.2.1, s.1.2.2.over.symm, s.2.2⟩
      left_inv := fun x => rfl
      right_inv := fun s => rfl }
  have w220495 : ∀ Q : v.asIdeal.primesOver (𝓞 L),
      Nat.card {g : Gal(L/K) // ∀ y : 𝓞 L, g • y - y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈
        (Q : Ideal (𝓞 L))} = v.asIdeal.ramificationIdxIn (𝓞 L) := by
    rintro ⟨Q, hQp, w070215⟩
    haveI := hQp
    haveI := w070215
    rw [w252802 v j Q w070215.over.symm]
    exact Ideal.card_inertia_eq_ramificationIdxIn v.asIdeal Q
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_sigma,
    Finset.sum_congr rfl (fun Q _ => w220495 Q), Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

end w812033

theorem w899492 [IsGalois K L] (v : HeightOneSpectrum (𝓞 K)) (j : ℕ)
    (Q : Ideal (𝓞 L)) (hQ : Q.IsPrime) (w715335 : Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal) :
    Nat.card (𝓞 K ⧸ v.asIdeal) ^ Module.finrank K L =
      Nat.card (𝓞 L ⧸ Q) ^ (w856676 (L := L) v j).ncard := by
  haveI := hQ
  haveI : Q.LiesOver v.asIdeal := ⟨w715335.symm⟩
  have w771404 :=
    Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn v.asIdeal (𝓞 L) Gal(L/K)
  rw [Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal Q Gal(L/K), IsGalois.card_aut_eq_finrank] at w771404
  have hnorm := Ideal.absNorm_pow_inertiaDeg (p := v.asIdeal) (q := Q)
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Submodule.cardQuot_apply] at hnorm
  rw [w812033.w910971 v j, ← hnorm, ← w771404, ← pow_mul]
  congr 1
  ring

end w920300.v335278.w836546
