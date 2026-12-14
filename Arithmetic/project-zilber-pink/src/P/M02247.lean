module

public import P.M29208

@[expose] public section

namespace w883580

open NumberField Ideal

variable {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w376350 {p : ℕ} (hp : p.Prime) : (span {(p : ℤ)}).IsMaximal := by
  have : Fact p.Prime := ⟨hp⟩
  exact Int.ideal_span_isMaximal_of_prime p

omit [IsGalois ℚ L] in
theorem v449516 {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 L)}
    (hP : P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)) : P ≠ ⊥ := by
  rintro rfl
  have := hP.2
  have h := Ideal.over_def (⊥ : Ideal (𝓞 L)) (span {(p : ℤ)})
  rw [Ideal.under, Ideal.comap_bot_of_injective _ (algebraMap ℤ (𝓞 L)).injective_int] at h
  exact (Nat.cast_ne_zero.mpr hp.ne_zero : (p : ℤ) ≠ 0) (Ideal.span_singleton_eq_bot.mp h)

omit [IsGalois ℚ L] in
theorem v139016 {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 L)}
    (hP : P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)) : P.IsMaximal :=
  hP.1.isMaximal (v449516 hp hP)

omit [IsGalois ℚ L] in
theorem w534850 {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 L)}
    (hP : P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)) : Finite (𝓞 L ⧸ P) :=
  P.finiteQuotientOfFreeOfNeBot (v449516 hp hP)

omit [NumberField L] [IsGalois ℚ L] in
theorem w329775 {p : ℕ} {P : Ideal (𝓞 L)}
    (hP : P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)) : Nat.card (ℤ ⧸ P.under ℤ) = p := by
  have := hP.2
  rw [← Ideal.over_def P (span {(p : ℤ)}), Int.card_ideal_quot]

omit [IsGalois ℚ L] in
theorem v700045 (p : ℕ) : ((span {(p : ℤ)}).primesOver (𝓞 L)).Finite :=
  Algebra.QuasiFinite.finite_primesOver _

theorem w612083 {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 L)}
    (hP : P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)) : ∃ σ : L ≃ₐ[ℚ] L, IsArithFrobAt ℤ σ P := by
  have := hP.1
  have := w534850 hp hP
  exact IsArithFrobAt.exists_of_isInvariant ℤ (L ≃ₐ[ℚ] L) P

theorem w449742 {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discr L) {P : Ideal (𝓞 L)}
    (hP : P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)) {σ τ : L ≃ₐ[ℚ] L}
    (hσ : IsArithFrobAt ℤ σ P) (hτ : IsArithFrobAt ℤ τ P) : σ = τ := by
  have := hP.1
  have := hP.2
  have hmax := v139016 hp hP
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have : Algebra.IsUnramifiedAt ℤ P :=
    (not_dvd_discr_iff_forall_liesOver L (𝓞 L) hprime).mp hd P hmax inferInstance
  have hQ : P.primeCompl ≤ nonZeroDivisors (𝓞 L) := fun x hx =>
    mem_nonZeroDivisors_of_ne_zero fun h => hx (h ▸ P.zero_mem)
  have h := AlgHom.IsArithFrobAt.eq_of_isUnramifiedAt hσ hτ hQ
  have := IsGaloisGroup.faithful ℤ (G := L ≃ₐ[ℚ] L) (B := 𝓞 L)
  exact eq_of_smul_eq_smul fun x => DFunLike.congr_fun h x

theorem w042425 {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discr L) {P : Ideal (𝓞 L)}
    (hP : P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)) : P.inertia (L ≃ₐ[ℚ] L) = ⊥ := by
  obtain ⟨σ, hσ⟩ := w612083 hp hP
  refine (Subgroup.eq_bot_iff_forall _).mpr fun τ hτ => ?_
  have h : IsArithFrobAt ℤ (τ * σ) P := fun x => by
    have h1 := Ideal.mem_inertia.mp hτ (σ • x)
    have h2 : σ • x - x ^ Nat.card (ℤ ⧸ P.under ℤ) ∈ P := hσ x
    have e : (MulSemiringAction.toAlgHom ℤ (𝓞 L) (τ * σ)) x - x ^ Nat.card (ℤ ⧸ P.under ℤ) =
        (τ • σ • x - σ • x) + (σ • x - x ^ Nat.card (ℤ ⧸ P.under ℤ)) := by
      rw [MulSemiringAction.toAlgHom_apply, mul_smul]
      ring
    rw [e]
    exact add_mem h1 h2
  exact mul_eq_right.mp (w449742 hp hd hP h hσ)

theorem w454545 {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discr L) :
    Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)} =
      ∑ c : L ≃ₐ[ℚ] L, Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) ∧
        IsArithFrobAt ℤ c P} := by
  have hfin : Finite {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)} :=
    (v700045 (L := L) p).to_subtype
  choose f hf using fun P : {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)} =>
    w612083 hp P.2
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  refine Finset.sum_congr rfl fun c _ => Nat.card_congr ?_
  exact
    { toFun := fun P => ⟨P.1.1, P.1.2, by obtain ⟨Q, hQ⟩ := P; subst hQ; exact hf Q⟩
      invFun := fun P => ⟨⟨P.1, P.2.1⟩, w449742 hp hd P.2.1 (hf _) P.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

omit [IsGalois ℚ L] in
theorem w138071 {p : ℕ} (hp : p.Prime) :
    Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)} ≠ 0 := by
  have := w376350 hp
  have : Finite {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)} :=
    (v700045 (L := L) p).to_subtype
  have : Nonempty {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)} :=
    (inferInstance : Nonempty ((span {(p : ℤ)}).primesOver (𝓞 L)))
  exact Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩

theorem w959775 {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discr L)
    {P : Ideal (𝓞 L)} (hP : P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)) :
    Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)} * P.inertiaDeg ℤ =
      Module.finrank ℚ L := by
  have := w376350 hp
  have := hP.1
  have := hP.2
  have h := Ideal.ncard_primesOver_mul_card_inertia_mul_finrank (G := L ≃ₐ[ℚ] L)
    (span {(p : ℤ)}) P
  rw [w042425 hp hd hP, Subgroup.card_bot, mul_one, IsGalois.card_aut_eq_finrank] at h
  rw [← h, ← Nat.card_coe_set_eq]

omit [IsGalois ℚ L] in
theorem v147938 {p : ℕ} {P : Ideal (𝓞 L)}
    (hP : P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)) : absNorm P = p ^ P.inertiaDeg ℤ := by
  have := hP.1
  have := hP.2
  rw [← Ideal.natAbs_pow_inertiaDeg (p : ℤ) P, Int.natAbs_natCast]

omit [IsGalois ℚ L] in
theorem w075911 {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 L)}
    (hP : P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)) :
    absNorm P = p ↔ ∀ x : 𝓞 L, x - x ^ p ∈ P := by
  have := v139016 hp hP
  have := w534850 hp hP
  let := Ideal.Quotient.field P
  have := Fintype.ofFinite (𝓞 L ⧸ P)
  have hcard : absNorm P = Fintype.card (𝓞 L ⧸ P) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have key : (∀ x : 𝓞 L, x - x ^ p ∈ P) ↔ ∀ y : 𝓞 L ⧸ P, y ^ p = y := by
    constructor
    · intro h y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [← map_pow, eq_comm]
      exact Ideal.Quotient.eq.mpr (h x)
    · intro h x
      refine Ideal.Quotient.eq.mp ?_
      rw [map_pow]
      exact (h _).symm
  rw [key]
  constructor
  · intro h y
    rw [← h, hcard]
    exact FiniteField.pow_card y
  · intro h
    have hle : Fintype.card (𝓞 L ⧸ P) ≤ p := by
      have hp1 := hp.one_lt
      have h0 := FiniteField.X_pow_card_sub_X_ne_zero (𝓞 L ⧸ P) hp1
      rw [← FiniteField.X_pow_card_sub_X_natDegree_eq (𝓞 L ⧸ P) hp1]
      refine Polynomial.card_le_degree_of_subset_roots fun y _ => ?_
      rw [Polynomial.mem_roots h0, Polynomial.IsRoot.def]
      simp [h y]
    have hf := Ideal.inertiaDeg_pos P ℤ
    have e : p ^ P.inertiaDeg ℤ = Fintype.card (𝓞 L ⧸ P) :=
      (v147938 hP).symm.trans hcard
    rw [← e] at hle
    have h1 : P.inertiaDeg ℤ ≤ 1 := by
      by_contra hc
      have h2 := Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ P.inertiaDeg ℤ)
      have h3 : p < p ^ 2 := by nlinarith [hp.two_le]
      omega
    rw [hcard, ← e, show P.inertiaDeg ℤ = 1 by omega, pow_one]

omit [IsGalois ℚ L] in
theorem w866996 {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 L)}
    (hP : P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)) :
    IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) P ↔ absNorm P = p := by
  rw [w075911 hp hP]
  refine forall_congr' fun x => ?_
  rw [MulSemiringAction.toAlgHom_apply, one_smul, w329775 hP]

omit [IsGalois ℚ L] in
theorem w047989 {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 L)} (hPp : P.IsPrime)
    (hn : absNorm P = p) : P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) := by
  refine ⟨hPp, ⟨?_⟩⟩
  have hmem : (p : ℤ) ∈ P.under ℤ := by
    rw [Ideal.under, Ideal.mem_comap, map_natCast, ← hn]
    exact Ideal.absNorm_mem P
  exact (w376350 hp).eq_of_le (IsPrime.under ℤ P).ne_top
    ((span_singleton_le_iff_mem _).mpr hmem)

theorem w806302 {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discr L)
    (q : (L ≃ₐ[ℚ] L) → Prop) [DecidablePred q] :
    Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) ∧
        ∃ c, q c ∧ IsArithFrobAt ℤ c P} =
      ∑ c ∈ Finset.univ.filter q, Nat.card {P : Ideal (𝓞 L) //
        P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) ∧ IsArithFrobAt ℤ c P} := by
  have : Finite {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)} :=
    (v700045 (L := L) p).to_subtype
  have : Finite {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) ∧
      ∃ c, q c ∧ IsArithFrobAt ℤ c P} :=
    Finite.of_injective
      (fun P => (⟨P.1, P.2.1⟩ : {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)}))
      fun a b h => Subtype.ext (by have h' := congrArg Subtype.val h; exact h')
  choose f hf using fun P : {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) ∧
      ∃ c, q c ∧ IsArithFrobAt ℤ c P} => P.2.2
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs with hc
  · refine Nat.card_congr ?_
    exact
      { toFun := fun P => ⟨P.1.1, P.1.2.1, by obtain ⟨Q, hQ⟩ := P; subst hQ; exact (hf Q).2⟩
        invFun := fun P => ⟨⟨P.1, P.2.1, c, hc, P.2.2⟩,
          w449742 hp hd P.2.1 (hf _).2 P.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  · rw [Nat.card_eq_zero]
    left
    exact ⟨fun P => hc (P.2 ▸ (hf P.1).1)⟩

end w883580
