module

public import P.M82919
public import P.M75049
public import P.M21485

@[expose] public section

namespace w920300.w930170.w890337

open NumberField IsDedekindDomain

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem w279159 (v : HeightOneSpectrum (𝓞 F)) : Finite (𝓞 F ⧸ v.asIdeal) := by
  refine (Ideal.absNorm_ne_zero_iff v.asIdeal).1 ?_
  rw [Ne, Ideal.absNorm_eq_zero_iff]
  exact v.ne_bot

theorem w997594 (v : HeightOneSpectrum (𝓞 F)) : 2 ≤ Nat.card (𝓞 F ⧸ v.asIdeal) := by
  haveI := w279159 v
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  letI := Ideal.Quotient.field v.asIdeal
  exact Finite.one_lt_card

theorem w129258 (I : Ideal (𝓞 F)) : Ideal.absNorm I = Nat.card (𝓞 F ⧸ I) := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]

section Galois

variable [IsGalois F E]

theorem w551470 (v : HeightOneSpectrum (𝓞 F)) (Q : Ideal (𝓞 E)) [Q.IsPrime]
    [Q.LiesOver v.asIdeal] :
    Nat.card (𝓞 E ⧸ Q) = Nat.card (𝓞 F ⧸ v.asIdeal) ^ v.asIdeal.inertiaDegIn (𝓞 E) := by
  have hnorm := Ideal.absNorm_pow_inertiaDeg (p := v.asIdeal) (q := Q)
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Submodule.cardQuot_apply] at hnorm
  rw [Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal Q Gal(E/F), hnorm]

theorem w025924 (v : HeightOneSpectrum (𝓞 F)) (Q : Ideal (𝓞 E)) [Q.IsPrime]
    [hQ : Q.LiesOver v.asIdeal] (j : ℕ) :
    (∀ y : 𝓞 E, y - y ^ (Nat.card (𝓞 F ⧸ v.asIdeal) ^ j) ∈ Q) ↔
      v.asIdeal.inertiaDegIn (𝓞 E) ∣ j := by
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  haveI : Q.IsMaximal :=
    Ideal.isMaximal_of_isIntegral_of_isMaximal_under Q (by rw [← hQ.over]; exact v.isMaximal)
  letI := Ideal.Quotient.field v.asIdeal
  letI := Ideal.Quotient.field Q
  haveI := w279159 v
  have w423175 := w997594 v
  have hcard := w551470 v Q
  haveI : Finite (𝓞 E ⧸ Q) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ (by omega))
  letI : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite _
  letI : Fintype (𝓞 E ⧸ Q) := Fintype.ofFinite _
  letI : Algebra (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) :=
    Ideal.Quotient.algebraQuotientOfLEComap (le_of_eq hQ.over)
  haveI : Module.Finite (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) := Module.Finite.of_finite
  haveI : Algebra.IsAlgebraic (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) := Algebra.IsAlgebraic.of_finite _ _
  have w674725 : Fintype.card (𝓞 F ⧸ v.asIdeal) = Nat.card (𝓞 F ⧸ v.asIdeal) :=
    Nat.card_eq_fintype_card.symm
  have hrank : Module.finrank (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) = v.asIdeal.inertiaDegIn (𝓞 E) := by
    have h := Module.card_eq_pow_finrank (K := 𝓞 F ⧸ v.asIdeal) (V := 𝓞 E ⧸ Q)
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard] at h
    exact (Nat.pow_right_injective w423175 h).symm
  have hiff : (∀ y : 𝓞 E, y - y ^ (Nat.card (𝓞 F ⧸ v.asIdeal) ^ j) ∈ Q) ↔
      FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) ^ j = 1 := by
    rw [DFunLike.ext_iff]
    simp only [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, w674725,
      AlgEquiv.one_apply]
    constructor
    · intro h z
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hy := h y
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero] at hy
      exact hy.symm
    · intro h y
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero]
      exact (h _).symm
  rw [hiff, ← orderOf_dvd_iff_pow_eq_one, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, hrank]

theorem w351896 (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) :
    {x ∈ w856676 (L := E) v j | x.2 = 1}.ncard =
      if v.asIdeal.inertiaDegIn (𝓞 E) ∣ j then (v.asIdeal.primesOver (𝓞 E)).ncard else 0 := by
  have w181343 : {x ∈ w856676 (L := E) v j | x.2 = 1} =
      if v.asIdeal.inertiaDegIn (𝓞 E) ∣ j then
        (fun Q => (Q, (1 : Gal(E/F)))) '' v.asIdeal.primesOver (𝓞 E) else ∅ := by
    ext ⟨Q, x⟩
    split_ifs with hf
    · constructor
      · rintro ⟨⟨hQ, w715335, -⟩, hx⟩
        exact ⟨Q, ⟨hQ, ⟨w715335.symm⟩⟩, by rw [show x = 1 from hx]⟩
      · rintro ⟨Q', ⟨hQ', w284997⟩, he⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        refine ⟨⟨hQ', w284997.over.symm, fun y => ?_⟩, rfl⟩
        rw [one_smul]
        exact (w025924 v Q' j).2 hf y
    · refine iff_of_false ?_ (Set.notMem_empty _)
      rintro ⟨⟨hQ, w715335, h⟩, hx⟩
      haveI := hQ
      haveI : Q.LiesOver v.asIdeal := ⟨w715335.symm⟩
      refine hf ((w025924 v Q j).1 fun y => ?_)
      have hy := h y
      rwa [show x = 1 from hx, one_smul] at hy
  rw [w181343]
  split_ifs
  · exact Set.ncard_image_of_injective _ fun a b h => (Prod.mk.inj h).1
  · exact Set.ncard_empty _

theorem w910971 (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) :
    (w856676 (L := E) v j).ncard =
      (v.asIdeal.primesOver (𝓞 E)).ncard * v.asIdeal.ramificationIdxIn (𝓞 E) := by
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨⟨Q, hQ, w715335⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 E)))
  haveI := hQ
  haveI := w715335
  have h1 := w920300.v335278.w836546.w899492 v j Q hQ w715335.over.symm
  have w771404 :=
    Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn v.asIdeal (𝓞 E) Gal(E/F)
  rw [IsGalois.card_aut_eq_finrank] at w771404
  rw [w551470 v Q, ← pow_mul, ← w771404] at h1
  have h2 := Nat.pow_right_injective (w997594 v) h1
  have hf : 0 < v.asIdeal.inertiaDegIn (𝓞 E) := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have hd : Module.finrank F E ≠ 0 := Module.finrank_pos.ne'
    rw [← w771404, h0, mul_zero, mul_zero] at hd
    exact hd rfl
  exact Nat.eq_of_mul_eq_mul_left hf (by rw [← h2]; ring)

theorem w278602 (v : HeightOneSpectrum (𝓞 F)) :
    {w : HeightOneSpectrum (𝓞 E) | w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal}.ncard =
      (v.asIdeal.primesOver (𝓞 E)).ncard := by
  have w102701 : HeightOneSpectrum.asIdeal ''
      {w : HeightOneSpectrum (𝓞 E) | w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal} =
      v.asIdeal.primesOver (𝓞 E) := by
    ext Q
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.isPrime, ⟨hw.symm⟩⟩
    · rintro ⟨hQ, w715335⟩
      have w713276 : Q ≠ ⊥ := by
        intro h
        have w573381 := w715335.over
        rw [h] at w573381
        exact v.ne_bot (w573381.trans
          (Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 E))))
      exact ⟨⟨Q, hQ, w713276⟩, w715335.over.symm, rfl⟩
  rw [← w102701, Set.ncard_image_of_injective _ fun a b h => HeightOneSpectrum.ext h]

theorem w981487 (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) (hj : 1 ≤ j) :
    ∑ᶠ (w788783 : HeightOneSpectrum (𝓞 E) × ℕ)
        (_ : w788783.1.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal ∧ 1 ≤ w788783.2 ∧
          Ideal.absNorm w788783.1.asIdeal ^ w788783.2 = Ideal.absNorm v.asIdeal ^ j),
        (1 : ℂ) / w788783.2 =
      if v.asIdeal.inertiaDegIn (𝓞 E) ∣ j then
        ((v.asIdeal.primesOver (𝓞 E)).ncard : ℂ) / ((j / v.asIdeal.inertiaDegIn (𝓞 E) : ℕ) : ℂ)
      else 0 := by
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  set f := v.asIdeal.inertiaDegIn (𝓞 E) with w059655
  set A := {w : HeightOneSpectrum (𝓞 E) | w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal}
    with w880115
  have hf : 0 < f := by
    obtain ⟨⟨Q, hQ, w715335⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 E)))
    haveI := hQ
    haveI := w715335
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have h := w551470 v Q
    rw [← w059655, h0, pow_zero] at h
    haveI : Q.IsMaximal :=
      Ideal.isMaximal_of_isIntegral_of_isMaximal_under Q (by rw [← w715335.over]; exact v.isMaximal)
    letI := Ideal.Quotient.field Q
    haveI : Finite (𝓞 E ⧸ Q) := Nat.finite_of_card_ne_zero (by rw [h]; exact one_ne_zero)
    exact absurd h (Finite.one_lt_card (α := 𝓞 E ⧸ Q)).ne'
  have h2 : 2 ≤ Ideal.absNorm v.asIdeal := by rw [w129258]; exact w997594 v
  have w500537 : ∀ w ∈ A, ∀ k : ℕ,
      Ideal.absNorm w.asIdeal ^ k = Ideal.absNorm v.asIdeal ^ j ↔ f * k = j := by
    intro w hw k
    haveI : w.asIdeal.LiesOver v.asIdeal := ⟨hw.symm⟩
    have hw' : Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal ^ f := by
      rw [w129258, w129258, w551470 v w.asIdeal]
    rw [hw', ← pow_mul]
    exact (Nat.pow_right_injective h2).eq_iff
  have w052411 : A.Finite := w920300.v335278.w836546.w669268 (K := F) E v
  have hS : {w788783 : HeightOneSpectrum (𝓞 E) × ℕ |
      w788783.1.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal ∧ 1 ≤ w788783.2 ∧
        Ideal.absNorm w788783.1.asIdeal ^ w788783.2 = Ideal.absNorm v.asIdeal ^ j} =
      if f ∣ j then (fun w => (w, j / f)) '' A else ∅ := by
    ext ⟨w, k⟩
    split_ifs with w316654
    · constructor
      · rintro ⟨hw, -, hN⟩
        have hk := (w500537 w hw k).1 hN
        refine ⟨w, hw, ?_⟩
        rw [← hk, Nat.mul_div_cancel_left k hf]
      · rintro ⟨w', hw', he⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact ⟨hw', Nat.div_pos (Nat.le_of_dvd (by omega) w316654) hf,
          (w500537 w' hw' _).2 (Nat.mul_div_cancel' w316654)⟩
    · refine iff_of_false ?_ (Set.notMem_empty _)
      rintro ⟨hw, -, hN⟩
      exact w316654 ⟨k, ((w500537 w hw k).1 hN).symm⟩
  change ∑ᶠ w788783 ∈ {w788783 : HeightOneSpectrum (𝓞 E) × ℕ |
      w788783.1.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal ∧ 1 ≤ w788783.2 ∧
        Ideal.absNorm w788783.1.asIdeal ^ w788783.2 = Ideal.absNorm v.asIdeal ^ j}, (1 : ℂ) / w788783.2 = _
  rw [hS]
  split_ifs with w316654
  · rw [finsum_mem_image fun a _ b _ h => (Prod.mk.inj h).1,
      finsum_mem_eq_finite_toFinset_sum _ w052411]
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card A w052411, w880115, w278602,
      mul_one_div]
  · exact finsum_mem_empty

end Galois

open scoped Classical in
theorem w368648 [IsGalois F E] (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) (hj : 1 ≤ j) :
    w008144 (L := E) (fun x : Gal(E/F) => if x = 1 then (Module.finrank F E : ℂ) else 0) v j / j =
      ∑ᶠ (w788783 : HeightOneSpectrum (𝓞 E) × ℕ)
        (_ : w788783.1.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal ∧ 1 ≤ w788783.2 ∧
          Ideal.absNorm w788783.1.asIdeal ^ w788783.2 = Ideal.absNorm v.asIdeal ^ j),
        (1 : ℂ) / w788783.2 := by
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  have w771404 := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn v.asIdeal (𝓞 E) Gal(E/F)
  rw [IsGalois.card_aut_eq_finrank] at w771404
  have w579870 : Module.finrank F E ≠ 0 := Module.finrank_pos.ne'
  have w510055 := w920300.v335278.w836546.w601922 (L := E) v j
  have hnum : ∑ᶠ x ∈ w856676 (L := E) v j,
      (if x.2 = 1 then (Module.finrank F E : ℂ) else 0) =
      (({x ∈ w856676 (L := E) v j | x.2 = 1}.ncard : ℕ) : ℂ) * Module.finrank F E := by
    rw [finsum_mem_eq_finite_toFinset_sum _ w510055, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul]
    congr 2
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp
  unfold w008144
  rw [hnum, w351896, w910971, w981487 v j hj, ← w771404]
  split_ifs with w316654
  · obtain ⟨t, rfl⟩ := w316654
    have hg0 : (v.asIdeal.primesOver (𝓞 E)).ncard ≠ 0 := fun h => w579870 (by rw [← w771404, h, zero_mul])
    have he0 : v.asIdeal.ramificationIdxIn (𝓞 E) ≠ 0 := fun h =>
      w579870 (by rw [← w771404, h, zero_mul, mul_zero])
    have w029106 : v.asIdeal.inertiaDegIn (𝓞 E) ≠ 0 := fun h =>
      w579870 (by rw [← w771404, h, mul_zero, mul_zero])
    have w846707 : t ≠ 0 := by
      rintro rfl
      simp at hj
    rw [Nat.mul_div_cancel_left t (Nat.pos_of_ne_zero w029106)]
    push_cast
    field_simp
  · simp

end w920300.w930170.w890337
