import P.M89221

noncomputable section

open Module NumberField IsDedekindDomain

namespace w341306

lemma w355143.v509008 {L : Type} [Field L] (O : ValuationSubring L) {z : L} (hz : IsIntegral ℤ z) : z ∈ O := by
  have h1 : IsIntegral O z := hz.tower_top
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 h1
  exact y.2

lemma w355143.v807956 {L : Type} [Field L] [NumberField L] (O : ValuationSubring L) {x : L} (hx : x ∈ O) :
    ∃ a s : 𝓞 L, O.valuation (s : L) = 1 ∧ x * s = a := by
  let ι : 𝓞 L →+* O := (algebraMap (𝓞 L) L).codRestrict O fun z => w355143.v509008 O z.isIntegral_coe
  have h0 : ∀ s : 𝓞 L, O.valuation (s : L) ≤ 1 := fun s => O.valuation_le_one (ι s)
  have h1 : ∀ s : 𝓞 L, s ∉ (IsLocalRing.maximalIdeal O).comap ι → O.valuation (s : L) = 1 := fun s hs =>
    (h0 s).eq_or_lt.resolve_right fun h => hs ((O.valuation_lt_one_iff (ι s)).2 h)
  by_cases hP : (IsLocalRing.maximalIdeal O).comap ι = ⊥
  · obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 L)) x
    exact ⟨a, s, h1 _ (by rw [hP]; exact nonZeroDivisors.ne_zero s.2), h⟩
  · obtain ⟨a, s, h | h⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_or_mul_eq (K := L) ⟨_, inferInstance, hP⟩ x
    · exact ⟨a, s, h1 _ s.2, h⟩
    · refine ⟨s, a, le_antisymm (h0 a) ?_, h⟩
      have h2 : O.valuation x * O.valuation (a : L) = 1 := by
        rw [← map_mul]
        exact (congrArg O.valuation h).trans (h1 _ s.2)
      exact h2.ge.trans (mul_le_of_le_one_left' ((O.valuation_le_one_iff x).2 hx))

lemma w355143.w967193 {L : Type} [Field L] [NumberField L] (O : ValuationSubring L) (ρ : L ≃+* L)
    (h : ∀ z : 𝓞 L, O.valuation (ρ z - z) < 1) (x : L) (hx : x ∈ O) : O.valuation (ρ x - x) < 1 := by
  obtain ⟨a, s, h1, h2⟩ := w355143.v807956 O hx
  have h3 : O.valuation (ρ s) = 1 := (O.valuation.map_eq_of_sub_lt (by rw [h1]; exact h s)).trans h1
  have h4 : (ρ x - x) * ρ s = (ρ a - a) - x * (ρ s - s) := by
    rw [← h2, map_mul]
    ring
  have h5 : O.valuation (x * (ρ s - s)) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff x).2 hx)).trans_lt (h s)
  have w911673 := O.valuation.map_sub_lt (h a) h5
  rwa [← h4, map_mul, h3, mul_one] at w911673

lemma w355143.v757872 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (O : ValuationSubring L)
    (hI : ∀ σ : L ≃+* L, (∀ x ∈ O, O.valuation (σ x - x) < 1) → ∀ x, σ x = x) (y : L)
    (hy : ∀ z : L, IsIntegral ℤ z → ∃ t : ℤ, Algebra.trace ℚ L (z * y) = t) : y ∈ O := by
  have hi : ∀ (σ : L ≃ₐ[ℚ] L) (z : 𝓞 L), IsIntegral ℤ (σ z) := fun σ z =>
    z.isIntegral_coe.map (σ : L →+* L).toIntAlgHom
  let ι : (L ≃ₐ[ℚ] L) → 𝓞 L →+* O := fun σ => ((σ : L →+* L).comp (algebraMap (𝓞 L) L)).codRestrict O fun z =>
    w355143.v509008 O (hi σ z)
  let χ : (L ≃ₐ[ℚ] L) → 𝓞 L →* IsLocalRing.ResidueField O := fun σ => ((IsLocalRing.residue O).comp (ι σ) : 𝓞 L →+* _)
  have hz : ∀ a : O, IsLocalRing.residue O a = 0 ↔ O.valuation (a : L) < 1 := fun a =>
    (IsLocalRing.residue_eq_zero_iff a).trans (O.valuation_lt_one_iff a)
  have hχ : Function.Injective χ := fun σ τ h => by
    have h1 := hI (τ.symm.trans σ).toRingEquiv (w355143.w967193 O _ fun z => by
      have h2 : IsLocalRing.residue O (ι σ ⟨_, hi τ.symm z⟩) = IsLocalRing.residue O (ι τ ⟨_, hi τ.symm z⟩) :=
        DFunLike.congr_fun h ⟨_, hi τ.symm z⟩
      rw [← sub_eq_zero, ← map_sub, hz] at h2
      have h3 : O.valuation (σ (τ.symm z) - τ (τ.symm z)) < 1 := h2
      rwa [τ.apply_symm_apply] at h3)
    refine AlgEquiv.ext fun x => ?_
    have h4 : σ (τ.symm (τ x)) = τ x := h1 (τ x)
    rwa [τ.symm_apply_apply] at h4
  obtain ⟨σ₀, h0⟩ := Finite.exists_max fun σ : L ≃ₐ[ℚ] L => O.valuation (σ y)
  refine (O.valuation_le_one_iff y).1 (le_trans (h0 1) (not_lt.1 fun h1 => ?_))
  have hp := zero_lt_one.trans h1
  have w713276 : σ₀ y ≠ 0 := O.valuation.pos_iff.1 hp
  let c : (L ≃ₐ[ℚ] L) → O := fun σ => ⟨σ y / σ₀ y, (O.valuation_le_one_iff _).1 (by
    rw [map_div₀]
    exact (div_le_one₀ hp).2 (h0 σ))⟩
  have h2 := Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom (𝓞 L) (IsLocalRing.ResidueField O)).comp χ hχ)
    (fun σ => IsLocalRing.residue O (c σ)) (funext fun z => by
      obtain ⟨t, ht⟩ := hy z z.isIntegral_coe
      have h3 := trace_eq_sum_automorphisms (K := ℚ) ((z : L) * y)
      have h4 : ((∑ σ, c σ * ι σ z : O) : L) = t / σ₀ y := by
        rw [ht, map_intCast] at h3
        rw [h3, Finset.sum_div, AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        show σ y / σ₀ y * σ z = _
        rw [map_mul]
        ring
      have h5 : IsLocalRing.residue O (∑ σ, c σ * ι σ z) = 0 := by
        rw [hz, h4, map_div₀, div_lt_one₀ hp]
        exact ((O.valuation_le_one_iff _).2 (intCast_mem O t)).trans_lt h1
      rw [map_sum] at h5
      rw [Finset.sum_apply]
      exact h5) σ₀
  have w911673 : O.valuation (σ₀ y / σ₀ y) < 1 := (hz _).1 h2
  rw [div_self w713276, map_one] at w911673
  exact lt_irrefl _ w911673

lemma w355143.v375454 {L : Type} [Field L] [NumberField L] (c : ℕ)
    (h : ∀ y : L, (∀ z : L, IsIntegral ℤ z → ∃ t : ℤ, Algebra.trace ℚ L (z * y) = t) → IsIntegral ℤ ((c : L) * y)) :
    discr L ∣ (c : ℤ) ^ finrank ℚ L := by
  classical
  obtain ⟨d, hd⟩ : ∃ d : Free.ChooseBasisIndex ℤ (𝓞 L) → L, ∀ i j, Algebra.trace ℚ L (d i * integralBasis L j) =
      if j = i then 1 else 0 :=
    ⟨_, LinearMap.BilinForm.apply_dualBasis_left (traceForm_nondegenerate ℚ L) (integralBasis L)⟩
  have h1 : ∀ (w : 𝓞 L) (x : L), Algebra.trace ℚ L (x * w) =
      ∑ i, ((RingOfIntegers.basis L).repr w i : ℚ) * Algebra.trace ℚ L (x * integralBasis L i) := fun w x => by
    conv_lhs => rw [← (integralBasis L).sum_repr (w : L)]
    simp only [Finset.mul_sum, map_sum, mul_smul_comm, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => congrArg (· * _) (integralBasis_repr_apply L w i)
  have h2 : ∀ i, IsIntegral ℤ ((c : L) * d i) := fun i => h _ fun z hz => ⟨(RingOfIntegers.basis L).repr ⟨z, hz⟩ i, by
    rw [mul_comm]
    refine (h1 ⟨z, hz⟩ (d i)).trans ?_
    simp only [hd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]⟩
  let U : Matrix _ _ ℤ := Matrix.of fun i j => (RingOfIntegers.basis L).repr ⟨_, h2 j⟩ i
  have h3 : Algebra.traceMatrix ℚ (integralBasis L) * (Int.castRingHom ℚ).mapMatrix U = (c : ℚ) • 1 := by
    ext i j
    have h4 : Algebra.trace ℚ L (integralBasis L i * ((c : L) * d j)) = _ := h1 ⟨_, h2 j⟩ (integralBasis L i)
    rw [mul_comm, mul_assoc, ← nsmul_eq_mul, map_nsmul, hd, nsmul_eq_mul] at h4
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, h4, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have h5 := congrArg Matrix.det h3
  rw [Matrix.det_mul, ← RingHom.map_det, ← Algebra.discr_def, ← coe_discr, Matrix.det_smul, Matrix.det_one, mul_one,
    ← finrank_eq_card_basis (integralBasis L), eq_intCast] at h5
  exact ⟨U.det, by exact_mod_cast h5.symm⟩

lemma w355143.v233583 (L : Type) [Field L] [NumberField L] (N r : ℕ) (hN : 0 < N) (hG : IsGalois ℚ L) (hr : finrank ℚ L ≤ r)
    (hI : ∀ O : ValuationSubring L, O.valuation (N : L) = 1 → ∀ σ : L ≃+* L,
      (∀ x ∈ O, O.valuation (σ x - x) < 1) → ∀ x, σ x = x)
    (h : ∀ y : L, (∀ z : L, IsIntegral ℤ z → ∃ t : ℤ, Algebra.trace ℚ L (z * y) = t) →
      (∀ O : ValuationSubring L, O.valuation (N : L) = 1 → y ∈ O) → IsIntegral ℤ (((finrank ℚ L * N : ℕ) : L) * y)) :
    |discr L| ≤ ((r * N) ^ r : ℕ) := by
  have h0 : 0 < finrank ℚ L * N := Nat.mul_pos finrank_pos hN
  have h1 := w355143.v375454 (finrank ℚ L * N) fun y hy => h y hy fun O hO => w355143.v757872 O (hI O hO) y hy
  refine (Int.le_of_dvd (pow_pos (Int.natCast_pos.2 h0) _) ((abs_dvd _ _).2 h1)).trans ?_
  exact_mod_cast (Nat.pow_le_pow_right h0 hr).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right N hr) r)

lemma w355143.den (T : Set ℚ) (hT : T.Finite) : ∃ N : ℕ, 0 < N ∧ ∀ (L : Type) [Field L] [CharZero L] (O : ValuationSubring L),
    O.valuation (N : L) = 1 → ∀ t ∈ T, (t : L) ∈ O := by
  refine ⟨∏ t ∈ hT.toFinset, t.den, Finset.prod_pos fun t _ => t.den_pos, fun L _ _ O hO t ht => ?_⟩
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun t : ℚ => t.den) (hT.mem_toFinset.2 ht)
  have h1 : (t : L) * (t.den * m : ℕ) = (t.num * m : ℤ) := by
    rw [Nat.cast_mul, ← mul_assoc, Int.cast_mul, Int.cast_natCast]
    congr 1
    exact_mod_cast congrArg (Rat.cast : ℚ → L) (Rat.mul_den_eq_num t)
  have h2 := (O.valuation_le_one_iff _).2 (intCast_mem O (t.num * m))
  rwa [← h1, ← hm, map_mul, hO, mul_one, O.valuation_le_one_iff] at h2

lemma w355143.v044035 (Ω : Type) [Field Ω] [CharZero Ω] (B : ℕ) : ∃ M : IntermediateField ℚ Ω, FiniteDimensional ℚ M ∧
    ∀ (L : IntermediateField ℚ Ω) [NumberField L], |discr L| ≤ B → L ≤ M := by
  have h := finite_of_discr_bdd Ω B
  have := h.to_subtype
  have h1 := fun K : h.toFinset => K.1.2
  exact ⟨⨆ K : h.toFinset, K.1.1, inferInstance, fun L hL h2 =>
    le_iSup (fun K : h.toFinset => K.1.1) ⟨⟨L, hL.to_finiteDimensional⟩, h.mem_toFinset.2 h2⟩⟩

theorem w289409 : w187995 → v212767 → w156412 := by
  intro w627172 hull Ω _ A hA T r hT
  have : CharZero Ω := algebraRat.charZero Ω
  obtain rfl : A = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  obtain ⟨N, hN, hden⟩ := w355143.den T hT
  obtain ⟨M, hM, h⟩ := w355143.v044035 Ω ((r.factorial * N) ^ r.factorial)
  refine ⟨M, hM, fun y hy hU => ?_⟩
  obtain ⟨L, h1, h2, h3, h4, -, h5⟩ := hull ℚ Ω T {y} fun z hz => Finset.mem_singleton.1 hz ▸ hU
  have hL : NumberField L := @NumberField.mk _ _ inferInstance h2
  rw [Finset.prod_singleton] at h4
  refine h L (w355143.v233583 L N _ hN h3 (h4.trans (Nat.factorial_le hy)) (fun O hO σ hσ x => ?_)
    fun z hz hO => (w627172 L z hz).2 N h3 hO) ?_
  · exact AlgEquiv.congr_fun (h5 O (fun t ht => by
      rw [eq_ratCast]
      exact hden L O hO t ht) (AlgEquiv.ofRingEquiv (f := σ) fun q => by simp only [eq_ratCast, map_ratCast]) hσ) x
  · exact h1.ge (IntermediateField.subset_adjoin ℚ _ (Set.mem_iUnion₂.2 ⟨y, Finset.mem_singleton_self y,
      Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero (hA.isAlgebraic.isAlgebraic y).isIntegral, minpoly.aeval ℚ y⟩⟩))

end w341306
