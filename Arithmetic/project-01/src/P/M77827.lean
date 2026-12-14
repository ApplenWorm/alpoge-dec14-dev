import P.M04023
set_option autoImplicit false

noncomputable section
namespace w675311.C.w116260
open Module NumberField w341306 IntermediateField Polynomial
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω]

theorem v062926 [CharZero Ω] [IsAlgClosed Ω] {O : ValuationSubring Ω} (d : O.valuation (discr K : Ω) = 1) (φ ψ : K →ₐ[ℚ] Ω) (h : ∀ x, φ x ∈ O → O.valuation (ψ x - φ x) < 1) : ψ = φ := by
  classical
  by_contra n
  let e : Free.ChooseBasisIndex ℤ (𝓞 K) ≃ (K →ₐ[ℚ] Ω) := Fintype.equivOfCardEq (by rw [AlgHom.card, finrank_eq_card_basis (integralBasis K)])
  have m : ∀ (χ : K →ₐ[ℚ] Ω) i, χ (integralBasis K i) ∈ O := fun χ i => w355143.v509008 O (by
    rw [integralBasis_apply]
    exact (RingOfIntegers.isIntegral_coe _).map χ.toRingHom.toIntAlgHom)
  let A : Matrix _ _ O := Matrix.of fun i j => ⟨_, m (e j) i⟩
  have q := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ Ω (integralBasis K) e
  rw [← coe_discr, map_intCast, show Algebra.embeddingsMatrixReindex ℚ Ω (integralBasis K) e = O.subtype.mapMatrix A from rfl, ← RingHom.map_det] at q
  have z : IsLocalRing.residue O A.det = 0 := by
    rw [RingHom.map_det]
    refine Matrix.det_zero_of_column_eq (e.symm.injective.ne n) fun i => ?_
    change IsLocalRing.residue O _ = IsLocalRing.residue O _
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff]
    simpa [A] using h _ (m φ i)
  rw [IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff] at z
  rw [q, map_pow] at d
  exact (pow_lt_one₀ zero_le z two_ne_zero).ne d
theorem gen (j : K →+* Ω) {y : K} (h : ℚ⟮y⟯ = ⊤) {S : Subfield Ω} (m : j y ∈ S) (z : K) : j z ∈ S :=
  (adjoin_simple_le_iff (K := (S.comap j).toIntermediateField fun q => SubfieldClass.ratCast_mem _ q)).2 m (h.ge trivial)
open mixedEmbedding in
theorem v418731 {B r : ℕ} (d : |discr K| ≤ B) (l : finrank ℚ K ≤ r) : ∃ a : 𝓞 K, ℚ⟮(a : K)⟯ = ⊤ ∧ ∀ φ : K →+* ℂ, ‖φ a‖ ≤ (B * 2 ^ r + 2 : ℕ) := by
  have s : NNReal.sqrt ‖discr K‖₊ ≤ B := by
    have p := (Int.one_le_abs (discr_ne_zero K)).trans d
    rw [NNReal.sqrt_le_iff_le_sq, ← NNReal.coe_le_coe, coe_nnnorm, Int.norm_eq_abs, NNReal.coe_pow, NNReal.coe_natCast]
    exact_mod_cast d.trans (show (B : ℤ) ≤ B ^ 2 by nlinarith)
  have b : minkowskiBound K 1 < ((B * 2 ^ r + 1 : ℕ) : NNReal) := by
    have t : (1 * (B : NNReal) * 2 ^ r : ENNReal) < ((B * 2 ^ r + 1 : ℕ) : NNReal) := by
      rw [one_mul]
      exact_mod_cast Nat.lt_add_one (B * 2 ^ r)
    refine lt_of_le_of_lt ?_ t
    rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis, Units.val_one, FractionalIdeal.absNorm_one, Rat.cast_one, ENNReal.ofReal_one, one_mul,
      mixedEmbedding.finrank, volume_fundamentalDomain_latticeBasis]
    gcongr
    · exact pow_le_one₀ (by positivity) (by norm_num)
    · exact one_le_two
  obtain ⟨w⟩ : Nonempty (InfinitePlace K) := inferInstance
  rw [Nat.cast_succ]
  generalize B * 2 ^ r + 1 = H at b ⊢
  rcases w.isReal_or_isComplex with q | q
  · obtain ⟨a, p, t⟩ := exists_primitive_element_lt_of_isReal K q (b.trans_le (le_mul_of_one_le_left zero_le (by exact_mod_cast one_le_convexBodyLTFactor K)))
    exact ⟨a, p, fun φ => (t (InfinitePlace.mk φ)).le.trans (by simp)⟩
  · obtain ⟨a, p, t⟩ := exists_primitive_element_lt_of_isComplex K q (b.trans_le (le_mul_of_one_le_left zero_le (by exact_mod_cast one_le_convexBodyLT'Factor K)))
    refine ⟨a, p, fun φ => (t (InfinitePlace.mk φ)).le.trans (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)⟩
    rw [NNReal.coe_natCast]
    nlinarith [H.cast_nonneg (α := ℝ)]
theorem w361913 [CharZero Ω] (r H : ℕ) : ∃ T : Finset Ω, T.card ≤ (2 * ((H + 2) ^ r * 2 ^ r) + 1) ^ (r + 1) * r ∧ ∀ (L : Type) [Field L] [NumberField L] (j : L →+* Ω) (a : 𝓞 L),
    finrank ℚ L ≤ r → (∀ φ : L →+* ℂ, ‖φ a‖ ≤ (H + 2 : ℕ)) → j a ∈ T := by
  classical
  obtain ⟨C, hC⟩ : ∃ C, C = (H + 2) ^ r * 2 ^ r := ⟨_, rfl⟩
  refine ⟨(Fintype.piFinset fun _ : Fin (r + 1) => Finset.Icc (-C : ℤ) C).biUnion fun c => ((ofFn (r + 1) c).aroots Ω).toFinset, (Finset.card_biUnion_le_card_mul _ _ r fun c _ =>
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans (Nat.lt_succ_iff.1 (ofFn_natDegree_lt r.succ_pos c))))).trans_eq ?_, fun L _ _ j a l b => ?_⟩
  · rw [← hC, Fintype.card_piFinset_const, Int.card_Icc, show ((C : ℤ) + 1 - -C).toNat = 2 * C + 1 by omega]
  have i := a.isIntegral_coe
  have e := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ i
  have d : (minpoly ℤ (a : L)).natDegree < r + 1 := Nat.lt_succ_of_le (((minpoly.monic i).natDegree_map (algebraMap ℤ ℚ)).symm.trans_le (e ▸ (minpoly.natDegree_le _).trans l))
  refine Finset.mem_biUnion.2 ⟨toFn (r + 1) (minpoly ℤ (a : L)), Fintype.mem_piFinset.2 fun k => Finset.mem_Icc.2 (abs_le.1 ?_), ?_⟩
  · have := Embeddings.coeff_bdd_of_norm_le b k
    rw [e, coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs, max_eq_left (by exact_mod_cast (by omega))] at this
    refine le_trans (by exact_mod_cast this) (Int.ofNat_le.2 (hC ▸ Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) l) ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos l))))
  · rw [ofFn_comp_toFn_eq_id_of_natDegree_lt d, Multiset.mem_toFinset, mem_aroots]
    exact ⟨minpoly.ne_zero i, (aeval_algHom_apply j.toIntAlgHom _ _).trans (by rw [minpoly.aeval, map_zero])⟩
theorem v952775 (r : ℕ) {N : ℕ} (p : 0 < N) : (2 * (((r * N) ^ r * 2 ^ r + 2) ^ r * 2 ^ r) + 1) ^ (r + 1) * r ≤ (2 * N) ^ (r + 2) ^ 4 := by
  have a : 2 ≤ 2 * N := by omega
  have b : N ≤ 2 * N := by omega
  generalize 2 * N = x at a b
  have c : 2 ^ r ≤ x ^ r := Nat.pow_le_pow_left a r
  have d : r ≤ x ^ r := r.lt_two_pow_self.le.trans c
  have s : ∀ t e, t ≤ x ^ e → 2 * t + 2 ≤ x ^ (e + 2) := fun t e h => by
    have : 1 ≤ x ^ e := Nat.one_le_pow _ _ (by omega)
    have : 2 ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left a 2
    rw [pow_add]
    nlinarith
  have f := s ((r * N) ^ r * 2 ^ r) ((r + 1) * r + r) (by rw [pow_add, pow_mul, pow_succ]; gcongr)
  have g := s (((r * N) ^ r * 2 ^ r + 2) ^ r * 2 ^ r) (((r + 1) * r + r + 2) * r + r) (by rw [pow_add, pow_mul]; gcongr; omega)
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left ((Nat.le_succ _).trans g) _) d).trans ?_
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by omega) (Nat.le.intro (k := 5 * r ^ 3 + 19 * r ^ 2 + 26 * r + 14) (by ring))
theorem v791575 {O : ValuationSubring Ω} {a b : Ω} (p : a ∈ O) (q : b ∈ O) (n : a * b ≠ 0) (h : (a * b)⁻¹ ∈ O) : a⁻¹ ∈ O ∧ O.valuation b = 1 := by
  refine ⟨?_, le_antisymm ((O.valuation_le_one_iff _).2 q) ?_⟩
  · simpa [right_ne_zero_of_mul n] using mul_mem q h
  · have := (O.valuation_le_one_iff _).2 (mul_mem h p)
    rwa [mul_inv_rev, inv_mul_cancel_right₀ (left_ne_zero_of_mul n), map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 (right_ne_zero_of_mul n)))] at this
theorem w739387 (w627172 : w187995) (hull : v212767) [CharZero Ω] [IsAlgClosure ℚ Ω] (j : K →+* Ω) {N r : ℕ} (p : 0 < N) (l : finrank ℚ K ≤ r) (h : ∀ y, w581013 {(N : ℚ)⁻¹} (j y)) :
    |discr K| ≤ ((r.factorial * N) ^ r.factorial : ℕ) := by
  obtain ⟨y, g⟩ := Field.exists_primitive_element ℚ K
  obtain ⟨F, h1, h2, h3, h4, -, h5⟩ := hull ℚ Ω _ {j y} fun z hz => Finset.mem_singleton.1 hz ▸ h y
  have : NumberField F := @NumberField.mk _ _ inferInstance h2
  have m : j y ∈ F := h1.ge (subset_adjoin ℚ _ (Set.mem_iUnion₂.2 ⟨j y, Finset.mem_singleton_self _,
    mem_rootSet.2 ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), minpoly.aeval ℚ _⟩⟩))
  let _ := (j.codRestrict F (gen j g (S := F.toSubfield) m)).toAlgebra
  rw [Finset.prod_singleton, show minpoly ℚ (j y) = minpoly ℚ y from minpoly.algHom_eq j.toRatAlgHom j.injective y] at h4
  refine (Int.le_of_dvd (abs_pos.2 (discr_ne_zero F)) ((abs_dvd_abs _ _).2 (discr_dvd_discr K F))).trans (w355143.v233583 F N _ p h3 (h4.trans (Nat.factorial_le ((minpoly.natDegree_le y).trans l)))
    (fun O u σ s x => ?_) fun z hz u => (w627172 F z hz).2 N h3 u)
  exact AlgEquiv.congr_fun (h5 O (fun t ht => (O.valuation_le_one_iff _).1 (by rw [Set.mem_singleton_iff.1 ht, map_inv₀, map_natCast, map_inv₀, u, inv_one]))
    (AlgEquiv.ofRingEquiv (f := σ) fun q => by simp only [eq_ratCast, map_ratCast]) s) x
theorem v044035 (w627172 : w187995) (hull : v212767) [Algebra K Ω] [IsAlgClosure K Ω] {s M : ℕ} (l : finrank ℚ K ≤ s) (p : 0 < M) : ∃ T : Finset (IntermediateField K Ω),
    (T.card : ℝ) ≤ (2 * M * |(discr K : ℝ)|) ^ ((s * s).factorial + 2) ^ 4 ∧ ∀ L : IntermediateField K Ω, Module.rank K L ≤ s → (∀ y ∈ L, w581013 {(M : K)⁻¹} y) → L ∈ T := by
  classical
  have := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  have : IsAlgClosure ℚ Ω := ⟨this, .trans ℚ K Ω⟩
  have n : 0 < M * (discr K).natAbs := Nat.mul_pos p (Int.natAbs_pos.2 (discr_ne_zero K))
  obtain ⟨T, c, t⟩ := w361913 (Ω := Ω) (s * s).factorial (((s * s).factorial * (M * (discr K).natAbs)) ^ (s * s).factorial * 2 ^ (s * s).factorial)
  refine ⟨T.image fun a => K⟮a⟯, ?_, fun L r u => ?_⟩
  · rw [← Int.cast_abs, ← Nat.cast_natAbs, mul_assoc]
    exact_mod_cast Finset.card_image_le.trans (c.trans (v952775 _ n))
  have : Module.Finite K L := Module.rank_lt_aleph0_iff.1 (r.trans_lt Cardinal.natCast_lt_aleph0)
  have := NumberField.of_module_finite K L
  have d : finrank ℚ L ≤ s * s := (finrank_mul_finrank ℚ K L).ge.trans (Nat.mul_le_mul l (finrank_le_of_rank_le r))
  obtain ⟨a, g, b⟩ := v418731 (w739387 w627172 hull (algebraMap L Ω) n d fun y O o σ i => by
    have q := o _ rfl
    rw [map_inv₀, map_natCast, Nat.cast_mul] at q
    obtain ⟨q, q'⟩ := v791575 (natCast_mem O _) (natCast_mem O _) (by exact_mod_cast n.ne') q
    have f := v062926 (K := K) (O := O) (by rcases Int.natAbs_eq (discr K) with e | e <;> rw [e] <;> simpa only [Int.cast_neg, Int.cast_natCast, Valuation.map_neg] using q')
      (algebraMap K Ω).toRatAlgHom (σ.toAlgHom.comp (algebraMap K Ω).toRatAlgHom) fun x m => i _ m
    exact u y y.2 O (fun t ht => by rwa [Set.mem_singleton_iff.1 ht, map_inv₀, map_natCast]) (AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (DFunLike.congr_fun f)) i)
    (d.trans (Nat.self_le_factorial _))
  exact Finset.mem_image.2 ⟨_, t L (algebraMap L Ω) a (d.trans (Nat.self_le_factorial _)) b, le_antisymm (adjoin_simple_le_iff.2 (a : L).2) fun z m =>
    gen (algebraMap L Ω) g (S := K⟮algebraMap L Ω a⟯.toSubfield) (mem_adjoin_simple_self K _) ⟨z, m⟩⟩
end w675311.C.w116260
