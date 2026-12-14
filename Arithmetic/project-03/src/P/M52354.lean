import P.M02070

namespace w595962

open MvPolynomial w277889

def w865603 {D ι : Type} (N r : ℕ) (H : Set D) (x : D → ι → ℂ) (f : D → ℂ) : Prop :=
  ∃ (q : Polynomial (MvPolynomial ι ℤ)) (a : ℤ), a ≠ 0 ∧ a.natAbs ≤ N ∧ q.natDegree ≤ r ∧ q.leadingCoeff = C a ∧
    ∀ d ∈ H, q.eval₂ (aeval (x d)).toRingHom (f d) = 0

variable {D ι : Type} {N r : ℕ} {H : Set D} {x : D → ι → ℂ} {f : D → ℂ}

theorem w865603.mono {N' r' : ℕ} (h : w865603 N r H x f) (hN : N ≤ N') (hr : r ≤ r') : w865603 N' r' H x f := by
  obtain ⟨q, a, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨q, a, h₁, h₂.trans hN, h₃.trans hr, h₄⟩

theorem w865603.transfer {D' ι' : Type} {H' : Set D'} {x' : D' → ι' → ℂ} {f' : D' → ℂ} (h : w865603 N r H x f)
    (P : ι → MvPolynomial ι' ℤ) (k : ∀ d' ∈ H', ∃ d ∈ H, f d = f' d' ∧ ∀ i, x d i = aeval (x' d') (P i)) :
    w865603 N r H' x' f' := by
  obtain ⟨q, a, h₁, h₂, h₃, h₄, h⟩ := h
  have e : (aeval P : MvPolynomial ι ℤ →ₐ[ℤ] MvPolynomial ι' ℤ).toRingHom q.leadingCoeff = C a := by simp [h₄]
  refine ⟨q.map (aeval P : MvPolynomial ι ℤ →ₐ[ℤ] MvPolynomial ι' ℤ).toRingHom, a, h₁, h₂,
    Polynomial.natDegree_map_le.trans h₃, (Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _
      (e.trans_ne (C_ne_zero.2 h₁))).trans e, fun d' hd' => ?_⟩
  obtain ⟨d, hd, hf, hx⟩ := k d' hd'
  rw [Polynomial.eval₂_map, ← hf, ← h d hd]
  congr 1
  exact ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [hx]

theorem w865603.w186470 {n e : ℕ} (hn : n ≠ 0) (he : e ≠ 0) (h : w865603 N r H x fun d => n * f d ^ e) :
    w865603 (N * n ^ r) (r * e) H x f := by
  obtain ⟨q, a, h₁, h₂, h₃, h₄, h⟩ := h
  have n0 : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have deg := Polynomial.natDegree_C_mul_X_pow e _ ((C_ne_zero (σ := ι)).2 n0)
  refine ⟨q.comp (Polynomial.C (C (n : ℤ)) * Polynomial.X ^ e), a * n ^ q.natDegree,
    mul_ne_zero h₁ (pow_ne_zero _ n0), ?_,
    Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul h₃ deg.le), ?_, fun d hd => ?_⟩
  · rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    exact Nat.mul_le_mul h₂ (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hn) h₃)
  · rw [Polynomial.leadingCoeff_comp (deg.trans_ne he), Polynomial.leadingCoeff_C_mul_X_pow, h₄, map_mul, map_pow]
  · rw [Polynomial.eval₂_comp, ← h d hd]
    simp

theorem w865603.w153105 (h : w865603 N r H x f) : ∃ q : Polynomial (MvPolynomial ι ℚ), q.Monic ∧
    (∀ k m, ((q.coeff k).coeff m).den ∣ N.factorial) ∧ ∀ d ∈ H, q.eval₂ (aeval (x d)).toRingHom (f d) = 0 := by
  obtain ⟨q, a, h₁, h₂, -, h₄, h⟩ := h
  have a0 : (a : ℚ) ≠ 0 := Int.cast_ne_zero.2 h₁
  have e : map (Int.castRingHom ℚ) q.leadingCoeff = C (a : ℚ) := by rw [h₄, map_C, eq_intCast]
  refine ⟨Polynomial.C (C (a : ℚ)⁻¹) * q.map (map (Int.castRingHom ℚ)),
    Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one ?_, fun k m => ?_, fun d hd => ?_⟩
  · rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ (e.trans_ne (C_ne_zero.2 a0)), e, ← map_mul,
      inv_mul_cancel₀ a0, map_one]
  · rw [Polynomial.coeff_C_mul, coeff_C_mul, Polynomial.coeff_map, coeff_map, eq_intCast, ← div_eq_inv_mul,
      ← Rat.divInt_eq_div]
    exact (Int.natCast_dvd.1 (Rat.den_dvd _ a)).trans (Nat.dvd_factorial (Int.natAbs_pos.2 h₁) h₂)
  · rw [Polynomial.eval₂_mul, Polynomial.eval₂_map]
    refine mul_eq_zero_of_right _ (Eq.trans ?_ (h d hd))
    congr 1
    exact ringHom_ext' (RingHom.ext_int _ _) fun i => by simp

private theorem w930964 {K : Type} [CommRing K] {P : MvPolynomial (Option ι) K} {n : ℕ}
    (hP : P.IsHomogeneous n) : (optionEquivLeft K ι P).natDegree ≤ n :=
  (natDegree_optionEquivLeft K P).trans_le ((degreeOf_le_totalDegree P none).trans hP.totalDegree_le)

private theorem w668931 [Fintype ι] {K : Type} [CommRing K] {P : MvPolynomial (Option ι) K} {n : ℕ}
    (hP : P.IsHomogeneous n) : (optionEquivLeft K ι P).coeff n = C (P.coeff (Finsupp.single none n)) := by
  classical
  ext d
  rw [optionEquivLeft_coeff_coeff, coeff_C]
  split_ifs with h
  · exact congrArg P.coeff (Finsupp.ext fun o => by cases o <;> simp [← h])
  · refine hP.coeff_eq_zero fun e => h ?_
    simp only [Finsupp.degree_eq_sum, Fintype.sum_option, Finsupp.optionElim_apply_none, Finsupp.optionElim_apply_some,
      add_eq_left, Finset.sum_eq_zero_iff] at e
    exact Finsupp.ext fun i => (e i (Finset.mem_univ i)).symm

private theorem w865603.v902640 [Fintype ι] {Q : MvPolynomial (Option ι) ℤ} {n : ℕ} (hQ : Q.IsHomogeneous n)
    (hn : Q.coeff (Finsupp.single none n) ≠ 0) (h : ∀ d ∈ H, aeval (fun o => o.elim (f d) (x d)) Q = 0) :
    w865603 (Q.coeff (Finsupp.single none n)).natAbs n H x f := by
  have deg := w930964 hQ
  have top := w668931 hQ
  refine ⟨optionEquivLeft ℤ ι Q, _, hn, le_rfl, deg, ?_, fun d hd => ?_⟩
  · rw [Polynomial.leadingCoeff,
      Polynomial.natDegree_eq_of_le_of_coeff_ne_zero deg (top.trans_ne (C_ne_zero.2 hn)), top]
  · rw [← h d hd]
    generalize Q = P
    induction P using MvPolynomial.induction_on with
    | C a => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
    | add p q hp hq => rw [map_add, map_add, Polynomial.eval₂_add, hp, hq]
    | mul_X p o hp =>
      rw [map_mul, map_mul, Polynomial.eval₂_mul, hp]
      cases o <;> simp

private theorem w303945 {τ K L : Type} [CommRing K] [CommRing L] (φ : K →+* L) {P : MvPolynomial τ L}
    (h : ∀ d, ∃ z, φ z = P.coeff d) : ∃ Q, map φ Q = P :=
  mem_range_map_iff_coeffs_subset.2 fun _ hc => (mem_coeffs_iff.1 hc).elim fun d k => k.2 ▸ h d

private theorem w616591 {τ K L : Type} [CommRing K] [CommRing L] (φ : K →+* L)
    (G : MvPolynomial τ (Polynomial ℤ)) (η : K) :
    map φ (map (Polynomial.aeval η).toRingHom G) = map (Polynomial.aeval (φ η)).toRingHom G := by
  rw [map_map]
  congr 2
  exact Polynomial.ringHom_ext' (RingHom.ext_int _ _) (by simp)

private theorem w228770 {τ K : Type} [Field K] [CharZero K] [IsGalois ℚ K]
    (G : MvPolynomial τ (Polynomial ℤ)) {Z : Finset K} (int : ∀ η ∈ Z, IsIntegral ℤ η)
    (w512847 : ∀ σ : K ≃ₐ[ℚ] K, ∀ η ∈ Z, σ η ∈ Z) :
    ∃ Q, map (Int.castRingHom K) Q = ∏ η ∈ Z, map (Polynomial.aeval η).toRingHom G := by
  refine w303945 _ fun d => ?_
  obtain ⟨c, hc⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ)
    ((∏ η ∈ Z, map (Polynomial.aeval η).toRingHom G).coeff d)).2 fun σ => by
      refine (coeff_map (σ : K →+* K) _ d).symm.trans (congrArg (fun P : MvPolynomial τ K => P.coeff d) ?_)
      rw [map_prod]
      exact Finset.prod_nbij' σ σ.symm (w512847 σ) (w512847 σ.symm) (fun η _ => σ.symm_apply_apply η)
        (fun η _ => σ.apply_symm_apply η) fun η _ => w616591 _ G η
  obtain ⟨P, hP⟩ := (map (σ := τ) (integralClosure ℤ K).val.toRingHom).range.prod_mem (t := Z)
    (f := fun η => map (Polynomial.aeval η).toRingHom G) fun η hη =>
      ⟨_, w616591 (integralClosure ℤ K).val.toRingHom G ⟨η, int η hη⟩⟩
  have k : IsIntegral ℤ (algebraMap ℚ K c) := by
    rw [hc, ← hP, coeff_map]
    exact (P.coeff d).2
  obtain ⟨z, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (isIntegral_algebraMap_iff.1 k)
  exact ⟨z, by simpa using hc⟩

private theorem w977118 {R : ℕ} {a : algebraicClosure ℚ ℂ} (h : w624957 R (a : ℂ))
    (φ : algebraicClosure ℚ ℂ →+* ℂ) : ‖φ a‖ ≤ R := by
  obtain ⟨l, h₁, h₂, h₃⟩ := h
  lift l to Multiset (algebraicClosure ℚ ℂ) using fun ζ hζ => by
    obtain ⟨k, hk, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (h₂ ζ hζ)
    exact mem_algebraicClosure_iff'.2 (IsIntegral.of_pow hk (e ▸ isIntegral_one))
  refine (w624957.w958405 ⟨l, by simpa using h₁, fun ζ hζ => ?_, Subtype.ext ?_⟩
    ((NormedField.toAbsoluteValue ℂ).comp φ.injective)).1
  · obtain ⟨k, hk, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (h₂ ζ (Multiset.mem_map_of_mem _ hζ))
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk, Subtype.ext e⟩
  · exact (map_multiset_sum (algebraicClosure ℚ ℂ).val l).trans h₃

theorem w865603.w545209 [Fintype ι] {ζ : ℂ} {m : ℕ} (hm : m ≠ 0) (hζ : ζ ^ m = 1) {G : MvPolynomial (Option ι) ℂ}
    {n R : ℕ} (hG : G.IsHomogeneous n) (hn : G.coeff (Finsupp.single none n) ≠ 0)
    (hR : w624957 R (G.coeff (Finsupp.single none n))) (hO : ∀ d, G.coeff d ∈ Algebra.adjoin ℤ {ζ})
    (h : ∀ d ∈ H, eval (fun o => o.elim (f d) (x d)) G = 0) : w865603 (R ^ m) (n * m) H x f := by
  classical
  have m0 := Nat.pos_of_ne_zero hm
  obtain ⟨G, rfl⟩ := w303945 (Polynomial.aeval (R := ℤ) ζ).toRingHom fun d =>
    (Algebra.adjoin_singleton_eq_range_aeval ℤ ζ).le (hO d)
  lift ζ to algebraicClosure ℚ ℂ using mem_algebraicClosure_iff'.2 (IsIntegral.of_pow m0 (hζ ▸ isIntegral_one))
  let v : algebraicClosure ℚ ℂ →+* ℂ := (algebraicClosure ℚ ℂ).val.toRingHom
  have lift := w616591 v G ζ
  rw [show (ζ : ℂ) = v ζ from rfl, ← lift] at hG hn hR h
  rw [coeff_map] at hn hR
  obtain ⟨Z, w512847, card⟩ : ∃ Z : Finset (algebraicClosure ℚ ℂ), (∀ η, η ∈ Z ↔ ∃ σ : _ ≃ₐ[ℚ] _, σ ζ = η) ∧ Z.card ≤ m := by
    refine ⟨(Polynomial.nthRootsFinset m 1).filter fun η => ∃ σ : _ ≃ₐ[ℚ] _, σ ζ = η, fun η => ?_,
      (Finset.card_filter_le _ _).trans (by
        rw [Polynomial.nthRootsFinset_def]
        exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _))⟩
    rw [Finset.mem_filter, and_iff_right_iff_imp, Polynomial.mem_nthRootsFinset m0]
    rintro ⟨σ, rfl⟩
    rw [← map_pow, show ζ ^ m = 1 from Subtype.ext hζ, map_one]
  obtain ⟨Q, hQ⟩ := w228770 G (Z := Z) (fun η hη => by
    obtain ⟨σ, rfl⟩ := (w512847 η).1 hη
    exact IsIntegral.of_pow m0 (by
      rw [← map_pow, show ζ ^ m = 1 from Subtype.ext hζ, map_one]
      exact isIntegral_one)) fun σ η hη => (w512847 _).2 (((w512847 η).1 hη).elim fun τ e => ⟨τ.trans σ, congrArg σ e⟩)
  have w038678 (η) (hη : η ∈ Z) : (map (Polynomial.aeval η).toRingHom G).IsHomogeneous n ∧
      (map (Polynomial.aeval η).toRingHom G).coeff (Finsupp.single none n) ≠ 0 ∧
      ‖v ((map (Polynomial.aeval η).toRingHom G).coeff (Finsupp.single none n))‖ ≤ R := by
    obtain ⟨σ, rfl⟩ := (w512847 η).1 hη
    rw [show σ ζ = (σ : _ →+* _) ζ from rfl, ← w616591, coeff_map]
    exact ⟨(hG.of_map v.injective).map _, (map_ne_zero _).2 ((map_ne_zero v).1 hn),
      w977118 hR (v.comp σ)⟩
  have hom : (∏ η ∈ Z, map (Polynomial.aeval η).toRingHom G).IsHomogeneous (Z.card * n) := by
    simpa using IsHomogeneous.prod Z _ (fun _ => n) fun η hη => (w038678 η hη).1
  have top : (Q.coeff (Finsupp.single none (Z.card * n)) : algebraicClosure ℚ ℂ) =
      ∏ η ∈ Z, (map (Polynomial.aeval η).toRingHom G).coeff (Finsupp.single none n) := by
    refine C_injective ι _ ?_
    rw [← eq_intCast (Int.castRingHom _), ← coeff_map, hQ, ← w668931 hom, map_prod, map_prod,
      Polynomial.coeff_prod_of_natDegree_le _ _ _ fun η hη => w930964 (w038678 η hη).1]
    exact Finset.prod_congr rfl fun η hη => w668931 (w038678 η hη).1
  have own : ζ ∈ Z := (w512847 ζ).2 ⟨AlgEquiv.refl, rfl⟩
  refine (w865603.v902640 (Q := Q) (n := Z.card * n) (IsHomogeneous.of_map (RingHom.injective_int _) (hQ ▸ hom))
    (Int.cast_ne_zero.1 (top.trans_ne (Finset.prod_ne_zero_iff.2 fun η hη => (w038678 η hη).2.1)))
    fun d hd => ?_).mono ?_ (by rw [mul_comm]; exact Nat.mul_le_mul_left _ card)
  · have e := congrArg (fun P => eval (fun o => o.elim (f d) (x d)) (map v P)) hQ
    rw [map_prod, map_prod, Finset.prod_eq_zero own (h d hd), map_map, eval_map] at e
    exact e
  · have w669257 : 0 < R := Nat.cast_pos.1 ((norm_pos_iff.2 hn).trans_le (w038678 ζ own).2.2)
    refine le_trans (Nat.cast_le (α := ℝ).1 ?_) (Nat.pow_le_pow_right w669257 card)
    have e := congrArg (fun z => ‖v z‖) top
    simp only [map_intCast, Complex.norm_intCast, map_prod, norm_prod] at e
    rw [Nat.cast_natAbs, Int.cast_abs, e, Nat.cast_pow, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun η hη => (w038678 η hη).2.2

end w595962
