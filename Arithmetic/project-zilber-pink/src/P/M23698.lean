import Mathlib
set_option autoImplicit false
noncomputable section
namespace w581521.w243304.w339835
open IsLocalRing

theorem w563054 {L : Type} [Field L] [IsAlgClosed L] (V : ValuationSubring L) : Infinite (ResidueField V) := by
  by_contra! f
  have := Fintype.ofFinite (ResidueField V)
  have c : 1 < Fintype.card (ResidueField V) := Fintype.one_lt_card
  have m : (Polynomial.X ^ Fintype.card (ResidueField V) - (Polynomial.X - Polynomial.C 1) : Polynomial V).Monic :=
    Polynomial.monic_X_pow_sub (by rw [Polynomial.degree_X_sub_C]; exact_mod_cast c)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_aeval_eq_zero L _ (by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt (by rw [Polynomial.degree_X_sub_C, Polynomial.degree_X_pow]; exact_mod_cast c),
      Polynomial.degree_X_pow]; exact_mod_cast (one_pos.trans c).ne' :
    (Polynomial.X ^ Fintype.card (ResidueField V) - (Polynomial.X - Polynomial.C 1) : Polynomial V).degree ≠ 0)
  obtain ⟨a, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (⟨_, m, ha⟩ : IsIntegral V a)
  rw [Polynomial.aeval_algebraMap_apply, map_eq_zero_iff _ Subtype.val_injective] at ha
  simpa [FiniteField.pow_card] using congrArg (residue V) ha

theorem v241572 {L : Type} [Field L] [IsAlgClosed L] {V : ValuationSubring L} {P : Polynomial L} (h : ∀ j, P.coeff j ∈ V)
    (k : ∀ t : Lˣ, V.valuation t.1 = 1 → V.valuation (P.eval t.1) < 1) (j : ℕ) : V.valuation (P.coeff j) < 1 := by
  obtain ⟨P, rfl⟩ := (Polynomial.lifts_iff_coeff_lifts (f := V.subtype) P).2 fun n => ⟨⟨_, h n⟩, rfl⟩
  have := w563054 V
  have : P.map (residue V) = 0 := Polynomial.eq_zero_of_infinite_isRoot _ ((Set.finite_singleton 0).infinite_compl.mono fun t n => by
    obtain ⟨t, rfl⟩ := residue_surjective t
    have u := (residue_ne_zero_iff_isUnit t).1 n
    have := k (u.map V.subtype).unit ((V.valuation_eq_one_iff t).1 u)
    rw [Set.mem_ofPred_eq, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_hom, residue_eq_zero_iff, V.valuation_lt_one_iff]
    rwa [Polynomial.coe_mapRingHom, Polynomial.eval_map, IsUnit.unit_spec, Polynomial.eval₂_hom] at this)
  rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map]
  exact (V.valuation_lt_one_iff _).1 ((residue_eq_zero_iff _).1 ((Polynomial.coeff_map ..).symm.trans (by rw [this]; rfl)))

section
open MvPolynomial
variable {σ A : Type} [CommRing A] {p : ℕ}
theorem w622489 [hp : Fact p.Prime] {J : Ideal (MvPolynomial σ (ZMod p))} (n : J ≠ ⊤) (r : ∀ Q, Q ^ p ∈ J → Q ∈ J)
    (d : ∀ i, ∀ P ∈ J, pderiv i P ∈ J) (N : ℕ) : ∀ P ∈ J, (∀ μ, P.coeff μ ≠ 0 → μ.degree < N) → P = 0 := by
  classical
  induction N with
  | zero => exact fun P _ h => MvPolynomial.ext _ _ fun μ => by_contra fun z => Nat.not_lt_zero _ (h μ z)
  | succ N ih =>
    intro P a h
    obtain rfl | w314287 := N.eq_zero_or_pos
    · have : P = C (P.coeff 0) := MvPolynomial.ext _ _ fun μ => by
        rw [coeff_C]
        split_ifs with e
        · rw [e]
        · exact by_contra fun z => e ((Finsupp.degree_eq_zero_iff _).1 (Nat.lt_one_iff.1 (h μ z))).symm
      by_contra z
      exact n (Ideal.eq_top_of_isUnit_mem _ a (this ▸ (Ne.isUnit fun e => z (by rw [this, e, map_zero])).map C))
    have w269440 : ∀ μ ∈ P.support, ∃ ν, μ = p • ν := fun μ s => ⟨μ.mapRange (· / p) (Nat.zero_div _), Finsupp.ext fun i =>
      (Nat.mul_div_cancel' ((ZMod.natCast_eq_zero_iff _ _).1 (by
        obtain z | z := eq_or_ne (μ i) 0
        · simp [z]
        obtain ⟨ν, rfl⟩ : ∃ ν, μ = ν + .single i 1 := ⟨_, (Finsupp.sub_add_single_one_cancel z).symm⟩
        have := congrArg (·.coeff ν) (ih _ (d i P a) fun ν z => by
          rw [coeff_pderiv] at z
          simpa using h _ (left_ne_zero_of_mul z))
        simp only [coeff_pderiv] at this
        simpa using (mul_eq_zero.1 this).resolve_left (mem_support_iff.1 s)))).symm⟩
    obtain ⟨Q, rfl⟩ : P ∈ (expand p).range := P.as_sum ▸ sum_mem fun μ s => (w269440 μ s).elim fun ν e =>
      ⟨monomial ν (P.coeff μ), e ▸ expand_monomial ..⟩
    rw [ih Q (r Q (expand_zmod Q ▸ a)) fun ν z => by
      have := h (p • ν) (by rwa [← coeff_expand_smul p hp.1.ne_zero] at z)
      rw [map_nsmul, smul_eq_mul] at this
      nlinarith [hp.1.two_le], map_zero]

theorem w455979 (hp : p.Prime) (y : σ → A) {I : Ideal A} (h : (p : A) ∈ I) (n : I ≠ ⊤) (r : ∀ a, a ^ p ∈ I → a ∈ I)
    (d : ∀ i (P : MvPolynomial σ ℤ), aeval y P ∈ I → aeval y (pderiv i P) ∈ I) : ∃ (L : Type) (_ : Field L) (χ : A →+* L),
      (∀ a ∈ I, χ a = 0) ∧ ∀ P : MvPolynomial σ ℤ, χ (aeval y P) = 0 → ∀ μ, (p : ℤ) ∣ P.coeff μ := by
  have := Fact.mk hp
  let q := map (σ := σ) (Int.castRingHom (ZMod p))
  have s : Function.Surjective q := map_surjective _ (ZMod.ringHom_surjective _)
  let J := (I.comap (aeval (R := ℤ) y)).map q
  have e : ∀ P, q P ∈ J ↔ aeval y P ∈ I := fun P => ⟨fun u => by
    obtain ⟨P', a, b⟩ := (Ideal.mem_map_iff_of_surjective q s).1 u
    obtain ⟨c, hc⟩ := (C_dvd_iff_zmod p (P - P')).2 ((map_sub q ..).trans (sub_eq_zero.2 b.symm))
    rw [eq_add_of_sub_eq hc, map_add, map_mul]
    exact add_mem (I.mul_mem_right _ (by simpa using h)) a, fun u => Ideal.mem_map_of_mem _ u⟩
  have z := w622489 (J := J) (fun t => n ((Ideal.eq_top_iff_one _).2 (by simpa using (e 1).1 (t.ge trivial))))
    (s.forall.2 fun Q u => (e Q).2 (r _ (by rw [← map_pow, ← e, map_pow]; exact u)))
    fun i => s.forall.2 fun P u => by
      rw [show pderiv i (q P) = q (pderiv i P) from pderiv_map]; exact (e _).2 (d i P ((e P).1 u))
  obtain ⟨Q, _, le, k⟩ := Ideal.exists_le_prime_disjoint I (((nonZeroDivisors _).comap q).map (aeval (R := ℤ) y)) (Set.disjoint_left.2 (by
    rintro _ u ⟨P, v, rfl⟩
    exact nonZeroDivisors.ne_zero v (z _ _ ((e P).2 u) fun μ w => Nat.lt_succ_of_le (le_totalDegree (mem_support_iff.2 w)))))
  refine ⟨Q.ResidueField, inferInstance, algebraMap _ _, fun a u => Ideal.algebraMap_residueField_eq_zero.2 (le u), fun P u => ?_⟩
  exact (C_dvd_iff_dvd_coeff _ P).1 ((C_dvd_iff_zmod p P).2 (by_contra fun v =>
    Set.disjoint_left.1 k (Ideal.algebraMap_residueField_eq_zero.1 u) ⟨P, mem_nonZeroDivisors_of_ne_zero v, rfl⟩))
end

open MvPowerSeries
variable {σ σ' R : Type} [CommRing R]
theorem w230487 (c : σ) (F G : MvPowerSeries σ R) : coeff (.single c 1) (F * G) =
    constantCoeff F * coeff (.single c 1) G + coeff (.single c 1) F * constantCoeff G := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map, Finset.Nat.antidiagonal_succ]
  simp
theorem w725199 (c : σ) (a : R) : coeff (.single c 1) (C a : MvPowerSeries σ R) = 0 := by
  classical
  rw [coeff_C, ite_eq_right (by simp)]
theorem w725961 {A : Type} [CommRing A] (ψ : A →+* MvPowerSeries σ R) {y : σ → A} {a : σ → R} (h : ∀ b, ψ (y b) = C (a b) + X b)
    (c : σ) (P : MvPolynomial σ ℤ) : coeff (.single c 1) (ψ (MvPolynomial.aeval y P)) =
      constantCoeff (ψ (MvPolynomial.aeval y (MvPolynomial.pderiv c P))) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C n => simpa using w725199 c (n : R)
  | add P Q a b => simp only [map_add, a, b]
  | mul_X P i k =>
    rw [map_mul, map_mul, w230487, k]
    by_cases e : c = i <;> simp [h, w725199, coeff_index_single_X, mul_comm, e, eq_comm]
theorem w069834 [Fintype σ] {u : σ → MvPowerSeries σ' R} (h : ∀ b, constantCoeff (u b) = 0) (F : MvPowerSeries σ R) (c : σ') :
    coeff (.single c 1) (subst u F) = ∑ b, coeff (.single b 1) F * coeff (.single c 1) (u b) := by
  classical
  have s : ∀ d : σ →₀ ℕ, d ≠ 0 → ∃ b d', d = d' + .single b 1 ∧ (d.prod fun s n => u s ^ n) = (d'.prod fun s n => u s ^ n) * u b :=
    fun d z => by
      obtain ⟨b, hb⟩ := Finsupp.ne_iff.1 z
      obtain ⟨d', rfl⟩ : ∃ ν, d = ν + .single b 1 := ⟨_, (Finsupp.sub_add_single_one_cancel hb).symm⟩
      exact ⟨b, d', rfl, by simp [Finsupp.prod_add_index', pow_add]⟩
  rw [coeff_subst (hasSubst_of_constantCoeff_zero h), finsum_eq_sum_of_support_subset (s := Finset.univ.image fun b => .single b 1),
    Finset.sum_image (Finsupp.single_left_injective one_ne_zero).injOn]
  · simp
  intro d hd
  by_contra n
  refine hd (smul_eq_zero_of_right _ ?_)
  obtain rfl | z := eq_or_ne d 0
  · simpa using w725199 c (1 : R)
  obtain ⟨b, d', rfl, e⟩ := s d z
  obtain ⟨b', d'', -, e'⟩ := s d' fun z => n (by simp [z])
  simp [e, w230487, e', h]
theorem w396047 [Finite σ] (S : Subring R) {u : σ → MvPowerSeries σ' R} (h : ∀ b, constantCoeff (u b) = 0) {F : MvPowerSeries σ R}
    (a : ∀ b d, coeff d (u b) ∈ S) (b : ∀ d, coeff d F ∈ S) (d : σ' →₀ ℕ) : coeff d (subst u F) ∈ S := by
  obtain ⟨u, rfl⟩ : ∃ u' : σ → MvPowerSeries σ' S, u = fun b => map S.subtype (u' b) := ⟨fun b d => ⟨_, a b d⟩, rfl⟩
  obtain ⟨F, rfl⟩ : ∃ F' : MvPowerSeries σ S, F = map S.subtype F' := ⟨fun d => ⟨_, b d⟩, rfl⟩
  rw [← map_subst (hasSubst_of_constantCoeff_zero fun b => Subtype.ext (h b))]
  exact Subtype.prop _
def v799669 (σ : Type) (S : Subring R) : Subring (MvPowerSeries σ R) := (map S.subtype).range
theorem w555594 {S : Subring R} {F : MvPowerSeries σ R} : F ∈ v799669 σ S ↔ ∀ d, coeff d F ∈ S :=
  ⟨fun ⟨G, e⟩ d => e ▸ (coeff d G).2, fun h => ⟨fun d => ⟨_, h d⟩, rfl⟩⟩
theorem w500658 {S : Subring R} {c : R} (h : c ∈ S) : C c ∈ v799669 σ S := ⟨C ⟨c, h⟩, map_C _ _⟩

section
variable {B L ι : Type} [CommRing B] [Field L] [Fintype ι] (ψ : B →+* L) (O : ValuationSubring L)
theorem w905578 (S : Subring B) {f : ι → B} (h : ∀ i, f i ∈ S) (n : ℕ) : (∏ i, (Polynomial.X - Polynomial.C (f i))).coeff n ∈ S := by
  have e : ∏ i, (Polynomial.X - Polynomial.C (f i)) = (∏ i, (Polynomial.X - Polynomial.C (⟨f i, h i⟩ : S))).map S.subtype := by
    simp [Polynomial.map_prod]
  rw [e, Polynomial.coeff_map]
  exact Subtype.prop _
theorem w335847 {a b : L} (h : O.valuation a < 1) (k : b ∈ O) : O.valuation (a * b) < 1 :=
  (map_mul ..).trans_lt (mul_lt_one_of_lt_of_le h ((O.valuation_le_one_iff _).2 k))
theorem w697145 {a b : L} (k : a ∈ O) (h : O.valuation b < 1) : O.valuation (a * b) < 1 := mul_comm a b ▸ w335847 O h k
theorem w602807 {f : ι → L} (h : O.valuation (∏ i, f i) < 1) : ∃ i, O.valuation (f i) < 1 := by
  by_contra! n
  exact h.not_ge (map_prod O.valuation f _ ▸ Finset.one_le_prod fun i _ => n i)
theorem w188799 {a b : L} (h : O.valuation (a * b) < 1) : O.valuation a < 1 ∨ O.valuation b < 1 := by
  by_contra! n
  exact h.not_ge (map_mul O.valuation a b ▸ one_le_mul n.1 n.2)
theorem w162671 {f : ι → B} (h : ∀ i, O.valuation (ψ (f i)) < 1) {n : ℕ} (l : n < Fintype.card ι) :
    O.valuation (ψ ((∏ i, (Polynomial.X - Polynomial.C (f i))).coeff n)) < 1 := by
  let g (i) : O := ⟨ψ (f i), (O.valuation_le_one_iff _).1 (h i).le⟩
  have e : (∏ i, (Polynomial.X - Polynomial.C (f i))).map ψ = (∏ i, (Polynomial.X - Polynomial.C (g i))).map O.subtype := by
    simp [Polynomial.map_prod, g]
  have z : ∀ i, residue O (g i) = 0 := fun i => (residue_eq_zero_iff _).2 ((O.valuation_lt_one_iff _).2 (h i))
  rw [← Polynomial.coeff_map, e, Polynomial.coeff_map]
  refine (O.valuation_lt_one_iff _).1 ((residue_eq_zero_iff _).1 ?_)
  rw [← Polynomial.coeff_map]
  simp [Polynomial.map_prod, z, l.ne]
theorem w303184 {P : Polynomial B} (m : P.Monic) {f : B} (e : P.eval f = 0) (a : ψ f ∈ O)
    (h : ∀ n < P.natDegree, O.valuation (ψ (P.coeff n)) < 1) : O.valuation (ψ f) < 1 := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, m.coeff_natDegree, one_mul, add_eq_zero_iff_neg_eq] at e
  refine lt_of_pow_lt_pow_left₀ P.natDegree zero_le_one ?_
  rw [one_pow, ← map_pow, ← map_pow, ← e, map_neg, Valuation.map_neg, map_sum]
  exact O.valuation.map_sum_lt one_ne_zero fun n k => by
    rw [map_mul, map_mul, map_pow, map_pow]
    exact mul_lt_one_of_lt_of_le (h n (Finset.mem_range.1 k)) (pow_le_one' ((O.valuation_le_one_iff _).2 a) _)
end

end w581521.w243304.w339835
