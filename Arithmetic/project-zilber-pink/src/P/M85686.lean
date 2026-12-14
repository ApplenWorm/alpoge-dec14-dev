import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w581521.w243304.w101995
open Matrix
noncomputable section

theorem v129857 {A B Ω : Type} [CommRing A] [CommRing B] [IsDomain B] [Algebra A B] [Algebra.IsIntegral A B] [Field Ω]
    [IsAlgClosed Ω] (inj : Function.Injective (algebraMap A B)) (e : A →+* Ω) : ∃ a : B →+* Ω, ∀ x, a (algebraMap A B x) = e x := by
  haveI := RingHom.ker_isPrime e
  obtain ⟨Q, _, hQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := B) (RingHom.ker e)
    (((RingHom.injective_iff_ker_eq_bot _).1 inj).trans_le bot_le)
  haveI : Q.LiesOver (RingHom.ker e) := ⟨hQ.symm⟩
  letI := e.kerLift.toAlgebra
  haveI := (faithfulSMul_iff_algebraMap_injective (A ⧸ RingHom.ker e) Ω).2 e.kerLift_injective
  exact ⟨(IsAlgClosed.lift (R := A ⧸ RingHom.ker e) (S := B ⧸ Q) (M := Ω)).toRingHom.comp (Ideal.Quotient.mk Q), fun x =>
    (IsAlgClosed.lift (R := A ⧸ RingHom.ker e) (S := B ⧸ Q) (M := Ω)).commutes (Ideal.Quotient.mk _ x)⟩
theorem w597524 {R Ω : Type} [CommRing R] [IsDomain R] [Field Ω] [IsAlgClosed Ω] (S : Subring R) (e : S →+* Ω) {p : ℕ}
    (u : IsUnit (p : R)) (p0 : (p : Ω) ≠ 0) (h : ∀ f : R, ∃ j : ℕ, IsIntegral S (p ^ j * f)) : ∃ a : R →+* Ω, ∀ x : S, a x = e x := by
  obtain ⟨a, ha⟩ := v129857 (A := S) (B := integralClosure S R) (fun x y z => Subtype.ext
    (congrArg (fun w : integralClosure S R => (w : R)) z)) e
  haveI : IsLocalization.Away (p : integralClosure S R) R := .mk _ u (fun f => (h f).imp fun j i => ⟨⟨_, i⟩, mul_comm _ _⟩)
    fun x y z => ⟨0, congrArg _ (Subtype.ext z)⟩
  have g : IsUnit (a p) := (map_natCast a p).symm ▸ p0.isUnit
  exact ⟨IsLocalization.Away.lift _ g, fun x => (IsLocalization.Away.lift_eq _ g (algebraMap S _ x)).trans (ha x)⟩

section
open MvPowerSeries
variable {K σ τ : Type} [CommRing K] (S : Subring K)
def w176785 (σ : Type) : Subring (MvPowerSeries σ K) := (MvPowerSeries.map S.subtype).range
variable {S}
theorem w344928 {F : MvPowerSeries σ K} : F ∈ w176785 S σ ↔ ∀ a, coeff a F ∈ S :=
  ⟨fun ⟨G, e⟩ a => e ▸ (coeff a G).2, fun h => ⟨fun a => ⟨_, h a⟩, rfl⟩⟩
theorem w763645 {a : K} (h : a ∈ S) : C a ∈ w176785 S σ := ⟨C ⟨a, h⟩, map_C _ _⟩
theorem w627132 (i : σ) : X i ∈ w176785 S σ := ⟨X i, map_X _ _⟩
theorem w686492 {F : MvPowerSeries σ K} (h : F ∈ w176785 S σ) (c : constantCoeff F = 1) : ∃ G ∈ w176785 S σ, F * G = 1 := by
  obtain ⟨F, rfl⟩ := h
  obtain ⟨G, e⟩ := (isUnit_iff_constantCoeff.2 ((show constantCoeff F = 1 from Subtype.ext c) ▸ isUnit_one)).exists_right_inv
  exact ⟨_, ⟨G, rfl⟩, by rw [← map_mul, e, map_one]⟩
theorem w629876 (b : σ) (F G : MvPowerSeries σ K) : coeff (.single b 1) (F * G) =
    constantCoeff F * coeff (.single b 1) G + constantCoeff G * coeff (.single b 1) F := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map, Finset.Nat.antidiagonal_succ]
  simp [mul_comm]
variable [Finite σ] {a : σ → MvPowerSeries τ K} (z : ∀ i, constantCoeff (a i) = 0)
include z
theorem w360515 (h : ∀ i, a i ∈ w176785 S τ) {F : MvPowerSeries σ K} (f : F ∈ w176785 S σ) : subst a F ∈ w176785 S τ := by
  obtain ⟨F, rfl⟩ := f
  choose b hb using h
  obtain rfl := funext hb
  exact ⟨_, map_subst (hasSubst_of_constantCoeff_zero fun i => Subtype.ext (z i)) F⟩
theorem w370882 (F : MvPowerSeries σ K) : constantCoeff (subst a F) = constantCoeff F := by
  have h := hasSubst_of_constantCoeff_zero z
  have := constantCoeff_subst_eq_zero h z (f := F - C (constantCoeff F)) (by simp)
  rwa [← coe_substAlgHom h, map_sub, coe_substAlgHom, subst_C, map_sub, constantCoeff_C, sub_eq_zero] at this
end

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ}
theorem w495300 {k : Type} [Field k] [hp : Fact p.Prime] [CharP k p] (k₀ F : Subfield k) [Finite F] (le : F ≤ k₀)
    (w022064 : ∀ N, 0 < N → ∃ s : Finset k, s.card = p ^ N ∧ ∀ a ∈ s, a ∈ k₀ ∧ a ^ p ^ N = a) (U : Matrix ι ι F) (d : U.det ≠ 0)
    (l : ι → k) (h : ∀ S : ι → k, (∀ b, S b ∈ k₀) → (fun b => S b ^ p) = U.map F.subtype *ᵥ S → l ⬝ᵥ S = 0) (c : ι) : l c = 0 := by
  let φ : (ι → F) → ι → F := fun v => U⁻¹ *ᵥ fun b => v b ^ p
  have e : ∀ v, U *ᵥ φ v = fun b => v b ^ p := fun v => by rw [mulVec_mulVec, mul_nonsing_inv _ d.isUnit, one_mulVec]
  obtain ⟨M, M0, hM⟩ := Function.Injective.mem_periodicPts (f := φ) (fun v w z => funext fun b => frobenius_inj F p
    (congrFun ((e v).symm.trans ((congrArg _ z).trans (e w))) b)) (Pi.single c 1)
  obtain ⟨v, v0, v1, v2, v3⟩ : ∃ v : ℕ → ι → k, (∀ i b, v i b ∈ k₀) ∧ l ⬝ᵥ v 0 = l c ∧ v M = v 0 ∧
      ∀ i b, (U.map F.subtype *ᵥ v (i + 1)) b = v i b ^ p := ⟨fun i => F.subtype ∘ φ^[i] (Pi.single c 1), fun i b => le (Subtype.prop _),
    by simp [dotProduct, Pi.single_apply, apply_ite], congrArg (F.subtype ∘ ·) hM, fun i b => by
      rw [← RingHom.map_mulVec, Function.iterate_succ_apply', e]; rfl⟩
  obtain ⟨s, s1, s2⟩ := w022064 M M0
  have := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (∑ i ∈ Finset.range M, Polynomial.monomial (p ^ i) (l ⬝ᵥ v i)) s
    (fun a ha => by
      have := h (∑ i ∈ Finset.range M, a ^ p ^ i • v i) (fun b => by
        rw [Finset.sum_apply]; exact sum_mem fun i _ => mul_mem (pow_mem (s2 a ha).1 _) (v0 i b)) (by
        have := (Finset.sum_range_succ' (fun i => a ^ p ^ i • v i) M).symm.trans (Finset.sum_range_succ _ M)
        rw [(s2 a ha).2, v2, pow_zero, pow_one, add_left_inj] at this
        conv_rhs => rw [← this]
        exact funext fun b => by
          simp only [mulVec_sum, mulVec_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v3, sum_pow_char, mul_pow, pow_succ, pow_mul])
      simpa only [Polynomial.eval_finsetSum, Polynomial.eval_monomial, dotProduct_sum, dotProduct_smul, smul_eq_mul, mul_comm] using this)
    (s1 ▸ (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := p ^ (M - 1)) fun i hi => (Polynomial.natDegree_monomial_le _).trans
      (Nat.pow_le_pow_right hp.1.pos (Nat.le_sub_one_of_lt (Finset.mem_range.1 hi)))).trans_lt
        (Nat.pow_lt_pow_right hp.1.one_lt (Nat.sub_one_lt M0.ne')))
  replace this := congrArg (·.coeff (p ^ 0)) this
  simpa only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, (Nat.pow_right_injective hp.1.two_le).eq_iff, Finset.sum_ite_eq',
    Finset.mem_range, M0.lt, if_true, v1, Polynomial.coeff_zero] using this
theorem w414807 (V : ValuationSubring ℂ) {a : ℂ} {n : ℕ} (n1 : 1 < n) (h : a ^ n = a) : a ∈ V ∧ a ∈ algebraicClosure ℚ ℂ :=
  have m : ∀ (R : Type) [CommRing R] [Nontrivial R] [Algebra R ℂ], IsIntegral R a := fun R _ _ _ => ⟨Polynomial.X ^ n - Polynomial.X,
    Polynomial.monic_X_pow_sub (by rw [Polynomial.degree_X]; exact_mod_cast n1), by simp [h]⟩
  ⟨(IsIntegrallyClosed.isIntegral_iff.1 (m V)).elim fun y e => e ▸ y.2, mem_algebraicClosure_iff'.2 (m ℚ)⟩
theorem v551462 (V : ValuationSubring ℂ) (hp : p.Prime) (lt : V.valuation p < 1) (U : Matrix ι ι ℂ)
    (hU : ∀ i j, U i j ∈ V ∧ U i j ∈ algebraicClosure ℚ ℂ) (d : V.valuation U.det = 1) (l : ι → ℂ) (hl : ∀ c, l c ∈ V)
    (h : ∀ S : ι → ℂ, (∀ b, S b ∈ V ∧ S b ∈ algebraicClosure ℚ ℂ ∧ V.valuation (S b ^ p - (U *ᵥ S) b) < 1) →
      V.valuation (l ⬝ᵥ S) < 1) (c : ι) : V.valuation (l c) < 1 := by
  classical
  haveI := Fact.mk hp
  obtain ⟨k, _, r, hr⟩ : ∃ (k : Type) (_ : Field k) (r : V →+* k), ∀ a, r a = 0 ↔ V.valuation a < 1 :=
    ⟨_, inferInstance, IsLocalRing.residue V, fun a => (IsLocalRing.residue_eq_zero_iff a).trans (V.valuation_lt_one_iff a)⟩
  haveI : CharP k p := (CharP.charP_iff_prime_eq_zero hp).2 ((map_natCast r p).symm.trans ((hr _).2 lt))
  letI := ZMod.algebra k p
  let k₀ : Subfield k := { ((algebraicClosure ℚ ℂ).toSubfield.toSubring.comap V.subtype).map r with
    inv_mem' := by
      rintro _ ⟨y, hy, rfl⟩
      by_cases c : r y = 0
      · exact ⟨y, hy, by rw [c, _root_.inv_zero]⟩
      obtain ⟨z, e⟩ := ((V.valuation_eq_one_iff y).2 ((V.valuation_le_one y).eq_of_not_lt (mt (hr y).2 c))).exists_left_inv
      exact ⟨z, show (z : ℂ) ∈ algebraicClosure ℚ ℂ from eq_inv_of_mul_eq_one_left (congrArg Subtype.val e) ▸ inv_mem hy,
        eq_inv_of_mul_eq_one_left (by rw [← map_mul, e, map_one])⟩ }
  let U₁ : Matrix ι ι V := of fun i j => ⟨_, (hU i j).1⟩
  let F := IntermediateField.adjoin (ZMod p) (Set.range fun x : ι × ι => r (U₁ x.1 x.2))
  haveI : FiniteDimensional (ZMod p) F := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨x, rfl⟩
    obtain ⟨f, w085608, hf⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (mem_algebraicClosure_iff.1 (hU x.1 x.2).2)
    refine IsAlgebraic.isIntegral ⟨f.primPart.map (algebraMap ℤ (ZMod p)), fun z => (Nat.prime_iff_prime_int.1 hp).2.1
      (f.isPrimitive_primPart _ ((Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1
        ((Polynomial.coeff_map _ i).symm.trans (congrArg (·.coeff i) z)))), ?_⟩
    rw [Polynomial.aeval_map_algebraMap]
    refine (Polynomial.aeval_algHom_apply r.toIntAlgHom _ _).trans ?_
    rw [show Polynomial.aeval (U₁ x.1 x.2) f.primPart = 0 from Subtype.ext ((Polynomial.aeval_algHom_apply V.subtype.toIntAlgHom
      _ _).symm.trans (Polynomial.aeval_primPart_eq_zero w085608 hf)), map_zero])
  haveI : Finite F.toSubfield := Module.finite_of_finite (ZMod p) (M := F)
  refine (hr ⟨_, hl c⟩).1 (w495300 k₀ F.toSubfield ((IntermediateField.adjoin_le_iff (T := k₀.toIntermediateField fun a =>
    ZMod.natCast_zmod_val a ▸ (map_natCast (algebraMap (ZMod p) k) _).symm ▸ natCast_mem k₀ _)).2 (by
      rintro _ ⟨x, rfl⟩; exact ⟨_, (hU x.1 x.2).2, rfl⟩)) (fun N w314287 => ?_) (of fun i j => ⟨r (U₁ i j),
        IntermediateField.subset_adjoin _ _ ⟨(i, j), rfl⟩⟩) (fun z => ?_) (fun c => r ⟨_, hl c⟩) (fun S s1 s2 => ?_) c)
  · have w087246 := Nat.one_lt_pow w314287.ne' hp.one_lt
    have sp : (Polynomial.X ^ p ^ N - Polynomial.X : Polynomial V).Splits := Polynomial.Splits.of_splits_map_of_injective
      (i := V.subtype) Subtype.val_injective (IsAlgClosed.splits _) fun a ha => ⟨⟨a, (w414807 V w087246 (by
        simpa [sub_eq_zero] using Polynomial.isRoot_of_mem_roots ha)).1⟩, rfl⟩
    have mp : (Polynomial.X ^ p ^ N - Polynomial.X : Polynomial V).map r = Polynomial.X ^ p ^ N - Polynomial.X := by simp
    have ne := FiniteField.X_pow_card_pow_sub_X_ne_zero k w314287.ne' hp.one_lt
    refine ⟨⟨_, Polynomial.nodup_roots (galois_poly_separable (K := k) p (p ^ N) (dvd_pow_self p w314287.ne'))⟩,
      (mp ▸ sp.map r).natDegree_eq_card_roots.symm.trans (FiniteField.X_pow_card_pow_sub_X_natDegree_eq k w314287.ne' hp.one_lt),
      fun a ha => ⟨?_, by simpa [sub_eq_zero] using Polynomial.isRoot_of_mem_roots ha⟩⟩
    obtain ⟨y, w223984, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_le ((congrArg Polynomial.roots mp).symm.trans
      (sp.roots_map_of_ne_zero (mp.trans_ne ne))).le ha)
    exact ⟨y, (w414807 V w087246 (congrArg Subtype.val (show y ^ p ^ N = y by
      simpa [sub_eq_zero] using Polynomial.isRoot_of_mem_roots w223984))).2, rfl⟩
  · exact ((congrArg V.valuation (V.subtype.map_det U₁)).trans d).not_lt ((hr _).1 ((r.map_det U₁).trans
      ((F.toSubfield.subtype.map_det _).symm.trans (congrArg Subtype.val z))))
  · choose y w223984 y2 using s1
    obtain rfl := funext y2
    refine (r.map_dotProduct (fun c => ⟨_, hl c⟩) y).symm.trans ((hr _).2 ((congrArg V.valuation
      (V.subtype.map_dotProduct _ y)).trans_lt (h _ fun b => ⟨(y b).2, w223984 b, ?_⟩)))
    exact (congrArg (fun t => V.valuation (_ - t)) (V.subtype.map_mulVec U₁ y b)).symm.trans_lt ((hr (y b ^ p - (U₁ *ᵥ y) b)).1 (by
      rw [map_sub, map_pow, r.map_mulVec, congrFun s2 b]; exact sub_self _))

end
end w581521.w243304.w101995
