import P.M20782
set_option autoImplicit false

namespace w675311.w463310
open MvPolynomial Matrix IsLocalRing
theorem w502884 {T : Type} [Fintype T] {N : ℕ} (w : Matrix T (Fin N) ℤ) : ∃ q : ℕ, 0 < q ∧ ((∃ μ ≠ 0, w *ᵥ μ = 0) ∨
    ∀ (k : Type) [Field k] (y : Fin N → k), (q : k) ≠ 0 → w.map (Int.castRingHom k) *ᵥ y = 0 → y = 0) := by
  by_cases h : (wᴴ * w).det = 0
  · obtain ⟨μ, m, e⟩ := exists_mulVec_eq_zero_iff.2 h
    exact ⟨1, one_pos, .inl ⟨μ, m, (conjTranspose_mul_self_mulVec_eq_zero w μ).1 e⟩⟩
  · refine ⟨_, Int.natAbs_pos.2 h, .inr fun k _ y q e => eq_zero_of_mulVec_eq_zero (M := (wᴴ * w).map (Int.castRingHom k)) (fun z => q ?_)
      (by rw [Matrix.map_mul, ← mulVec_mulVec, e, mulVec_zero])⟩
    have z' : (((wᴴ * w).det : ℤ) : k) = 0 := ((Int.castRingHom k).map_det _).trans z
    rw [Nat.cast_natAbs]
    rcases abs_choice (wᴴ * w).det with a | a
    · rw [a, z']
    · rw [a, Int.cast_neg, z', neg_zero]
theorem v807956 (k : Type) [Field k] [PerfectField k] : ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (O : ValuationSubring K) (t : K),
    PerfectField (ResidueField O) ∧ (∀ a, algebraMap k K a ∈ O) ∧ t ≠ 0 ∧ O.valuation t ≠ 1 := by
  let O : ValuationSubring (FractionRing (PowerSeries k)) := .ofSubring (algebraMap (PowerSeries k) _).range (ValuationRing.isInteger_or_isInteger _)
  let f : PowerSeries k →+* O := (algebraMap (PowerSeries k) _).codRestrict O fun a => ⟨a, rfl⟩
  have inj : Function.Injective f := fun a b e => IsFractionRing.injective _ (FractionRing (PowerSeries k)) (congrArg Subtype.val e)
  have sj : Function.Surjective f := fun ⟨_, a, e⟩ => ⟨a, Subtype.ext e⟩
  have nu : ¬ IsUnit (f PowerSeries.X) := fun u => PowerSeries.X_prime.not_isUnit ((MulEquiv.isUnit_map (f := RingEquiv.ofBijective f ⟨inj, sj⟩)).1 u)
  refine ⟨_, _, inferInstance, O, f PowerSeries.X, ?_, fun a => ⟨PowerSeries.C a, rfl⟩, fun z => PowerSeries.X_ne_zero (inj ((Subtype.ext z).trans (map_zero f).symm)),
    fun z => nu ((O.valuation_eq_one_iff _).2 z)⟩
  let _ : Algebra k (ResidueField O) := (((residue O).comp f).comp PowerSeries.C).toAlgebra
  have : Algebra.IsAlgebraic k (ResidueField O) := ⟨fun a => by
    obtain ⟨b, rfl⟩ := (residue_surjective.comp sj) a
    rw [b.eq_X_mul_shift_add_const, Function.comp_apply, map_add, map_add, map_mul, map_mul, (residue_eq_zero_iff _).2 nu, zero_mul, zero_add]
    exact isAlgebraic_algebraMap _⟩
  exact Algebra.IsAlgebraic.perfectField k
theorem v116123 {K ι : Type} [Field K] {t : K} (t0 : t ≠ 0) (f : ι → ℤ) (s : Finset ι) : ∏ i ∈ s, t ^ f i = t ^ ∑ i ∈ s, f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s m ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ t0]
variable {s N : ℕ} {k : Type} [Field k]
theorem co (F : w572068 s N k) (q : v973332 s N) (α : v973332 s N →₀ ℕ) : (X q * pderiv q F).coeff α = α q * F.coeff α := by
  induction F using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [X_mul_pderiv_monomial, coeff_smul, coeff_monomial, nsmul_eq_mul]
    split_ifs with h <;> simp [h]
  | add p q a b => simp [mul_add, a, b]
theorem v089970 (F : w572068 s N k) (y : Fin N → k) (α : v973332 s N →₀ ℕ) : (w393319 (diagonal y) F).coeff α = (∑ i, (∑ l, (α (l, i) : k)) * y i) * F.coeff α := by
  have e : ∀ l i, ∑ j, C (diagonal y i j) * (X (l, j) * pderiv (l, i) F) = C (y i) * (X (l, i) * pderiv (l, i) F) := fun l i => by
    rw [Finset.sum_eq_single i (fun j _ n => by rw [diagonal_apply_ne' _ n, C_0, zero_mul]) fun n => (n (Finset.mem_univ i)).elim, diagonal_apply_eq]
  simp only [w393319, e, coeff_sum, coeff_C_mul, co, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem v121055 (F : w572068 s N k) (u : Fin N → k) (h : ∀ α ∈ F.support, ∏ q : v973332 s N, u q.2 ^ α q = 1) : w547636 (diagonal u) F = F := by
  have e : ∀ q : v973332 s N, (∑ j, C (diagonal u q.2 j) * X (q.1, j) : w572068 s N k) = C (u q.2) * X q := fun q => by
    rw [Finset.sum_eq_single q.2 (fun j _ n => by rw [diagonal_apply_ne' _ n, C_0, zero_mul]) fun n => (n (Finset.mem_univ _)).elim, diagonal_apply_eq]
  rw [w547636, aeval_def, eval₂_eq']
  refine (Finset.sum_congr rfl fun α hα => ?_).trans F.as_sum.symm
  simp only [e, mul_pow, Finset.prod_mul_distrib, ← C_pow]
  rw [← map_prod C, h α hα, C_1, one_mul, monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, algebraMap_eq]
end w675311.w463310
open w675311.w463310 MvPolynomial Matrix in
theorem w675311.w968948 : w675311.w800738 → w675311.w552837 := by
  intro _ s N d
  choose q q0 hq using fun T : Finset (v973332 s N →₀ ℕ) => w502884 (Matrix.of fun (α : T) i => ∑ l, (α.1 (l, i) : ℤ))
  refine ⟨∏ T ∈ (w141595 s N d).powerset, q T, Finset.prod_pos fun T _ => q0 T, fun k _ _ F y n m w109547 z => ?_⟩
  rw [Nat.cast_prod] at n
  rcases hq F.support with ⟨μ, w310890, e⟩ | h
  · obtain ⟨K, _, _, O, t, _, w628036, t0, t1⟩ := v807956 k
    have le : ∀ t : K, t ≠ 0 → ∀ i, O.valuation t ^ μ i ≤ 1 := fun t t0 i => by
      have w := w109547 K O (GeneralLinearGroup.mkOfDetNeZero (diagonal fun i => t ^ μ i) (by
        rw [det_diagonal]
        exact Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ t0)) w628036 (v121055 _ _ fun α hα => by
          have a : ∑ i, (∑ l, (α (l, i) : ℤ)) * μ i = 0 := congrFun e ⟨α, support_map_subset _ _ hα⟩
          simp only [← zpow_natCast, ← _root_.zpow_mul]
          rw [v116123 t0, Fintype.sum_prod_type_right, ← zpow_zero t, ← a]
          simp only [← Finset.mul_sum, mul_comm]) i i
      rw [← map_zpow₀, O.valuation_le_one_iff]
      exact (congrArg (· ∈ O) (diagonal_apply_eq (fun i => t ^ μ i) i)).mp w
    refine (w310890 (funext fun i => ?_)).elim
    have p := O.valuation.pos_iff.2 t0
    have a := le t⁻¹ (inv_ne_zero t0) i
    rw [map_inv₀, _root_.inv_zpow, inv_le_one₀ (zpow_pos p _)] at a
    exact (zpow_eq_one_iff_right₀ p.le t1).1 ((le t t0 i).antisymm a)
  · refine h k y (Finset.prod_ne_zero_iff.1 n _ (Finset.mem_powerset.2 m)) (funext fun α => ?_)
    have a := v089970 F y α
    rw [z] at a
    simpa [mulVec, dotProduct] using (mul_eq_zero.1 a.symm).resolve_right (mem_support_iff.1 α.2)
