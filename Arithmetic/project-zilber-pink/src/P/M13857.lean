import P.M19972
import P.M57492

set_option autoImplicit false
noncomputable section
namespace w581521.H.w328453
open Polynomial w810138.w250134 w581521.N
variable {σ K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] {n : ℕ} {O : ValuationSubring L}

theorem w533303 [Finite σ] {B A : Type} [CommRing B] [IsDomain B] [CommRing A] [IsDomain A] [Algebra ℚ B] [Algebra ℚ A]
    [Algebra B A] [IsScalarTower ℚ B A] [Algebra.IsIntegral B A] (inj : Function.Injective (algebraMap B A)) {x : σ → A}
    {t : σ → B} (hx : AlgebraicIndependent ℚ x) (ht : ∀ b, b ∈ Algebra.adjoin ℚ (Set.range t)) : AlgebraicIndependent ℚ t := by
  have := (faithfulSMul_iff_algebraMap_injective B A).2 inj
  have e := trdeg_add_eq ℚ B (A := A)
  rw [trdeg_eq_zero (R := B), add_zero] at e
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range t)) B :=
    ⟨fun b => isAlgebraic_algebraMap (⟨b, ht b⟩ : Algebra.adjoin ℚ (Set.range t))⟩
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ t (e ▸ hx.cardinalMk_le_trdeg)).1
theorem w782945 [Finite σ] {x t : σ → K} (hx : AlgebraicIndependent ℚ x) (h : ∀ i, x i ∈ w377109 t) : AlgebraicIndependent ℚ t := by
  let B := Algebra.adjoin ℚ (Set.range t)
  let t' : σ → B := fun i => ⟨t i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  let x' : σ → integralClosure B K := fun i => ⟨x i, (w912447 (algebraMap B K)).2 fun O hO =>
    w160371.1 (h i) O (fun i => hO (t' i)) fun q => hO (algebraMap ℚ B q)⟩
  have s : (Subtype.val : B → K) ⁻¹' Set.range t ⊆ Set.range t' := fun c ⟨i, e⟩ => ⟨i, Subtype.ext e⟩
  have inj : Function.Injective (algebraMap B (integralClosure B K)) := fun _ _ e =>
    Subtype.ext (congrArg (fun c : integralClosure B K => (c : K)) e)
  exact (w533303 (x := x') (t := t') inj
    (.of_comp ((integralClosure B K).val.restrictScalars ℚ) hx) fun b => Algebra.adjoin_mono s
      ((Algebra.adjoin_adjoin_coe_preimage (R := ℚ) (s := Set.range t)).ge Algebra.mem_top)).map' (f := B.val) Subtype.val_injective

theorem w029846 {t : σ → K} {b : K} (h : b ∈ w377109 t) : ∃ M : ℕ, 0 < M ∧ M * b ∈ w455416 t := by
  letI : Algebra (MvPolynomial σ ℤ) (MvPolynomial σ ℚ) := MvPolynomial.algebraMvPolynomial
  letI := (w059768 t).toAlgebra
  letI := (w482091 t).toAlgebra
  haveI : IsScalarTower (MvPolynomial σ ℤ) (MvPolynomial σ ℚ) K :=
    .of_algebraMap_eq fun f => (MvPolynomial.aeval_map_algebraMap ℚ t f).symm
  obtain ⟨⟨_, m, hm, rfl⟩, i⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    ((nonZeroDivisors ℤ).map (MvPolynomial.C (σ := σ))) (Rₘ := MvPolynomial σ ℚ) b ((w912447 (w482091 t)).2 fun O hO =>
      w160371.1 h O (fun i => by simpa using hO (.X i)) fun q => by simpa using hO (.C q))
  replace i : w059768 t (.C m) * b ∈ w455416 t := w925199.2 i
  rw [eq_intCast, map_intCast] at i
  refine ⟨(m * m).natAbs, Int.natAbs_pos.2 (mul_self_ne_zero.2 (nonZeroDivisors.ne_zero hm)), ?_⟩
  rw [← Int.cast_natCast, Int.natAbs_of_nonneg (mul_self_nonneg m), Int.cast_mul, mul_assoc]
  exact mul_mem (intCast_mem _ m) i
theorem w405995 {ι : Type} (s : Finset ι) (t : ι → σ → K) (b : ι → K) :
    ∃ M : ℕ, 0 < M ∧ ∀ i ∈ s, b i ∈ w377109 (t i) → M * b i ∈ w455416 (t i) := by
  choose! M h1 h2 using fun i (h : b i ∈ w377109 (t i)) => w029846 h
  refine ⟨_, Nat.factorial_pos (s.sup M), fun i hi h => ?_⟩
  obtain ⟨q, e⟩ := Nat.dvd_factorial (h1 i h) (Finset.le_sup hi)
  rw [e, mul_comm (M i), Nat.cast_mul, mul_assoc]
  exact mul_mem (natCast_mem _ q) (h2 i h)

theorem w581756 {S : Type} [SetLike S L] [SubringClass S L] {A : S} {M N : ℕ} (h : (N : L)⁻¹ ∈ A) (w314287 : 0 < N) (d : M ∣ N) :
    (M : L)⁻¹ ∈ A := by
  obtain ⟨q, rfl⟩ := d
  have := mul_mem h (natCast_mem A q)
  rwa [Nat.cast_mul, mul_inv, inv_mul_cancel_right₀ (Nat.cast_ne_zero.2 (Nat.pos_of_mul_pos_left w314287).ne')] at this
omit [CharZero L] in
theorem v912168 {a b : O.ValueGroup} (h : a ≤ 1) (h' : b ≤ 1) (e : a * b = 1) : a = 1 :=
  h.eq_or_lt.resolve_right fun l => (w718029 h' l).ne (mul_comm a b ▸ e)
theorem w213143 {N : ℕ} (h : (N : L)⁻¹ ∈ O) (w314287 : 0 < N) {c : ℤ} (d : c ∣ N) : O.valuation c = 1 := by
  obtain ⟨q, e⟩ := d
  refine v912168 (w557157 _ c) (w557157 O.valuation q) ?_
  rw [← map_mul, ← Int.cast_mul, ← e, Int.cast_natCast]
  exact w332052 (natCast_mem O N) h (Nat.cast_ne_zero.2 w314287.ne')

omit [CharZero K] in
theorem w474009 [Finite σ] {x : σ → K} (D : Finset K) (h : ∀ d ∈ D, d ∈ w455416 x) : ∃ F, F ≠ 0 ∧ ∀ d ∈ D, w059768 x F / d ∈ w455416 x := by
  classical
  have : ∀ d, ∃ F, F ≠ 0 ∧ (d ∈ D → w059768 x F / d ∈ w455416 x) := fun d => by
    by_cases c : d ∈ D ∧ d ≠ 0
    · obtain ⟨P, w097175, e⟩ := w925199.1 (h d c.1)
      obtain ⟨m, Q, nd, rfl⟩ := WfDvdMonoid.max_power_factor w097175.ne_zero irreducible_X
      rw [eval₂_mul, eval₂_pow, eval₂_X] at e
      have := w758821 (j := w059768 x) Q d
      rw [(mul_eq_zero.1 e).resolve_left (pow_ne_zero _ c.2), zero_sub, ← neg_eq_iff_eq_neg, ← neg_mul] at this
      exact ⟨_, mt X_dvd_iff.2 nd, fun _ => by
        rw [← this, mul_div_cancel_right₀ _ c.2]; exact neg_mem (w047497 (w713358 _ (w237514 x)) (h d c.1) _)⟩
    · exact ⟨1, one_ne_zero, fun m => by rw [not_not.1 fun n => c ⟨m, n⟩, div_zero]; exact zero_mem _⟩
  choose F h0 hF using this
  refine ⟨∏ d ∈ D, F d, Finset.prod_ne_zero_iff.2 fun d _ => h0 d, fun d m => ?_⟩
  rw [← Finset.prod_erase_mul _ _ m, map_mul, mul_div_assoc]
  exact mul_mem (w713358 _ (w237514 x) _) (hF d m)

omit [CharZero K] in
theorem conj [IsAlgClosed K] {x : σ → K} {φ : K} (h : φ ∈ w455416 x) : ∃ s : Finset K, (∀ r ∈ s, r ∈ w455416 x) ∧
    ∀ (L : Type) [Field L] (j : K →+* L) (ι : L ≃+* L), (∀ i, ι (j (x i)) = j (x i)) → ∃ r ∈ s, j r = ι (j φ) := by
  classical
  obtain ⟨P, w097175, e⟩ := w925199.1 h
  have p0 := (w097175.map (w059768 x)).ne_zero
  refine ⟨(P.map (w059768 x)).roots.toFinset, fun r hr => w925199.2 ⟨P, w097175, by
    rwa [Multiset.mem_toFinset, mem_roots p0, IsRoot, eval_map] at hr⟩, fun L _ j ι hι => ?_⟩
  have z : ((P.map (w059768 x)).map j).IsRoot (ι (j φ)) := by
    have := congrArg ((ι : L →+* L).comp j) e
    rwa [hom_eval₂, map_zero, show ((ι : L →+* L).comp j).comp (w059768 x) = j.comp (w059768 x) from RingHom.ext
      (w713358 (((ι : L →+* L).comp j).eqLocus j) hι), ← eval_map, ← Polynomial.map_map] at this
  obtain ⟨r, hr⟩ := (IsAlgClosed.splits _).mem_range_of_isRoot p0 z
  exact ⟨r, Multiset.mem_toFinset.2 ((mem_roots p0).2 ((isRoot_map_iff j.injective).1 (hr ▸ z))), hr⟩

theorem v319415 [IsAlgClosed K] (sh : w113473) {x : Fin (n + 1) → K} (hx : AlgebraicIndependent ℚ x) {F : MvPolynomial (Fin (n + 1)) ℤ}
    (w042989 : F ≠ 0) : ∃ (x' : Fin n → K) (P : Finset K) (y : K) (N : ℕ) (S : Multiset K) (μ ν : ℤ) (k : ℕ), 0 < N ∧
      (∀ i, x' i ∈ w455416 x) ∧ y ∈ w455416 x ∧ y ∈ P ∧ (∀ p ∈ P, p ≠ 0 ∧ p - y ∈ w455416 x') ∧
      (∀ A : Subring K, (∀ i, x' i ∈ A) → y ∈ A → (N : K)⁻¹ ∈ A → ∀ i, x i ∈ A) ∧ (∀ p ∈ S, p ∈ P) ∧ μ ∣ N ∧ ν ∣ N ∧
      μ ^ k * w059768 x F = ν * S.prod := by
  classical
  obtain ⟨c, ν, w095620, hc, hd, hl, -⟩ := sh _ F w042989
  obtain ⟨Q, hd, hl, ev⟩ : ∃ Q : (MvPolynomial (Fin (n + 1)) ℤ)[X], Q.natDegree = F.totalDegree ∧
      Q.coeff F.totalDegree = .C ν ∧ Q.eval₂ (w059768 fun i => x i - c i * (x 0 / c 0)) (x 0 / c 0) = MvPolynomial.aeval x F :=
    ⟨_, hd, hl, by simpa only [sub_add_cancel] using w859817 c F (fun i => x i - c i * (x 0 / c 0)) (x 0 / c 0)⟩
  have c0 : (c 0 : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 (hc 0).1)
  obtain ⟨x', hx'⟩ : ∃ x' : Fin n → K, ∀ i, x' i = c 0 * x i.succ - c i.succ * x 0 := ⟨_, fun _ => rfl⟩
  have hw : ∀ i, x i - c i * (x 0 / c 0) ∈ w377109 x' := fun i => w818435 (hc 0).1 (by
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [mul_div_cancel₀ _ c0, sub_self, mul_zero]
      exact zero_mem _
    · rw [mul_sub, mul_left_comm, mul_div_cancel₀ _ c0, ← hx']
      exact w113124 x' i)
  have lc : w059768 (fun i => x i - c i * (x 0 / c 0)) Q.leadingCoeff = ν := by rw [leadingCoeff, hd, hl, eq_intCast, map_intCast]
  have hr : ∀ ρ ∈ (Q.map (w059768 fun i => x i - c i * (x 0 / c 0))).roots, ρ ∈ w377109 x' := fun ρ h => w239502 w095620 (w160371.2 fun O a b =>
    lc ▸ (w912447 _).1 (RingHom.isIntegralElem_leadingCoeff_mul _ Q ρ ((eval_map _ ρ).symm.trans (isRoot_of_mem_roots h))) O
      (w713358 O fun i => w160371.1 (hw i) O a b))
  rw [← eval_map, (IsAlgClosed.splits _).eval_eq_prod_roots, leadingCoeff_map_of_leadingCoeff_ne_zero _
    (lc ▸ Int.cast_ne_zero.2 w095620), lc] at ev
  generalize (Q.map (w059768 fun i => x i - c i * (x 0 / c 0))).roots = Z at hr ev
  obtain ⟨M, M0, hM⟩ := w405995 Z.toFinset (fun _ => x') id
  have m0 : (M : K) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  have w314287 : 0 < M * c 0 * ν.natAbs := mul_pos (mul_pos M0 (hc 0).1) (Int.natAbs_pos.2 w095620)
  refine ⟨x', insert (M * x 0) (Z.map fun ρ => M * c 0 * (x 0 / c 0 - ρ)).toFinset, M * x 0, _,
    Z.map fun ρ => M * c 0 * (x 0 / c 0 - ρ), M * c 0, ν, Z.card, w314287, fun i => hx' i ▸ sub_mem
      (mul_mem (natCast_mem _ _) (w237514 x _)) (mul_mem (natCast_mem _ _) (w237514 x _)), mul_mem (natCast_mem _ _) (w237514 x 0),
    Finset.mem_insert_self _ _, fun p hp => ?_, fun A a b d => ?_, fun p h => Finset.mem_insert_of_mem (Multiset.mem_toFinset.2 h),
    by exact_mod_cast dvd_mul_right _ _, Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (dvd_mul_left _ _)), ?_⟩
  · obtain rfl | hp := Finset.mem_insert.1 hp
    · exact ⟨mul_ne_zero m0 (hx.ne_zero 0), sub_self (M * x 0) ▸ zero_mem _⟩
    obtain ⟨ρ, h, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_toFinset.1 hp)
    refine ⟨mul_ne_zero (mul_ne_zero m0 c0) fun e => (w042532 hx).v164908 w042989 (ev.symm.trans (mul_eq_zero_of_right _
      (Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨ρ, h, e⟩)))), ?_⟩
    convert neg_mem (mul_mem (natCast_mem _ (c 0)) (hM ρ (Multiset.mem_toFinset.2 h) (hr ρ h))) using 1
    rw [id]
    field_simp
    ring
  · have x0 : x 0 ∈ A := inv_mul_cancel_left₀ m0 (x 0) ▸ mul_mem (w581756 d w314287 ((dvd_mul_right _ _).mul_right _)) b
    refine Fin.cases x0 fun i => inv_mul_cancel_left₀ c0 (x i.succ) ▸ mul_mem (w581756 d w314287 ((dvd_mul_left _ _).mul_right _)) ?_
    exact sub_add_cancel (c 0 * x i.succ) (c i.succ * x 0) ▸ add_mem (hx' i ▸ a i) (mul_mem (natCast_mem _ _) x0)
  · rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, w576856, ← ev]
    push_cast
    ring

end w581521.H.w328453
