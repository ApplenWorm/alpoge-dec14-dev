import Mathlib

set_option autoImplicit false
noncomputable section
namespace w803620.w181412
open MvPolynomial Set Filter

theorem w962033 {A L : Type} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A] [Field L] [Algebra A L] [FaithfulSMul A L] (θ : L) :
    ∃ p : Polynomial A, ∀ q, Polynomial.aeval θ q = 0 ↔ p ∣ q := by
  by_cases h : RingHom.ker (Polynomial.aeval (R := A) θ) = ⊥
  · exact ⟨0, fun q => by rw [zero_dvd_iff, ← RingHom.mem_ker, h, Ideal.mem_bot]⟩
  obtain ⟨p, hp, pp⟩ := (RingHom.ker_isPrime _).exists_mem_prime_of_ne_bot h
  rw [RingHom.mem_ker] at hp
  refine ⟨p, fun q => ⟨fun hq => ?_, fun ⟨c, e⟩ => by rw [e, map_mul, hp, zero_mul]⟩⟩
  have d : p.natDegree ≠ 0 := fun e => pp.ne_zero (by
    rw [Polynomial.eq_C_of_natDegree_eq_zero e] at hp ⊢
    rw [Polynomial.aeval_C, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective A L)] at hp
    rw [hp, map_zero])
  let := FractionRing.liftAlgebra A L
  have pr := pp.irreducible.isPrimitive d
  have ir := (pr.irreducible_iff_irreducible_map_fraction_map (K := FractionRing A)).1 pp.irreducible
  have w269440 : p.map (algebraMap A (FractionRing A)) ∣ q.map (algebraMap A (FractionRing A)) := by
    by_contra n
    rcases Polynomial.aeval_ne_zero_of_isCoprime (ir.coprime_iff_not_dvd.2 n) θ with a | a
    · exact a (by rwa [Polynomial.aeval_map_algebraMap])
    · exact a (by rwa [Polynomial.aeval_map_algebraMap])
  exact pr.dvd_of_fraction_map_dvd_fraction_map w269440

theorem w596128 {F L : Type} [Field F] [Field L] [Algebra F L] {n : ℕ} (ξ : Fin (n + 1) → L) (h : AlgebraicIndependent F (ξ ∘ Fin.succ)) :
    ∃ P : MvPolynomial (Fin (n + 1)) F, ∀ Q, aeval ξ Q = 0 ↔ P ∣ Q := by
  let : Algebra (MvPolynomial (Fin n) F) L := (aeval (R := F) (ξ ∘ Fin.succ)).toAlgebra
  have : IsScalarTower F (MvPolynomial (Fin n) F) L := .of_algebraMap_eq fun c => ((aeval (R := F) (ξ ∘ Fin.succ)).commutes c).symm
  have : FaithfulSMul (MvPolynomial (Fin n) F) L := (faithfulSMul_iff_algebraMap_injective _ _).2 h
  obtain ⟨p, hp⟩ := w962033 (A := MvPolynomial (Fin n) F) (ξ 0)
  have e : ((Polynomial.aeval (R := MvPolynomial (Fin n) F) (ξ 0)).restrictScalars F).comp (finSuccEquiv F n).toAlgHom = aeval ξ := by
    refine algHom_ext fun i => Fin.cases ?_ (fun i => ?_) i
    · simp [finSuccEquiv_X_zero]
    · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, finSuccEquiv_X_succ, AlgHom.restrictScalars_apply, Polynomial.aeval_C, aeval_X]
      exact aeval_X (R := F) (ξ ∘ Fin.succ) i
  refine ⟨(finSuccEquiv F n).symm p, fun Q => ?_⟩
  rw [← map_dvd_iff (finSuccEquiv F n), AlgEquiv.apply_symm_apply, ← hp, ← e]
  rfl

section count
variable {K R : Type} [Field K] [Field R] [Algebra K R] (S : ℕ → Set R) (h1 : 1 ∈ S 0) (hm : ∀ a b g g', g ∈ S a → g' ∈ S b → g * g' ∈ S (a + b))
include h1 hm
theorem w843982 {ι : Type} (t : Finset ι) (f : ι → R) (m : ℕ) (h : ∀ i, f i ∈ S m) : ∏ i ∈ t, f i ∈ S (t.card * m) := by
  induction t using Finset.cons_induction with
  | empty => simpa using h1
  | cons i t hi ih =>
    rw [Finset.prod_cons, Finset.card_cons, add_mul, one_mul, add_comm]
    exact hm _ _ _ _ (h i) ih
theorem w181625 {g : R} {m : ℕ} (h : g ∈ S m) (a : ℕ) : g ^ a ∈ S (a * m) := by
  simpa using w843982 S h1 hm (Finset.range a) (fun _ => g) m fun _ => h
theorem w361913 {n m v : ℕ} (m0 : 0 < m) {s : R} (hs : s ∈ S m) (s0 : s ≠ 0) (w : Fin (n + 1) → R) (hw : ∀ i, s * w i ∈ S m)
    (w573381 : ∀ᶠ j : ℕ in atTop, Module.rank K (Submodule.span K (S j)) ≤ v * j ^ n) (l : Fin (n + 1)) (e : ℕ)
    (he : ∀ Q : MvPolynomial (Fin (n + 1)) K, aeval w Q = 0 → Q ≠ 0 → e ≤ degreeOf l Q) : e ≤ v * ((n + 1) * m) ^ n := by
  classical
  rcases Nat.eq_zero_or_pos e with rfl | e0
  · exact Nat.zero_le _
  obtain ⟨J, w513829⟩ := eventually_atTop.1 w573381
  obtain ⟨a, w986238, w173335⟩ : ∃ a, e ≤ a ∧ J ≤ a := ⟨e + J, by omega, by omega⟩
  let g : Fin e × (Fin n → Fin a) → Fin (n + 1) →₀ ℕ := fun γ => Finsupp.equivFunOnFinite.symm (l.insertNth (α := fun _ => ℕ) γ.1 fun i => γ.2 i)
  have w733344 : ∀ γ, g γ l = γ.1 := fun γ => by simp [g]
  have w648733 : ∀ γ i, g γ (l.succAbove i) = γ.2 i := fun γ i => by simp [g]
  have ga : ∀ γ i, g γ i ≤ a := fun γ i => by
    refine Fin.succAboveCases l ?_ (fun i => ?_) i
    · rw [w733344]; exact γ.1.2.le.trans w986238
    · rw [w648733]; exact (γ.2 i).2.le
  have gi : Function.Injective g := fun γ γ' h => Prod.ext (Fin.ext (by rw [← w733344, h, w733344])) (funext fun i => Fin.ext (by rw [← w648733, h, w648733]))
  have mem : ∀ γ, (s ^ a) ^ (n + 1) * aeval w (monomial (g γ) (1 : K)) ∈ S ((n + 1) * (a * m)) := fun γ => by
    have := w843982 S h1 hm Finset.univ (fun i => s ^ a * w i ^ g γ i) (a * m) fun i => by
      have p := hm _ _ _ _ (w181625 S h1 hm hs (a - g γ i)) (w181625 S h1 hm (hw i) (g γ i))
      rwa [← add_mul, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (ga γ i)] at p
    rw [aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
    simpa [Finset.prod_mul_distrib] using this
  have li : LinearIndependent K fun γ => (⟨_, Submodule.subset_span (mem γ)⟩ : Submodule.span K (S ((n + 1) * (a * m)))) := by
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    have z : aeval w (∑ γ, c γ • monomial (g γ) (1 : K)) = 0 := by
      have := congrArg Subtype.val hc
      simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero, ← mul_smul_comm, ← Finset.mul_sum] at this
      rw [map_sum]
      simp only [map_smul]
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (pow_ne_zero _ s0))
    have q : ∑ γ, c γ • monomial (g γ) (1 : K) = 0 := by
      by_contra q
      refine (he _ z q).not_gt ((degreeOf_lt_iff e0).2 fun α hα => ?_)
      obtain ⟨γ, -, hγ⟩ := Finset.mem_biUnion.1 (support_sum hα)
      rw [Finset.mem_singleton.1 (support_monomial_subset (support_smul hγ)), w733344]
      exact γ.1.2
    exact Fintype.linearIndependent_iff.1 ((basisMonomials (Fin (n + 1)) K).linearIndependent.comp g gi) c (by simpa using q)
  have k := li.cardinal_le_rank.trans (w513829 _ (w173335.trans (by nlinarith [Nat.le_mul_of_pos_right a m0])))
  rw [Cardinal.mk_fintype] at k
  have k' : e * a ^ n ≤ v * ((n + 1) * (a * m)) ^ n := by
    have : Fintype.card (Fin e × (Fin n → Fin a)) ≤ v * ((n + 1) * (a * m)) ^ n := by exact_mod_cast k
    simpa using this
  refine Nat.le_of_mul_le_mul_right (k'.trans_eq (by rw [mul_pow, mul_pow, mul_pow]; ring)) (pow_pos (e0.trans_le w986238) n)
end count

theorem w673750 {F : Type} [Field F] {N c : ℕ} (P : MvPolynomial (Fin N) F) (h : ∀ l, degreeOf l P ≤ c) : P.totalDegree ≤ N * c :=
  Finset.sup_le fun α hα => by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    exact (Finset.sum_le_card_nsmul _ _ c fun i _ => (monomial_le_degreeOf i hα).trans (h i)).trans (by simp)

section comp
variable {K F R L σ : Type} [Field K] [Field F] [Field R] [Field L] [Algebra K F] [Algebra K R] [Algebra F L] [Algebra K L] [IsScalarTower K F L]
theorem v341924 {ι α : Type} (e : Module.Basis ι K R) (j : R →ₐ[K] L) (h : LinearIndependent F (j ∘ e)) (s : Finset α) (c : α → F) (u : α → R) :
    ∑ a ∈ s, c a • j (u a) = 0 ↔ ∀ μ : F →ₗ[K] K, ∑ a ∈ s, μ (c a) • u a = 0 := by
  let f : ι →₀ F := ∑ a ∈ s, c a • (e.repr (u a)).mapRange (algebraMap K F) (map_zero _)
  have p : Finsupp.linearCombination F (j ∘ e) f = ∑ a ∈ s, c a • j (u a) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
    conv_rhs => rw [← e.linearCombination_repr (u a), Finsupp.linearCombination_apply, map_finsuppSum]
    simp
  have q : ∀ (μ : F →ₗ[K] K) t, μ (f t) = e.repr (∑ a ∈ s, μ (c a) • u a) t := fun μ t => by
    simp only [f, Finsupp.finsetSum_apply, map_sum, map_smul, Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_comm (c a), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  rw [← p]
  refine ⟨fun z μ => e.repr.injective (Finsupp.ext fun t => ?_), fun z => ?_⟩
  · rw [← q, linearIndependent_iff.1 h f z]
    simp
  · have : f = 0 := Finsupp.ext fun t => (Module.forall_dual_apply_eq_zero_iff K _).1 fun μ => by rw [q, z]; simp
    rw [this, map_zero]
def v879687 (μ : F →ₗ[K] K) (P : MvPolynomial σ F) : MvPolynomial σ K := ∑ α ∈ P.support, monomial α (μ (P.coeff α))
theorem w092504 (μ : F →ₗ[K] K) (P : MvPolynomial σ F) : (v879687 μ P).totalDegree ≤ P.totalDegree :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le fun _ hα => (totalDegree_monomial_le _ _).trans (le_totalDegree hα))
theorem w538806 {ι : Type} (e : Module.Basis ι K R) (j : R →ₐ[K] L) (h : LinearIndependent F (j ∘ e)) (w : σ → R) (P : MvPolynomial σ F) :
    aeval (j ∘ w) P = 0 ↔ ∀ μ : F →ₗ[K] K, aeval w (v879687 μ P) = 0 := by
  have := v341924 e j h P.support (fun α => P.coeff α) fun α => α.prod fun i k => w i ^ k
  conv_lhs => rw [P.as_sum]
  simpa only [v879687, map_sum, aeval_monomial, Algebra.smul_def, map_finsuppProd, map_pow, Function.comp_apply] using this
theorem w772474 (p : σ → K) (P : MvPolynomial σ F) : eval (algebraMap K F ∘ p) P = 0 ↔ ∀ μ : F →ₗ[K] K, aeval p (v879687 μ P) = 0 :=
  w538806 (Module.Basis.singleton Unit K) (Algebra.ofId K F) (by simp) p P
end comp

theorem hom {K σ τ : Type} [Field K] [Fintype σ] (Q : MvPolynomial σ K) {e : ℕ} (he : Q.totalDegree ≤ e) (l₀ : MvPolynomial τ K) (l : σ → MvPolynomial τ K)
    (h₀ : l₀.IsHomogeneous 1) (h : ∀ i, (l i).IsHomogeneous 1) : ∃ H : MvPolynomial τ K, H.IsHomogeneous e ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (φ : MvPolynomial τ K →ₐ[K] A) (w : σ → A), (∀ i, φ (l i) = φ l₀ * w i) → φ H = φ l₀ ^ e * aeval w Q := by
  have d : ∀ α ∈ Q.support, e - ∑ i, α i + ∑ i, α i = e := fun α hα => Nat.sub_add_cancel (by
    have := (le_totalDegree hα).trans he
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at this)
  refine ⟨∑ α ∈ Q.support, C (Q.coeff α) * (l₀ ^ (e - ∑ i, α i) * ∏ i, l i ^ α i), IsHomogeneous.sum _ _ _ fun α hα => ?_, fun A _ _ φ w hw => ?_⟩
  · have := (isHomogeneous_C τ (Q.coeff α)).mul ((h₀.pow (e - ∑ i, α i)).mul (IsHomogeneous.prod Finset.univ _ _ fun i _ => (h i).pow (α i)))
    simpa only [zero_add, one_mul, d α hα] using this
  · conv_rhs => rw [Q.as_sum]
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
    simp only [map_mul, map_pow, map_prod, hw, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, algHom_C]
    rw [← mul_assoc (φ l₀ ^ _), ← pow_add, d α hα, mul_left_comm]

theorem v957874 {K R : Type} [Field K] [Field R] [Algebra K R] {r : ℕ} (ψ : Fin r → R) {g : R} (h : g ∈ Submodule.span K (range ψ)) :
    ∃ l : MvPolynomial (Fin r) K, l.IsHomogeneous 1 ∧ aeval ψ l = g := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 h
  exact ⟨∑ i, C (c i) * X i, IsHomogeneous.sum _ _ _ fun i _ => by simpa using (isHomogeneous_C _ (c i)).mul (isHomogeneous_X K i), by simp [Algebra.smul_def]⟩

open IntermediateField in
theorem gen {K R : Type} [Field K] [CharZero K] [Field R] [Algebra K R] {n : ℕ} (n0 : 0 < n) {z : Fin n → R} (hz : IsTranscendenceBasis K z)
    (fg : (⊤ : IntermediateField K R).FG) (V : Submodule K R) (h : adjoin K {a | ∃ g g', g ∈ V ∧ g' ∈ V ∧ a = g / g'} = ⊤) :
    ∃ s ∈ V, s ≠ 0 ∧ ∃ w : Fin (n + 1) → R, (∀ i, s * w i ∈ V) ∧ AlgebraicIndependent K (w ∘ Fin.succ) ∧ adjoin K (range w) = ⊤ := by
  obtain ⟨s, hs, s0⟩ : ∃ s ∈ V, s ≠ 0 := by
    by_contra! p
    have : (⊤ : IntermediateField K R) ≤ ⊥ := h.ge.trans (adjoin_le_iff.2 fun a ⟨g, g', hg, _, e⟩ => by
      rw [e, p g hg, zero_div]; exact zero_mem _)
    obtain ⟨c, e⟩ := this (mem_top (x := z ⟨0, n0⟩))
    exact hz.1.transcendental ⟨0, n0⟩ (e ▸ isAlgebraic_algebraMap c)
  let U := V.comap (LinearMap.mulLeft K s)
  have hU : adjoin K (U : Set R) = ⊤ := eq_top_iff.2 (h.ge.trans (adjoin_le_iff.2 fun a ⟨g, g', hg, hg', e⟩ => by
    have p : ∀ g ∈ V, g / s ∈ adjoin K (U : Set R) := fun g hg => subset_adjoin K _ (by
      show s * (g / s) ∈ V
      rwa [mul_div_cancel₀ _ s0])
    rw [e, ← div_div_div_cancel_right₀ s0]
    exact div_mem (p g hg) (p g' hg')))
  have : Algebra.IsAlgebraic (Algebra.adjoin K (U : Set R)) R := isAlgebraic_adjoin_iff_top.1 ⟨fun a =>
    isAlgebraic_algebraMap (⟨a, hU.ge mem_top⟩ : adjoin K (U : Set R))⟩
  obtain ⟨t, w410407, ht⟩ := exists_isTranscendenceBasis_subset (R := K) (U : Set R)
  obtain ⟨ε⟩ := Cardinal.eq.1 (hz.cardinalMk_eq ht)
  have hy := ht.comp_equiv ε
  set y := ((↑) : t → R) ∘ ε
  let E := adjoin K (range y)
  have := hy.isAlgebraic_field
  have := fg_top_iff.1 fg
  have : Algebra.EssFiniteType E R := .of_comp K E R
  have : FiniteDimensional E R := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have : Finite (IntermediateField E R) := Field.finite_intermediateField_of_exists_primitive_element E R (Field.exists_primitive_element E R)
  obtain ⟨θ, hθ⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun M : {M : IntermediateField E R // M ≠ ⊤} => (Subalgebra.toSubmodule (M.1.restrictScalars K).toSubalgebra).comap U.subtype) fun M p =>
      M.2 <| eq_top_iff.2 fun x _ => by
        have a : adjoin K (U : Set R) ≤ M.1.restrictScalars K := adjoin_le_iff.2 fun y hy => (eq_top_iff.1 p (Submodule.mem_top (x := ⟨y, hy⟩)) :)
        exact a (hU.ge mem_top)
  have top : adjoin E {θ.1} = ⊤ := by_contra fun p => hθ ⟨_, p⟩ (subset_adjoin E {θ.1} rfl)
  refine ⟨s, hs, s0, Fin.cons θ.1 y, fun i => Fin.cases θ.2 (fun i => w410407 (ε i).2) i, hy.1, ?_⟩
  rw [Fin.range_cons, ← union_singleton, ← adjoin_adjoin_left, top, restrictScalars_top]

theorem v537254 {K F R L : Type} [Field K] [Field F] [Field R] [Field L] [Algebra K F] [Algebra K R] [Algebra F L] [Algebra K L] [IsScalarTower K F L]
    [IsAlgClosed F] (j : R →ₐ[K] L) (w401430 : ∀ (ι : Type) (ψ : ι → R), LinearIndependent K ψ → LinearIndependent F (j ∘ ψ))
    (S : ℕ → Set R) (h1 : 1 ∈ S 0) (hm : ∀ a b g g', g ∈ S a → g' ∈ S b → g * g' ∈ S (a + b)) {n m v r B : ℕ} (m0 : 0 < m) (ψ : Fin r → R)
    (hψ : (Submodule.span K (range ψ) : Set R) = S m) {s : R} (hs : s ∈ Submodule.span K (range ψ)) (s0 : s ≠ 0) (w : Fin (n + 1) → R)
    (hw : ∀ i, s * w i ∈ Submodule.span K (range ψ)) (w465623 : AlgebraicIndependent F ((j ∘ w) ∘ Fin.succ))
    (w573381 : ∀ᶠ j : ℕ in atTop, Module.rank K (Submodule.span K (S j)) ≤ v * j ^ n)
    (U : ∀ P₀ : MvPolynomial (Fin (n + 1)) F, P₀.totalDegree ≤ (n + 1) * (v * ((n + 1) * m) ^ n) →
      (∀ P, aeval (j ∘ w) P = 0 ↔ ∀ x, eval x P₀ = 0 → eval x P = 0) → ∃ P : MvPolynomial (Fin (n + 1)) F, P.totalDegree ≤ B ∧
        (∃ x, eval x P₀ = 0 ∧ eval x P ≠ 0) ∧ ∀ p : Fin (n + 1) → K, eval (algebraMap K F ∘ p) P₀ = 0 → eval (algebraMap K F ∘ p) P = 0) :
    ∃ P : MvPolynomial (Fin r) K, P.IsHomogeneous (1 + B) ∧ aeval ψ P ≠ 0 ∧
      ∀ x, (∀ (e : ℕ) (Q : MvPolynomial (Fin r) K), Q.IsHomogeneous e → aeval ψ Q = 0 → eval x Q = 0) → eval x P = 0 := by
  obtain ⟨P₀, h₀⟩ := w596128 (j ∘ w) w465623
  have ci := w538806 _ j (w401430 _ _ (Module.Basis.ofVectorSpace K R).linearIndependent) w
  have g : ∀ P, aeval (j ∘ w) P = 0 ↔ ∀ x, eval x P₀ = 0 → eval x P = 0 := fun P => by
    refine ⟨fun h x hx => ?_, fun h => ?_⟩
    · obtain ⟨c, rfl⟩ := (h₀ P).1 h
      rw [map_mul, hx, zero_mul]
    · have : P ∈ (RingHom.ker (aeval (R := F) (j ∘ w))).radical := by
        rw [← vanishingIdeal_zeroLocus_eq_radical (K := F)]
        exact fun x hx => h x (hx P₀ ((h₀ P₀).2 dvd_rfl))
      exact (RingHom.ker_isPrime _).isRadical this
  obtain ⟨P, w237790, ⟨x₀, a₀, b₀⟩, hP⟩ := U P₀ (w673750 _ fun l => w361913 S h1 hm m0 (hψ.le hs) s0 w (fun i => hψ.le (hw i)) w573381 l _ fun Q z q => by
    obtain ⟨c, e⟩ := (h₀ (map (algebraMap K F) Q)).1 (by
      rw [aeval_map_algebraMap, show aeval (j ∘ w) = j.comp (aeval w) from algHom_ext fun i => by simp, AlgHom.comp_apply, z, map_zero])
    have q' : P₀ * c ≠ 0 := fun p => q (map_injective _ (algebraMap K F).injective (by rw [e, p, map_zero]))
    refine (Nat.le_add_right _ _).trans ((degreeOf_mul_eq (left_ne_zero_of_mul q') (right_ne_zero_of_mul q')).ge.trans ?_)
    rw [← e]
    exact degreeOf_le_iff.2 fun α hα => monomial_le_degreeOf l (support_map_subset _ _ hα)) g
  obtain ⟨μ, hμ⟩ : ∃ μ : F →ₗ[K] K, aeval w (v879687 μ P) ≠ 0 := by
    by_contra! p
    exact b₀ ((g P).1 ((ci P).2 p) x₀ a₀)
  obtain ⟨l₀, d₀, e₀⟩ := v957874 ψ hs
  choose l d e using fun i => v957874 ψ (hw i)
  have e' : ∀ i, aeval ψ (l i) = aeval ψ l₀ * w i := fun i => by rw [e, e₀]
  obtain ⟨H, w797778, hH⟩ := hom (v879687 μ P) ((w092504 μ P).trans w237790) l₀ l d₀ d
  refine ⟨l₀ * H, d₀.mul w797778, ?_, fun x hx => ?_⟩
  · rw [map_mul, hH R (aeval ψ) w e', e₀]
    exact mul_ne_zero s0 (mul_ne_zero (pow_ne_zero _ s0) hμ)
  · change aeval x (l₀ * H) = 0
    rw [map_mul]
    by_cases z : aeval x l₀ = 0
    · rw [z, zero_mul]
    let p : Fin (n + 1) → K := fun i => aeval x (l i) / aeval x l₀
    have f670928 : ∀ i, aeval x (l i) = aeval x l₀ * p i := fun i => (mul_div_cancel₀ _ z).symm
    have sp : ∀ Q : MvPolynomial (Fin (n + 1)) K, aeval w Q = 0 → aeval p Q = 0 := fun Q q => by
      obtain ⟨G, w327731, hG⟩ := hom Q le_rfl l₀ l d₀ d
      have : aeval x G = 0 := hx _ G w327731 (by rw [hG R (aeval ψ) w e', q, mul_zero])
      rw [hG K (aeval x) p f670928] at this
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ z)
    rw [hH K (aeval x) p f670928, (w772474 p P).1 (hP p ((w772474 p P₀).2 fun ν => sp _ ((ci P₀).1 ((h₀ P₀).2 dvd_rfl) ν))) μ, mul_zero, mul_zero]

open IntermediateField in
theorem up {K F R L σ : Type} [Field K] [Field F] [Field R] [Field L] [Algebra K F] [Algebra K R] [Algebra F L] [Algebra K L] [IsScalarTower K F L]
    (j : R →ₐ[K] L) (fr : adjoin F (range j) = ⊤) {w : σ → R} (h : adjoin K (range w) = ⊤) : adjoin F (range (j ∘ w)) = ⊤ := by
  have : adjoin K (range w) ≤ ((adjoin F (range (j ∘ w))).restrictScalars K).comap j :=
    adjoin_le_iff.2 fun _ ⟨i, e⟩ => subset_adjoin F (range (j ∘ w)) ⟨i, congrArg j e⟩
  exact eq_top_iff.2 (fr.ge.trans (adjoin_le_iff.2 fun _ ⟨a, e⟩ => e ▸ this (h.ge mem_top)))

open IntermediateField in
theorem w797073 {F L : Type} [Field F] [Field L] [Algebra F L] {E : IntermediateField F L} (h : E = ⊤) : Algebra.IsAlgebraic E L :=
  ⟨fun a => isAlgebraic_algebraMap (⟨a, h.ge mem_top⟩ : E)⟩

open IntermediateField in
theorem w150785 {F L : Type} [Field F] [Field L] [Algebra F L] (h : (⊤ : IntermediateField F L).FG) :
    (⊤ : IntermediateField F (⊤ : IntermediateField F L)).FG ∧
      adjoin F (range ((topEquiv (F := F) (E := L)).symm : L →ₐ[F] (⊤ : IntermediateField F L))) = ⊤ := by
  refine ⟨?_, eq_top_iff.2 fun a _ => subset_adjoin F _ ((topEquiv (F := F) (E := L)).symm.surjective a)⟩
  have := fg_top_iff.1 h
  exact fg_top_iff.2 ((Algebra.EssFiniteType.iff_of_algEquiv (topEquiv (F := F) (E := L))).2 this)

theorem w534775 {R : Type} [Field R] (O : ValuationSubring R) {τ : Type} (J : τ → R) {a b : ℕ} {g g' : R} (h : ∃ (c : O) (u : τ), g = c * J u ^ a)
    (h' : ∃ (c : O) (u : τ), g' = c * J u ^ b) : ∃ (c : O) (u : τ), g * g' = c * J u ^ (a + b) := by
  obtain ⟨c, u, rfl⟩ := h
  obtain ⟨c', u', rfl⟩ := h'
  rcases le_total (O.valuation (J u)) (O.valuation (J u')) with l | l
  · obtain ⟨t, e⟩ := (O.valuation_le_iff _ _).1 l
    exact ⟨c * c' * t ^ a, u', by rw [← e]; push_cast; ring⟩
  · obtain ⟨t, e⟩ := (O.valuation_le_iff _ _).1 l
    exact ⟨c * c' * t ^ b, u, by rw [← e]; push_cast; ring⟩

theorem v602423 (K : Type) [Field K] [NumberField K] {d : ℕ} (h : Module.finrank ℚ K ≤ d) : ∃ (_ : Algebra K (AlgebraicClosure ℚ))
    (E : IntermediateField ℚ (AlgebraicClosure ℚ)), Algebra.IsAlgebraic K (AlgebraicClosure ℚ) ∧ Module.rank ℚ E ≤ d ∧ ∀ c : K, algebraMap K _ c ∈ E := by
  let ι : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let : Algebra K (AlgebraicClosure ℚ) := ι.toAlgebra
  have : IsScalarTower ℚ K (AlgebraicClosure ℚ) := .of_algebraMap_eq fun c => (ι.commutes c).symm
  refine ⟨_, ι.fieldRange, .tower_top (K := ℚ) K, ?_, fun c => ⟨c, rfl⟩⟩
  rw [← ι.equivFieldRange.toLinearEquiv.rank_eq, ← Module.finrank_eq_rank]
  exact_mod_cast h

open IntermediateField in
theorem v202846 {F L : Type} [Field F] [Field L] [Algebra F L] {n δ : ℕ} (n0 : 0 < n) (h : n + 1 ≤ δ) (ξ : Fin (n + 1) → L) (w504903 : adjoin F (range ξ) = ⊤)
    (w465623 : AlgebraicIndependent F (ξ ∘ Fin.succ)) : ∃ (a : Fin δ → MvPolynomial (Fin (n + 1)) F) (b : MvPolynomial (Fin (n + 1)) F), (∀ i, (a i).totalDegree ≤ δ) ∧
      b.totalDegree ≤ δ ∧ ⊤ = adjoin F (range fun i => aeval ξ (a i) / aeval ξ b) ∧ (⊤ : IntermediateField F L) ≠ ⊥ := by
  refine ⟨fun i => X (Fin.ofNat (n + 1) i), 1, fun _ => (totalDegree_X _).trans_le (by omega), by simp,
    (eq_top_iff.2 (w504903.ge.trans (adjoin.mono _ _ _ ?_))).symm, fun p => ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨Fin.castLE h i, by simp⟩
  · obtain ⟨c, e⟩ := p.le (mem_top (x := (ξ ∘ Fin.succ) ⟨0, n0⟩))
    exact w465623.transcendental ⟨0, n0⟩ (e ▸ isAlgebraic_algebraMap c)

theorem w969160 {K F R L : Type} [Field K] [Field F] [Field R] [Field L] [Algebra K F] [Algebra K R] [Algebra F L] [Algebra K L] [IsScalarTower K F L]
    [Algebra.IsAlgebraic K F] (j : R →ₐ[K] L) {n : ℕ} {w : Fin (n + 1) → R} (w465623 : AlgebraicIndependent K (w ∘ Fin.succ)) :
    AlgebraicIndependent F ((j ∘ w) ∘ Fin.succ) := (w465623.map' j.injective).extendScalars F
end w803620.w181412
