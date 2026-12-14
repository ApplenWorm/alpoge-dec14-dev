import Mathlib
set_option autoImplicit false

namespace w756626.K.w179746
open MvPolynomial Finset
open scoped Classical
noncomputable section
variable {k K σ κ : Type} [Field k] [Field K] [Algebra k K] {g : ℕ}
theorem term [Fintype σ] (v : κ) (r : σ → κ) (m : σ → Fin (g + 1)) :
    ∃ u : κ →₀ ℕ, (X v * ∏ s, X (r s) ^ (m s : ℕ) : MvPolynomial κ k) = monomial u 1 ∧ u.degree ≤ Fintype.card σ * g + 1 := by
  refine ⟨Finsupp.single v 1 + ∑ s, Finsupp.single (r s) (m s : ℕ), ?_, ?_⟩
  · rw [monomial_single_add, pow_one, monomial_sum_one]
    simp only [X_pow_eq_monomial]
  · simp only [map_add, map_sum, Finsupp.degree_single]
    rw [add_comm]
    exact Nat.succ_le_succ (sum_le_card_nsmul _ _ g fun s _ => Nat.lt_succ_iff.1 (m s).2)
theorem w301269 (y : κ → K) (a b : κ) : aeval y (X a + monomial (Finsupp.single b 1) ((-1 : ℤ) : k)) = 0 ↔ y a = y b := by
  simp [aeval_monomial, add_neg_eq_zero]
theorem w361913 {T : Set (MvPolynomial σ k)} [CharZero k] {n : ℕ} (c : T.encard ≤ n) (h : ∀ i < g, C (i : k) ∈ T) (N : Submonoid (MvPolynomial σ k)) :
    ∃ F : Finset (MvPolynomial σ k), g + F.card ≤ n ∧ (∀ P ∈ F, P ∈ T) ∧ ∏ l : F, l.1 ∈ N ∧ ∀ Q ∈ N, Q ≠ 0 → Q ∈ T → Q ∣ ∏ l : F, l.1 := by
  have f := Set.finite_of_encard_le_coe c
  rw [f.encard_eq_coe_toFinset_card, Nat.cast_le] at c
  let z := (range g).image fun i : ℕ => (C (i : k) : MvPolynomial σ k)
  have a := card_sdiff_add_card_eq_card (s := z) (image_subset_iff.2 fun i u => f.mem_toFinset.2 (h i (mem_range.1 u)))
  have b : z.card = g := (card_image_of_injective _ ((C_injective σ k).comp Nat.cast_injective)).trans (card_range g)
  have e := card_filter_le (f.toFinset \ z) (· ∈ N)
  refine ⟨(f.toFinset \ z).filter (· ∈ N), by omega, fun P u => f.mem_toFinset.1 (mem_sdiff.1 (mem_filter.1 u).1).1,
    prod_mem fun l _ => (mem_filter.1 l.2).2, fun Q u v w => ?_⟩
  by_cases m : Q ∈ z
  · obtain ⟨i, -, rfl⟩ := mem_image.1 m
    exact ((Ne.isUnit fun q => v (by rw [q, C_0])).map C).dvd
  · exact dvd_prod_of_mem Subtype.val (mem_univ ⟨Q, mem_filter.2 ⟨mem_sdiff.2 ⟨f.mem_toFinset.2 w, m⟩, u⟩⟩)
theorem v513519 [Fintype σ] {T : Set (MvPolynomial σ k)} (d : ∀ P ∈ T, P.totalDegree ≤ g) : ∃ e : (σ → Fin (g + 1)) → (σ → Fin (g + 1)) → k,
    ∀ z : σ → K, (∀ i, ∑ m, algebraMap k K (e i m) * ∏ s, z s ^ (m s : ℕ) = 0) ↔ Ideal.span T ≤ RingHom.ker (aeval z : _ →ₐ[k] K) := by
  let φ := Fintype.linearCombination k fun m : σ → Fin (g + 1) => (∏ s, X s ^ (m s : ℕ) : MvPolynomial σ k)
  let W := ((Ideal.span T).restrictScalars k).comap φ
  obtain ⟨π, h⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  have ev : ∀ (z : σ → K) c, aeval z (φ c) = ∑ m, algebraMap k K (c m) * ∏ s, z s ^ (m s : ℕ) := fun z c => by
    simp [φ, Fintype.linearCombination_apply, Algebra.smul_def]
  refine ⟨fun i => (π (Pi.single i 1)).1, fun z => ⟨fun u => Ideal.span_le.2 fun P p => ?_, fun u i => (ev z _).symm.trans (u (π _).2)⟩⟩
  obtain ⟨c, rfl⟩ : P ∈ LinearMap.range φ := by
    rw [Fintype.range_linearCombination, P.as_sum]
    refine sum_mem fun u v => ?_
    rw [monomial_eq, ← smul_eq_C_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun s => ⟨u s, Nat.lt_succ_of_le
      ((Finsupp.le_degree s u).trans ((le_totalDegree v).trans (d P p)))⟩, rfl⟩)
  have e : c = ∑ i, c i • (π (Pi.single i 1)).1 := by
    have := congrArg Subtype.val (LinearMap.congr_fun h ⟨c, Ideal.subset_span p⟩)
    refine this.symm.trans ((congrArg (fun x => (π x).1) (pi_eq_sum_univ' c)).trans ?_)
    simp
  change aeval z (φ c) = 0
  rw [e, map_sum, map_sum]
  exact sum_eq_zero fun i _ => by rw [map_smul, map_smul, ev, u, smul_zero]
def lam (l : K →ₗ[k] k) (F : MvPolynomial σ K) : MvPolynomial σ k := ∑ m ∈ F.support, monomial m (l (F.coeff m))
theorem w852079 (l : K →ₗ[k] k) (F : MvPolynomial σ K) (m : σ →₀ ℕ) : (lam l F).coeff m = l (F.coeff m) := by
  simp only [lam, coeff_sum, coeff_monomial, sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, map_zero]
theorem w488643 (l : K →ₗ[k] k) (F : MvPolynomial σ K) (x : σ → k) : aeval x (lam l F) = l (aeval (algebraMap k K ∘ x) F) := by
  rw [lam, map_sum, aeval_def (algebraMap k K ∘ x), eval₂_eq, map_sum]
  refine sum_congr rfl fun m _ => ?_
  simp only [aeval_monomial, Function.comp, ← map_pow, ← map_prod, Algebra.algebraMap_self, RingHom.id_apply]
  rw [mul_comm (F.coeff m), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  rfl
theorem v467982 {J : Ideal (MvPolynomial σ k)} {T : Set (MvPolynomial σ K)} (h : ∀ F ∈ T, ∀ l, lam l F ∈ J) {P : MvPolynomial σ k}
    (p : map (algebraMap k K) P ∈ Ideal.span T) : P ∈ J := by
  have ad : ∀ (l : K →ₗ[k] k) (F G : MvPolynomial σ K), lam l (F + G) = lam l F + lam l G := fun l F G => by ext m; simp [w852079]
  have : ∀ F ∈ Ideal.span T, ∀ l, lam l F ∈ J := fun F u => by
    induction u using Submodule.span_induction with
    | mem F u => exact h F u
    | zero => exact fun l => by simp [lam]
    | add F G _ _ a b => exact fun l => ad l F G ▸ add_mem (a l) (b l)
    | smul G F _ a =>
      rw [smul_eq_mul]
      induction G using MvPolynomial.induction_on with
      | C c => exact fun l => Set.mem_of_eq_of_mem (by ext m; simp [w852079]) (a (l ∘ₗ LinearMap.mulLeft k c))
      | add G G' u v => exact fun l => by rw [add_mul, ad]; exact add_mem (u l) (v l)
      | mul_X G s u =>
        refine fun l => Set.mem_of_eq_of_mem ?_ (J.mul_mem_right (X s) (u l))
        ext m
        rw [mul_right_comm, w852079, coeff_mul_X', coeff_mul_X', w852079, apply_ite l, map_zero]
  obtain ⟨l, e⟩ := (Algebra.linearMap k K).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap k K).injective)
  refine Set.mem_of_eq_of_mem ?_ (this _ p l)
  ext m
  rw [w852079, coeff_map]
  exact (LinearMap.congr_fun e _).symm
theorem v105279 [IsAlgClosed k] [Finite σ] (p : Ideal (MvPolynomial σ k)) [p.IsPrime] (f : κ → σ) {T : Set (MvPolynomial κ K)} {S : Set (κ → K)}
    (s : ∀ x, x ∈ S ↔ ∃ z : σ → K, p ≤ RingHom.ker (aeval z : _ →ₐ[k] K) ∧ ∀ l, x l = z (f l)) (e : vanishingIdeal K S = Ideal.span T)
    (d : ∀ F ∈ T, F.totalDegree ≤ g) : ∃ T' : Set (MvPolynomial κ k), p.comap (rename f) = Ideal.span T' ∧ ∀ P ∈ T', P.totalDegree ≤ g := by
  refine ⟨{P | ∃ F ∈ T, ∃ l, lam l F = P}, le_antisymm (fun P u => v467982 (fun F v l => Ideal.subset_span (by exact ⟨F, v, l, rfl⟩)) (e.le fun x v => ?_))
    (Ideal.span_le.2 ?_), ?_⟩
  · obtain ⟨z, a, b⟩ := (s x).1 v
    rw [aeval_map_algebraMap, show x = z ∘ f from _root_.funext b, ← aeval_rename]
    exact a u
  · rintro _ ⟨F, v, l, rfl⟩
    refine (IsPrime.vanishingIdeal_zeroLocus (K := k) p).le fun x w => ?_
    rw [aeval_rename, w488643, e.ge (Ideal.subset_span v) (algebraMap k K ∘ x ∘ f) ((s _).2 ⟨algebraMap k K ∘ x, fun Q y => ?_, fun _ => rfl⟩), map_zero]
    exact (aeval_algebraMap_apply K x Q).trans (by rw [w Q y, map_zero])
  · rintro _ ⟨F, v, l, rfl⟩
    have : (lam l F).support ⊆ F.support := fun m u => mem_support_iff.2 fun z => mem_support_iff.1 u (by rw [w852079, z, map_zero])
    exact le_trans (b := F.totalDegree) (sup_mono this) (d F v)
theorem opt {a : σ → K} {t : K} (h : Transcendental (IntermediateField.adjoin k (Set.range a)) t) :
    RingHom.ker (aeval (fun o : Option σ => o.elim t a) : _ →ₐ[k] K) = (RingHom.ker (aeval a : _ →ₐ[k] K)).map (rename some) := by
  refine le_antisymm (fun P u => ?_) (Ideal.map_le_iff_le_comap.2 fun P u => (aeval_rename _ _ _).trans u)
  obtain ⟨Q, rfl⟩ := (optionEquivLeft k σ).symm.surjective P
  have e : (optionEquivLeft k σ).symm Q = ∑ i ∈ Q.support, rename some (Q.coeff i) * X none ^ i := by
    conv_lhs => rw [Q.as_sum_support_C_mul_X_pow]
    simp [optionEquivLeft_symm_apply]
  let b : σ → IntermediateField.adjoin k (Set.range a) := fun s => ⟨a s, IntermediateField.subset_adjoin _ _ ⟨s, rfl⟩⟩
  have c : ∀ R : MvPolynomial σ k, algebraMap _ K (aeval b R) = aeval a R := fun R => (aeval_algebraMap_apply K b R).symm
  have z : Q.map (aeval b : _ →ₐ[k] _).toRingHom = 0 := by_contra fun n => h ⟨_, n, by
    rw [RingHom.mem_ker, e, map_sum] at u
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def, ← u]
    exact sum_congr rfl fun i _ => by rw [map_mul, map_pow, aeval_X, aeval_rename]; exact congrArg (· * t ^ i) (c _)⟩
  rw [e]
  refine sum_mem fun i _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ((c _).symm.trans ((map_eq_zero _).2 ?_)))
  simpa using congrArg (Polynomial.coeff · i) z
end
end w756626.K.w179746
