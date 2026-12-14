import P.M19671
import P.M19154

set_option autoImplicit false
namespace w258468.w372792
section w537204
open MvPolynomial IntermediateField Set Module
variable {k K ι τ ν : Type} [Field k] [Field K] [Algebra k K]

theorem v469795 {x : ν → K} {y : ι → K} (w465623 : AlgebraicIndependent k y) (top : adjoin k (range x) = ⊤)
    (h : ∀ l, IsIntegral (Algebra.adjoin k (range y)) (x l)) : IsTranscendenceBasis k y := by
  rw [w465623.isTranscendenceBasis_iff_isAlgebraic, ← isAlgebraic_adjoin_iff_top]
  have : adjoin k (range x) ≤ (algebraicClosure (adjoin k (range y)) K).restrictScalars k :=
    adjoin_le_iff.2 (range_subset_iff.2 fun l => mem_algebraicClosure_iff.2 (isAlgebraic_adjoin_iff.2 (h l).isAlgebraic))
  exact ⟨fun a => mem_algebraicClosure_iff.1 (this (top ▸ mem_top))⟩

theorem w957445 {x : ν → K} {s : ℕ} (h : ∀ l, finrank k k⟮x l⟯ ≤ s) (T : Finset ν) : finrank k (adjoin k (x '' T)) ≤ s ^ T.card := by
  induction T using Finset.cons_induction with
  | empty => rw [Finset.coe_empty, image_empty, adjoin_empty, IntermediateField.finrank_bot, Finset.card_empty, pow_zero]
  | cons a T ha ih =>
    rw [Finset.coe_cons, image_insert_eq, insert_eq, adjoin_union, Finset.card_cons, pow_succ']
    exact (finrank_sup_le _ _).trans (Nat.mul_le_mul (h a) ih)

theorem w763338 [Fintype ν] {x : ν → K} {s : ℕ} (top : adjoin k (range x) = ⊤) (F : Type) [Field F] [Algebra k F] [Algebra F K]
    [IsScalarTower k F K] (h : ∀ l, finrank F F⟮x l⟯ ≤ s) : finrank F K ≤ s ^ Fintype.card ν := by
  have := w957445 h Finset.univ
  have t : adjoin F (range x) = ⊤ := eq_top_iff.2 fun a _ =>
    (adjoin_le_iff (T := (adjoin F (range x)).restrictScalars k)).2 (subset_adjoin F _) (top ▸ mem_top)
  rwa [Finset.coe_univ, image_univ, t, finrank_top', Finset.card_univ] at this

theorem w981806 {F : Type} [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K] {n : ℕ} {y : Fin n → F} (w465623 : AlgebraicIndependent k y)
    {a : K} {A : MvPolynomial (Fin (n + 1)) k} (w160042 : A ≠ 0) (z : aeval (Fin.cons a (algebraMap F K ∘ y) : Fin (n + 1) → K) A = 0) :
    finrank F F⟮a⟯ ≤ A.totalDegree := by
  have e : ((Polynomial.aeval a : Polynomial F →ₐ[F] K).restrictScalars k).comp ((Polynomial.mapAlgHom (aeval y)).comp
      (MvPolynomial.finSuccEquiv k n : _ →ₐ[k] _)) = aeval (Fin.cons a (algebraMap F K ∘ y) : Fin (n + 1) → K) := algHom_ext fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [finSuccEquiv_X_zero]
    · simp [finSuccEquiv_X_succ]
  have w586492 : (MvPolynomial.finSuccEquiv k n A).map (aeval y : _ →ₐ[k] F).toRingHom ≠ 0 :=
    (Polynomial.map_ne_zero_iff w465623).2 ((map_ne_zero_iff _ (MvPolynomial.finSuccEquiv k n).injective).2 w160042)
  have w858857 : Polynomial.aeval a ((MvPolynomial.finSuccEquiv k n A).map (aeval y : _ →ₐ[k] F).toRingHom) = 0 := (DFunLike.congr_fun e A).trans z
  rw [adjoin.finrank (IsAlgebraic.isIntegral ⟨_, w586492, w858857⟩)]
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ w858857) w586492).trans (Polynomial.natDegree_map_le.trans
    ((natDegree_finSuccEquiv A).trans_le (degreeOf_le_totalDegree A 0)))

theorem v616128 {n : ℕ} {y : Fin n → K} (tb : IsTranscendenceBasis k y) (z : Fin (n + 1) → K) : ¬ AlgebraicIndependent k z := fun h => by
  have := h.cardinalMk_le_trdeg
  rw [← tb.cardinalMk_eq_trdeg, Cardinal.mk_fin, Cardinal.mk_fin] at this
  exact absurd (by exact_mod_cast this) (Nat.not_succ_le_self n)

theorem v227084 {R : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] {Q : MvPolynomial τ R} (h : Q ≠ 0) :
    ∃ c ≠ (0 : R), ∃ P : MvPolynomial τ R, (∀ q, (∀ α, q ∣ P.coeff α) → IsUnit q) ∧ Q = C c * P := by
  obtain ⟨_⟩ : Nonempty (NormalizedGCDMonoid R) := inferInstance
  obtain ⟨P, hP⟩ : C (Q.support.gcd fun α => Q.coeff α) ∣ Q := (C_dvd_iff_dvd_coeff _ _).2 fun α => by
    by_cases m : α ∈ Q.support
    · exact Finset.gcd_dvd m
    · rw [notMem_support_iff.1 m]
      exact dvd_zero _
  have le : ∀ q, (∀ α, q ∣ Q.coeff α) → q ∣ Q.support.gcd fun α => Q.coeff α := fun q d => Finset.dvd_gcd fun α _ => d α
  generalize (Q.support.gcd fun α => Q.coeff α) = c at hP le
  have c0 : c ≠ 0 := fun z => h (by rw [hP, z, C_0, zero_mul])
  refine ⟨c, c0, P, fun q d => isUnit_of_dvd_one ((mul_dvd_mul_iff_left c0).1 ?_), hP⟩
  rw [mul_one]
  refine le _ fun α => ?_
  rw [hP, coeff_C_mul]
  exact mul_dvd_mul_left c (d α)

def w488775 (d : ℕ) (Q : MvPolynomial τ (MvPolynomial ι k)) : Prop := ∀ α, (Q.coeff α).totalDegree ≤ d
theorem w130411 {d : ℕ} {c : MvPolynomial ι k} (h : c.totalDegree ≤ d) : w488775 d (C c : MvPolynomial τ _) := fun α => by
  classical
  rw [coeff_C]
  split_ifs
  · exact h
  · simp
theorem w889041 (i : τ) : w488775 1 (X i : MvPolynomial τ (MvPolynomial ι k)) := fun α => by
  classical
  rw [X, coeff_monomial]
  split_ifs <;> simp
theorem w267958 {d e : ℕ} {P Q : MvPolynomial τ (MvPolynomial ι k)} (p : w488775 d P) (q : w488775 e Q) : w488775 (d + e) (P * Q) := fun α => by
  classical
  rw [coeff_mul]
  exact totalDegree_finsetSum_le fun a _ => (totalDegree_mul _ _).trans (add_le_add (p _) (q _))
theorem w664508 {f : ν → MvPolynomial τ (MvPolynomial ι k)} (h : ∀ i, w488775 1 (f i)) (N : MvPolynomial ν k) : w488775 N.totalDegree (aeval f N) := by
  have w857491 : ∀ i m, w488775 m (f i ^ m) := fun i m => by
    induction m with
    | zero => exact w130411 (c := 1) (by simp)
    | succ m ih => exact pow_succ (f i) m ▸ w267958 ih (h i)
  have pr : ∀ (d : ν → ℕ) (T : Finset ν), w488775 (∑ i ∈ T, d i) (∏ i ∈ T, f i ^ d i) := fun d T => by
    induction T using Finset.cons_induction with
    | empty => exact w130411 (c := 1) (by simp)
    | cons a T ha ih =>
      rw [Finset.sum_cons, Finset.prod_cons]
      exact w267958 (w857491 _ _) ih
  intro α
  rw [aeval_def, eval₂_eq, coeff_sum]
  refine totalDegree_finsetSum_le fun d hd => ?_
  have := w267958 (w130411 (τ := τ) (c := C (N.coeff d)) (totalDegree_C _).le) (pr d d.support) α
  rw [zero_add] at this
  exact this.trans (le_totalDegree hd)

theorem v842903 {α : Type} [Zero α] {S : Set α} {B : ℕ} (h : S.encard ≤ B) : ∃ b : Fin B → α, S ⊆ range b := by
  have := (finite_of_encard_le_coe h).fintype
  obtain ⟨e⟩ : Nonempty (S ↪ Fin B) := Function.Embedding.nonempty_of_card_le (by
    rw [← coe_fintypeCard] at h
    rw [Fintype.card_fin]
    exact_mod_cast h)
  exact ⟨Function.extend e Subtype.val 0, fun a ha => ⟨e ⟨a, ha⟩, e.injective.extend_apply _ _ _⟩⟩

theorem w395860 [Fintype ν] {x : ν → K} {s : ℕ} {u : K} (h : u ∈ Submodule.span k (range x) ^ s) :
    ∃ c : (Fin s → ν) → k, ∑ w, c w • ∏ a, x (w a) = u := by
  rw [Submodule.span_pow] at h
  refine (Submodule.mem_span_range_iff_exists_fun k).1 (Submodule.span_mono (fun a ha => ?_) h)
  obtain ⟨f, rfl⟩ := Set.mem_pow.1 ha
  choose w hw using fun i => (f i).2
  exact ⟨w, by simp [List.prod_ofFn, hw]⟩

theorem w838356 {M : Type} [AddCommGroup M] [Module k M] [Fintype ν] [Fintype ι] (e : ν ↪ ι) (μ : ν → M) (t : ι → k) :
    ∑ j, t j • Function.extend e μ 0 j = ∑ j, (t ∘ e) j • μ j :=
  (Fintype.sum_of_injective e e.injective _ _ (fun i hi => by rw [Function.extend_apply' _ _ _ hi, Pi.zero_apply, smul_zero])
    fun i => by rw [e.injective.extend_apply]; rfl).symm

theorem w994687 [Fintype ν] [Fintype ι] (z : ν → K) (c : ι → ν → k) :
    ∑ j : ν × ι, c j.2 j.1 • (C (z j.1) * X j.2 : MvPolynomial ι K) = ∑ l, C (∑ w, c l w • z w) * X l := by
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun w _ => by rw [C_mul', C_mul', smul_assoc]

theorem w260733 [Fintype ι] (u : ι → K) (l : ι) : (∑ l, C (u l) * X l : MvPolynomial ι K).coeff (Finsupp.single l 1) = u l := by
  classical
  rw [coeff_sum, Finset.sum_eq_single l (fun a _ h => ?_) (by simp)]
  · simp
  · rw [coeff_C_mul, X, coeff_monomial, if_neg, mul_zero]
    exact fun e => h (Finsupp.single_left_injective one_ne_zero e)

end w537204

open MvPolynomial IntermediateField Set
open w803620 (ht)
open w955610 (w874281)
variable {k K ι τ : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] {O : ValuationSubring K}

theorem w014922 {F : MvPolynomial τ K} {γ : O.ValueGroup} (h : ∀ α, O.valuation (F.coeff α) ≤ γ) : w902116 O F ≤ γ := Finset.sup_le fun α _ => h α
theorem w301545 (F : MvPolynomial τ K) (α : τ →₀ ℕ) : O.valuation (F.coeff α) ≤ w902116 O F := by
  by_cases m : α ∈ F.support
  · exact Finset.le_sup (f := fun α => O.valuation (F.coeff α)) m
  · rw [notMem_support_iff.1 m, map_zero]
    exact bot_le
theorem w840270 (a : K) (β α : τ →₀ ℕ) : O.valuation ((C a * monomial β 1 : MvPolynomial τ K).coeff α) ≤ O.valuation a := by
  classical
  rw [coeff_C_mul, coeff_monomial]
  split_ifs <;> simp
theorem w747744 (u : ι → K) : w902116 O (∑ l, C (u l) * X l : MvPolynomial ι K) = w874281 O u := by
  refine le_antisymm (w014922 fun α => ?_) (Finset.sup_le fun l _ => w260733 u l ▸ w301545 _ _)
  rw [coeff_sum]
  exact O.valuation.map_sum_le fun l _ => (w840270 _ _ _).trans (w803620.w975473 O u l)
theorem w397573 (g : w258468.w485410) (F : MvPolynomial τ K) (J : ℕ) : w902116 O (F ^ J) = w902116 O F ^ J := by
  induction J with
  | zero =>
    rw [pow_zero, pow_zero]
    refine le_antisymm (w014922 fun α => ?_) ?_
    · simpa using w840270 (O := O) 1 0 α
    · simpa using w301545 (O := O) (1 : MvPolynomial τ K) 0
  | succ J ih => rw [pow_succ, pow_succ, g, ih]

variable (k) in
def w287700 (y : ι → K) (F G : MvPolynomial τ K) : Prop := ∃ g, ∀ J, Le k y g (F ^ J) (G ^ J)
theorem w287700.v419109 (y : ι → K) (F : MvPolynomial τ K) : w287700 k y F F := ⟨0, fun _ => ⟨1, one_ne_zero, fun _ _ => by simp⟩⟩
theorem w287700.trans {y : ι → K} {F G H : MvPolynomial τ K} (a : w287700 k y F G) (b : w287700 k y G H) : w287700 k y F H := by
  obtain ⟨g, a⟩ := a
  obtain ⟨g', b⟩ := b
  refine ⟨g' + g, fun J => ?_⟩
  obtain ⟨φ, w425015, a⟩ := a J
  obtain ⟨ψ, w155750, b⟩ := b J
  refine ⟨ψ * φ, mul_ne_zero w155750 w425015, fun O o => ?_⟩
  rw [map_mul, mul_assoc, pow_add, ← mul_assoc (w902116 O _)]
  exact (mul_le_mul' le_rfl (a O o)).trans ((mul_assoc _ _ _).ge.trans (mul_le_mul' (b O o) le_rfl))
theorem w020520 {X : Set (τ → k)} {x x' : τ → k} (h : w528174 X x x') : w528174 X x' x := by
  obtain ⟨E, _, _, c, α, v, v', a, b, d⟩ := h
  exact ⟨E, _, _, c, α, v', v, b, a, d⟩

theorem w000942 {M n s : ℕ} {x : Fin M → K} {y : Fin n → K} (tb : IsTranscendenceBasis k y) (top : adjoin k (range x) = ⊤)
    (w660904 : ∀ i, y i ∈ w803620.v657442 k x) (hn : n ≤ M) (rel : v667774 k s x) : Module.finrank (adjoin k (range y)) K ≤ s ^ M := by
  obtain ⟨y', rfl⟩ : ∃ y' : Fin n → K, y' = y := ⟨y, rfl⟩
  have m : ∀ i, y' i ∈ adjoin k (range y') := fun i => subset_adjoin k _ ⟨i, rfl⟩
  generalize adjoin k (range y') = F at m
  refine (w763338 top F fun l => ?_).trans_eq (by rw [Fintype.card_fin])
  obtain ⟨A, w160042, w691908, w195340⟩ := rel (n + 1) (by rw [Fintype.card_fin]; omega) (Fin.cons (x l) y')
    (Fin.cases (Submodule.subset_span ⟨l, rfl⟩) w660904) (v616128 tb _)
  have e : algebraMap F K ∘ (fun i => (⟨y' i, m i⟩ : F)) = y' := rfl
  have w465623 : AlgebraicIndependent k fun i => (⟨y' i, m i⟩ : F) := AlgebraicIndependent.of_comp F.val tb.1
  exact (w981806 w465623 w160042 (by rw [e]; exact w195340)).trans w691908

theorem v477196 {ν : Type} [Fintype ν] {x : ν → K} {s : ℕ} {u : ι → K} (h : ∀ l, u l ∈ w803620.v657442 k x ^ s) : ∃ t : (Fin s → ν) × ι → k,
    ∑ j, t j • (fun j : (Fin s → ν) × ι => (C (∏ a, x (j.1 a)) * X j.2 : MvPolynomial ι K)) j = ∑ l, C (u l) * X l := by
  choose c hc using fun l => w395860 (h l)
  exact ⟨fun j => c j.2 j.1, (w994687 (fun w : Fin s → ν => ∏ a, x (w a)) c).trans (by simp only [hc])⟩

theorem w159714 {u : ι → K} (h : u ≠ 0) : (∑ l, C (u l) * X l : MvPolynomial ι K) ≠ 0 := fun z =>
  h (_root_.funext fun l => by rw [← w260733 u l, z]; rfl)

section
variable {ν : Type} {y : ι → K} (w465623 : AlgebraicIndependent k (algebraMap K (AlgebraicClosure K) ∘ y)) {N : MvPolynomial (τ ⊕ ι ⊕ ν) k}
include w465623
omit [Fintype ι] in
theorem v418731 {t : ν → k} {F : MvPolynomial τ K} (hN : v558972 k y F = w445233 (algebraMap K _ ∘ y) (w582664 t N)) {δ : ℕ} (dg : v593690 k y δ F) :
    ∃ δ' ≤ N.totalDegree, ∃ c ≠ (0 : MvPolynomial ι k), ∃ P : MvPolynomial τ (MvPolynomial ι k), w841992 δ' P ∧ w582664 t N = C c * P := by
  have w314287 : w582664 t N ≠ 0 := fun z => by
    obtain ⟨a, a0, P, pr, q⟩ := dg
    rw [hN, z, w445233, map_zero, eq_comm, mul_eq_zero, C_eq_zero, w445233, map_eq_zero_iff _ (map_injective _ w465623)] at q
    exact not_isUnit_zero (pr.1 0 fun α => by simp [q.resolve_left a0])
  obtain ⟨a, a0, P, pr, q⟩ := v227084 w314287
  refine ⟨_, Finset.sup_le fun α hα => ?_, a, a0, P, ⟨pr, rfl⟩, q⟩
  have : w488775 N.totalDegree (w582664 t N) := w664508 (by
    rintro (l | l | l)
    · exact w889041 l
    · exact w130411 (totalDegree_X l).le
    · exact w130411 ((totalDegree_C _).trans_le zero_le_one)) N
  have := this α
  rw [q, coeff_C_mul] at this
  exact (totalDegree_le_of_dvd_of_isDomain (dvd_mul_left _ _) (mul_ne_zero a0 (mem_support_iff.1 hα))).trans this

theorem v796793 [Fintype ν] {ν' : Type} [Fintype ν'] {μ : ν → MvPolynomial τ K} (hN : ∀ t, v558972 k y (∑ j, t j • μ j) = w445233 (algebraMap K _ ∘ y) (w582664 t N))
    {e : ν ↪ ν'} {X : Set (ν' → k)} {δ : ℕ}
    (im : (· ∘ e) '' X ≤ {t | ∃ c ≠ (0 : MvPolynomial ι k), ∃ P : MvPolynomial τ (MvPolynomial ι k), w841992 δ P ∧ w582664 t N = C c * P})
    (w727134 : ∀ x x', (∀ t ∈ X, v593690 k y δ (∑ j, t j • Function.extend e μ 0 j)) → w528174 X x x' →
      w287700 k y (∑ j, x' j • Function.extend e μ 0 j) (∑ j, x j • Function.extend e μ 0 j)) {z z' : ν' → k} (h : z = z' ∨ w528174 X z z') :
    w287700 k y (∑ j, (z ∘ e) j • μ j) (∑ j, (z' ∘ e) j • μ j) ∧ w287700 k y (∑ j, (z' ∘ e) j • μ j) (∑ j, (z ∘ e) j • μ j) := by
  rcases h with rfl | h
  · exact ⟨w287700.v419109 _ _, w287700.v419109 _ _⟩
  have dg : ∀ t ∈ X, v593690 k y δ (∑ j, t j • Function.extend e μ 0 j) := fun t ht => by
    obtain ⟨c, c0, P, pr, q⟩ := im ⟨t, ht, rfl⟩
    refine ⟨aeval (algebraMap K _ ∘ y) c, (map_ne_zero_iff _ w465623).2 c0, P, pr, ?_⟩
    rw [w838356 e μ t, hN, show w582664 (t ∘ e) N = C c * P from q, w445233, map_mul, map_C]
    rfl
  rw [← w838356 e μ z, ← w838356 e μ z']
  exact ⟨w727134 _ _ dg (w020520 h), w727134 _ _ dg h⟩
end

theorem v042171 (w500014 : w258468.w485410) (w879383 : w258468.w412568) (w292559 : w341306.w618655.w087046) : w258468.w125331 := by
  rintro w853816 w432474 ⟨c₁, k₁, w844389⟩ ⟨c₂, k₂, con⟩ w727134 lie
  obtain ⟨f, kf, hf⟩ : ∃ f : ℕ → ℕ, Computable f ∧ ∀ s, f s = s + s + (s + 2) * s ^ s :=
    ⟨_, ((w292559 _ _).2 ((w292559 _ _).2 Computable.id Computable.id).1 ((w292559 _ _).2 ((w292559 _ _).2 Computable.id (Computable.const 2)).1
      ((w292559 _ _).2 Computable.id Computable.id).2.2.1).2.1).1, fun _ => rfl⟩
  have a1 : Computable fun s => f s + 1 := ((w292559 f fun _ => 1).2 kf (Computable.const 1)).1
  have a2 : Computable fun s => c₂ (c₁ (f s)) := k₂.comp (k₁.comp kf)
  have a3 := ((w292559 _ _).2 a1 a2).2.1
  have w560602 := ((w292559 _ _).2 a3 (Computable.const 1)).1
  refine ⟨fun s => (f s + 1) * c₂ (c₁ (f s)) + 1, w560602, ?_⟩
  intro s k K _ _ _ _ fg σ _ _ ac M hM x x1 top rel U hU
  obtain ⟨n, hn, y, w465623, w660904, hh, int⟩ := w853816 k K (Fin M) x
  have tb := v469795 w465623 top int
  rw [Fintype.card_fin] at hn
  rcases isEmpty_or_nonempty (Fin n) with em | ne
  · refine ⟨0, Fin.last _, Fin.last_pos, 0, fun J => ⟨1, one_ne_zero, fun O b p => ?_⟩⟩
    obtain ⟨-, -, u, i, d, -⟩ := p
    exact ((d.1.isEmpty_iff_isAlgebraic.2 (tb.isEmpty_iff_isAlgebraic.1 em)).false i).elim
  have s0 : 0 < s := (Fin.pos_iff_nonempty.2 ne).trans_le (hn.trans hM)
  have fr := (w000942 tb top w660904 hn rel).trans (Nat.pow_le_pow_right s0 hM)
  obtain ⟨μ, hμ⟩ : ∃ μ : (Fin s → Fin M) × Fin s → MvPolynomial (Fin s) K, μ = fun j => C (∏ a, x (j.1 a)) * X j.2 := ⟨_, rfl⟩
  obtain ⟨N, w982008, hN⟩ := w432474 k K fg (Fin n) ac ne (Fin s) y tb _ μ s fun j => by
    rw [hμ]
    refine ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X]), fun O o => w014922 fun α => (w840270 _ _ _).trans ?_⟩
    rw [map_prod, ← hh O o]
    exact (Finset.prod_le_pow_card _ _ _ fun a _ => w803620.w647261 x O _).trans_eq (by simp)
  replace w982008 : N.totalDegree ≤ f s := w982008.trans ((Nat.mul_le_mul_left _ fr).trans (hf s ▸ Nat.le_add_left _ _))
  have cd : Fintype.card (Fin s) + Fintype.card (Fin n) + Fintype.card ((Fin s → Fin M) × Fin s) ≤ f s := by
    have := Nat.pow_le_pow_left hM s
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_fun, hf]
    nlinarith
  choose m hm X e cut im using w844389 (f s) k _ _ _ N cd w982008
  choose S Sc hS using fun δ => con (c₁ (f s)) k (m δ) (hm δ) (X δ) (cut δ)
  choose b hb using fun δ => v842903 (Sc δ)
  have w760190 : AlgebraicIndependent k (algebraMap K (AlgebraicClosure K) ∘ y) :=
    w465623.map' (f := IsScalarTower.toAlgHom k K (AlgebraicClosure K)) (algebraMap K _).injective
  have key : ∀ i, ∃ p : Fin (f s + 1) × Fin (c₂ (c₁ (f s))), w287700 k y (∑ l, C (U i l) * MvPolynomial.X l) (∑ j, (b p.1 p.2 ∘ e p.1) j • μ j) ∧
      w287700 k y (∑ j, (b p.1 p.2 ∘ e p.1) j • μ j) (∑ l, C (U i l) * MvPolynomial.X l) := fun i => by
    obtain ⟨t, w772004⟩ := v477196 (hU i).2
    rw [← hμ] at w772004
    obtain ⟨δ, dg⟩ := (w879383 k K fg _ ac ne _ y tb _).2.1 (w159714 (hU i).1)
    rw [← w772004] at dg ⊢
    obtain ⟨δ', le, h⟩ := v418731 w760190 (hN t) dg
    obtain ⟨z, hz, rfl⟩ := (im δ').ge h
    obtain ⟨z', hz', l⟩ := hS _ z hz
    obtain ⟨r, rfl⟩ := hb _ hz'
    exact ⟨(⟨δ', Nat.lt_succ_of_le (le.trans w982008)⟩, r), v796793 w760190 hN (im δ').le
      (fun x x' => w727134 k K fg _ ac ne _ y tb _ _ _ δ' x x') l⟩
  choose p hp using key
  obtain ⟨i, j, w842588, e⟩ : ∃ i j, i < j ∧ p i = p j := by
    obtain ⟨i, j, w842588, e⟩ := Fintype.exists_ne_map_eq_of_card_lt p (by simp only [Fintype.card_prod, Fintype.card_fin]; omega)
    exact w842588.lt_or_gt.elim (⟨i, j, ·, e⟩) (⟨j, i, ·, e.symm⟩)
  obtain ⟨g, hg⟩ := (hp j).1.trans (e ▸ (hp i).2)
  refine ⟨i, j, w842588, g, fun J => ?_⟩
  obtain ⟨φ, w425015, h⟩ := hg J
  refine ⟨φ, w425015, fun O b pd => ?_⟩
  have w280421 := lie k K fg σ _ _ x y x1 tb hh O b pd
  have := h O w280421
  rwa [w397573 w500014, w397573 w500014, w747744, w747744, ← hh O w280421.1] at this

end w258468.w372792
