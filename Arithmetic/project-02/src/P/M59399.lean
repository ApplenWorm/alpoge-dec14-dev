import P.M94421

namespace w439130.v240138.w478512
open w285463 w285463.v861911 NumberField Height Module IntermediateField
namespace w780388
variable {K M : Type} [Field K] [Field M] {n₁ n₂ n₃ n₄ k k' : ℕ} {a : Fin n₁ → M} {b : Fin n₂ → M} {a' : Fin n₃ → M}
  {b' : Fin n₄ → M} {l : M}

theorem v478784 (τ : M →+* K) {s : Set K} (ha : a ≠ 0) (hb' : b' ≠ 0) (hl : l ≠ 0)
    (h : Le s k k' (τ l) (τ ∘ a) (τ ∘ b) (τ ∘ a') (τ ∘ b')) : Le (τ ⁻¹' s) k k' l a b a' b' := by
  obtain ⟨j, i', H⟩ := h
  simp only [Function.comp_apply, ← map_pow, ← map_mul] at H
  have ne : b j ^ k' * a' i' ^ k ≠ 0 := fun z => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
    obtain ⟨j', hj⟩ := Function.ne_iff.1 hb'
    obtain ⟨G, -, e⟩ := H i j'
    rw [z, map_zero, mul_zero, map_eq_zero] at e
    exact mul_ne_zero hl (mul_ne_zero (pow_ne_zero _ hi) (pow_ne_zero _ hj)) e
  refine ⟨j, i', fun i j' => ⟨_, ?_, (div_mul_cancel₀ _ ne).symm⟩⟩
  obtain ⟨G, m, e⟩ := H i j'
  rwa [Set.mem_preimage, map_div₀, e, mul_div_cancel_right₀ _ ((map_ne_zero τ).2 ne)]

def ring [NumberField M] (v : FinitePlace M) : ValuationSubring M where
  carrier := {x | v x ≤ 1}
  mul_mem' := fun {x y} h h' => by
    rw [Set.mem_ofPred_eq, map_mul]; exact (mul_le_of_le_one_left (apply_nonneg v y) h).trans h'
  one_mem' := (map_one v).le
  add_mem' := fun {x y} h h' => (v.add_le x y).trans (max_le h h')
  zero_mem' := (map_zero v).trans_le zero_le_one
  neg_mem' := fun {x} h => (map_neg_eq_map v x).trans_le h
  mem_or_inv_mem' := fun x => (le_total (v x) 1).imp id fun h => (map_inv₀ v x).trans_le (inv_le_one_of_one_le₀ h)

theorem v973109 (τ : M →+* K) (W : ValuationSubring M) : ∃ A : ValuationSubring K, ∀ x, τ x ∈ A → x ∈ W := by
  obtain ⟨A, h, loc⟩ := IsLocalRing.exists_factor_valuationRing (τ.comp W.subtype)
  refine ⟨A, fun x m => (W.mem_or_inv_mem x).elim id fun i => ?_⟩
  by_cases x0 : x = 0
  · exact x0 ▸ W.zero_mem
  have u : IsUnit (⟨x⁻¹, i⟩ : W) := loc.1 _ (.of_mul_eq_one ⟨τ x, m⟩ (Subtype.ext (by
    change τ x⁻¹ * τ x = 1
    rw [← map_mul, inv_mul_cancel₀ x0, map_one])))
  have := (W.valuation_eq_one_iff _).1 u
  rw [map_inv₀, inv_eq_one] at this
  exact (W.valuation_le_one_iff _).1 this.le

theorem w214483 [CharZero K] [Algebra.IsAlgebraic ℚ K] [NumberField M] (τ : M →+* K) (φ : M →+* ℂ) :
    ∃ χ : K →+* ℂ, ∀ x, χ (τ x) = φ x := by
  let _ := τ.toAlgebra
  let _ := φ.toAlgebra
  have : Algebra.IsAlgebraic M K := Algebra.IsAlgebraic.tower_top (K := ℚ) M
  let χ : K →ₐ[M] ℂ := IsAlgClosed.lift
  exact ⟨χ, χ.commutes⟩

def w668941 {n n' : ℕ} (k k' : ℕ) (x : Fin n → M) (y : Fin n' → M) : Fin (n * n') → M :=
  (fun p : Fin n × Fin n' => (x ^ k) p.1 * (y ^ k') p.2) ∘ finProdFinEquiv.symm

theorem w306083 {n : ℕ} {x : Fin n → M} (h : x ≠ 0) (k : ℕ) : x ^ k ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact Function.ne_iff.2 ⟨i, pow_ne_zero k hi⟩

theorem w644206 (ha : a ≠ 0) (hb : b ≠ 0) : w668941 k k' a b ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hb
  refine Function.ne_iff.2 ⟨finProdFinEquiv (i, j), ?_⟩
  simp only [w668941, Function.comp_apply, Equiv.symm_apply_apply]
  exact mul_ne_zero (pow_ne_zero k hi) (pow_ne_zero k' hj)

theorem w606056 [NumberField M] (ha : a ≠ 0) (hb : b ≠ 0) :
    logHeight (w668941 k k' a b) = k * logHeight a + k' * logHeight b := by
  rw [w668941, logHeight_comp_equiv, logHeight_fun_mul_eq (w306083 ha k) (w306083 hb k'), logHeight_pow, logHeight_pow]

theorem w599750 {s t : Set M} (st : s ⊆ t) (h : Le s k k' l a b a' b') : ∃ j, ∀ i, ∃ G ∈ t,
    l * w668941 k' k a b' i ^ 1 = G * w668941 k' k b a' j ^ 1 * 1 ^ 0 := by
  obtain ⟨j, i', H⟩ := h
  refine ⟨finProdFinEquiv (j, i'), fun p => ?_⟩
  obtain ⟨⟨i, j'⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨G, m, e⟩ := H i j'
  refine ⟨G, st m, ?_⟩
  simp only [w668941, Function.comp_apply, Equiv.symm_apply_apply, pow_one, pow_zero, mul_one]
  exact e

theorem v537254 [CharZero K] [Algebra.IsAlgebraic ℚ K] [NumberField M] (τ : M →+* K) (N : ℕ+) (ha : a ≠ 0) (hb : b ≠ 0)
    (ha' : a' ≠ 0) (hb' : b' ≠ 0) (hl : l ≠ 0)
    (h : ∀ β, w862952 β → Le (β N) k k' (τ l) (τ ∘ a) (τ ∘ b) (τ ∘ a') (τ ∘ b')) :
    k' * (logHeight a - logHeight b) ≤ k * (logHeight a' - logHeight b') + 2 * finrank ℚ M * Real.log (N : ℕ) := by
  have := w519636.w750394 M _ _ 1 0 N (w668941 k' k a b') (w668941 k' k b a') l (fun _ => 1) (fun _ => 1) one_pos N.pos
    (w644206 ha hb') (w644206 hb ha') hl Set.finite_range_const (fun v => ⟨one_ne_zero, ?_⟩) fun v => ⟨one_ne_zero, ?_⟩
  · rw [w606056 ha hb', w606056 hb ha'] at this
    simp only [Nat.cast_one, Nat.cast_zero, zero_mul] at this
    linarith
  · obtain ⟨χ, e⟩ := w214483 τ v.embedding
    refine w599750 (t := {G | v G ≤ (N : ℕ)}) (fun x m => ?_)
      (v478784 τ ha hb' hl (h _ ((w519636.w848558 K).2.1 χ)))
    rwa [Set.mem_preimage, Set.mem_ofPred_eq, e, InfinitePlace.norm_embedding_eq] at m
  · obtain ⟨A, e⟩ := v973109 τ (ring v)
    refine w599750 (t := {G | v ((N : ℕ) * G) ≤ 1}) (fun x m => e _ ?_)
      (v478784 τ ha hb' hl (h _ ((w519636.w848558 K).1 A)))
    rwa [map_mul, map_natCast]

theorem v666667 {E : Type} [Field E] [NumberField E] [NumberField M] (ι : E →+* M) {n : ℕ} (x : Fin n → E) :
    logHeight (ι ∘ x) = finrank ℚ M * (logHeight x / finrank ℚ E) := by
  let _ := ι.toAlgebra
  have p : (finrank ℚ E : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  refine (w519636.w446511 E M _ x).trans ?_
  rw [← finrank_mul_finrank ℚ E M, Nat.cast_mul]
  field_simp

theorem w728641 {E : Type} [Field E] (ι : E →+* M) {n : ℕ} {x : Fin n → E} (h : x ≠ 0) : ι ∘ x ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact Function.ne_iff.2 ⟨i, (map_ne_zero ι).2 hi⟩

theorem v927822 [CharZero K] [Algebra.IsAlgebraic ℚ K] {E E' : Type} [Field E] [NumberField E] [Field E']
    [NumberField E'] (σ : E →+* K) (σ' : E' →+* K) (l : K) : ∃ M : IntermediateField ℚ K, NumberField M ∧
      (∀ x, σ x ∈ M) ∧ (∀ x, σ' x ∈ M) ∧ l ∈ M := by
  have : FiniteDimensional ℚ σ.toRatAlgHom.fieldRange := σ.toRatAlgHom.toLinearMap.finiteDimensional_range
  have : FiniteDimensional ℚ σ'.toRatAlgHom.fieldRange := σ'.toRatAlgHom.toLinearMap.finiteDimensional_range
  have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ) l)
  refine ⟨σ.toRatAlgHom.fieldRange ⊔ σ'.toRatAlgHom.fieldRange ⊔ ℚ⟮l⟯, .of_module_finite ℚ _, fun x => ?_,
    fun x => ?_, le_sup_right (a := _ ⊔ _) (b := ℚ⟮l⟯) (mem_adjoin_simple_self ℚ l)⟩
  · exact (le_sup_left.trans le_sup_left : σ.toRatAlgHom.fieldRange ≤ _) ⟨x, rfl⟩
  · exact (le_sup_right.trans le_sup_left : σ'.toRatAlgHom.fieldRange ≤ _) ⟨x, rfl⟩

end w780388
open w780388

theorem w963095 (_h : w440375) : w075803 := by
  intro k k' N hk hk'
  refine ⟨2 * Real.log (N : ℕ) / (k * k'), ?_⟩
  intro K E E' _ _ _ _ _ _ _ σ σ' n₁ n₂ n₃ n₄ a b a' b' l ha hb ha' hb' hl H
  obtain ⟨M, _, m, m', w222759⟩ := v927822 σ σ' l
  have := v537254 (k := k) (k' := k') (algebraMap M K) N (w728641 (σ.codRestrict M m) ha) (w728641 (σ.codRestrict M m) hb)
    (w728641 (σ'.codRestrict M m') ha') (w728641 (σ'.codRestrict M m') hb') (l := (⟨l, w222759⟩ : M))
    (fun z => hl (congrArg Subtype.val z)) (by exact H)
  simp only [w780388.v666667] at this
  have p : (0 : ℝ) < finrank ℚ M := Nat.cast_pos.2 finrank_pos
  have q : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have q' : (0 : ℝ) < k' := Nat.cast_pos.2 hk'
  refine le_of_mul_le_mul_left ?_ (mul_pos p (mul_pos q q'))
  convert this using 1 <;> field_simp

end w439130.v240138.w478512
