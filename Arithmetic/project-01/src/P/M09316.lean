import Mathlib

set_option autoImplicit false
namespace w803620.w075184
open MvPowerSeries Finsupp
variable {σ σ' K L : Type} [Field K] [Field L] {ω : σ → ℕ} {s s' : MvPowerSeries σ K} {γ γ' : σ →₀ ℕ}

theorem v777704 {P : (σ →₀ ℕ) → Prop} (h : ∀ α i, P α → P (α + single i 1)) (δ : σ →₀ ℕ) : ∀ α, P α → P (α + δ) := by
  induction δ using Finsupp.induction_linear with
  | zero => exact fun α p => by rwa [add_zero]
  | add f g p q => exact fun α r => by rw [← add_assoc]; exact q _ (p α r)
  | single i n =>
    induction n with
    | zero => exact fun α p => by rwa [single_zero, add_zero]
    | succ n ih => exact fun α p => by rw [single_add, ← add_assoc]; exact h _ i (ih α p)

def w449706 (ω : σ → ℕ) (s : MvPowerSeries σ K) (γ : σ →₀ ℕ) : Prop := coeff γ s ≠ 0 ∧ ∀ γ' ≠ γ, coeff γ' s ≠ 0 → weight ω γ < weight ω γ'
theorem w449706.le (h : w449706 ω s γ) (n : coeff γ' s ≠ 0) : weight ω γ ≤ weight ω γ' := (eq_or_ne γ' γ).elim (fun e => (congrArg _ e).ge) fun e => (h.2 _ e n).le
theorem w897811 {c : K} (n : c ≠ 0) : w449706 ω (C c) 0 := by
  classical
  exact ⟨(coeff_zero_C c).trans_ne n, fun _ e z => (z ((coeff_C _ _).trans (if_neg e))).elim⟩
theorem w449706.mul (h : w449706 ω s γ) (h' : w449706 ω s' γ') : w449706 ω (s * s') (γ + γ') := by
  classical
  have k : ∀ p : (σ →₀ ℕ) × (σ →₀ ℕ), p ≠ (γ, γ') → coeff p.1 s * coeff p.2 s' ≠ 0 → weight ω (γ + γ') < weight ω (p.1 + p.2) := fun p e n => by
    rw [map_add, map_add]
    by_cases a : p.1 = γ
    · exact add_lt_add_of_le_of_lt (h.le (left_ne_zero_of_mul n)) (h'.2 _ (fun b => e (Prod.ext a b)) (right_ne_zero_of_mul n))
    · exact add_lt_add_of_lt_of_le (h.2 _ a (left_ne_zero_of_mul n)) (h'.le (right_ne_zero_of_mul n))
  refine ⟨?_, fun δ e n => ?_⟩
  · rw [coeff_mul, Finset.sum_eq_single_of_mem (γ, γ') (Finset.HasAntidiagonal.mem_antidiagonal.2 rfl) fun p m e => by_contra fun n =>
      (k p e n).ne' (congrArg _ (Finset.HasAntidiagonal.mem_antidiagonal.1 m))]
    exact mul_ne_zero h.1 h'.1
  · rw [coeff_mul] at n
    obtain ⟨p, m, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
    obtain rfl := Finset.HasAntidiagonal.mem_antidiagonal.1 m
    exact k p (fun q => e (by rw [q])) z
theorem w449706.w107538 [CharZero K] {i : σ} (h : w449706 ω s (γ + single i 1)) (d : ∀ α, coeff α s' = (α i + 1) * coeff (α + single i 1) s) : w449706 ω s' γ :=
  ⟨(d γ).trans_ne (mul_ne_zero (Nat.cast_add_one_ne_zero _) h.1), fun δ e n => by
    have := h.2 _ (fun q => e (add_right_cancel q)) (right_ne_zero_of_mul ((d δ).symm.trans_ne n))
    rwa [map_add, map_add, add_lt_add_iff_right] at this⟩
theorem low [CharZero K] {S : Set (MvPowerSeries σ K)} (d : ∀ s ∈ S, ∀ i, ∃ s' ∈ S, ∀ α, coeff α s' = (α i + 1) * coeff (α + single i 1) s) (l : γ ≤ γ') :
    (∃ s ∈ S, w449706 ω s γ') → ∃ s ∈ S, w449706 ω s γ := by
  obtain ⟨δ, rfl⟩ := exists_add_of_le l
  exact v777704 (P := fun α => (∃ s ∈ S, w449706 ω s α) → ∃ s ∈ S, w449706 ω s γ) (fun α i p ⟨s, m, h⟩ => p ((d s m i).imp fun _ q => ⟨q.1, h.w107538 q.2⟩)) δ γ id
theorem w449706.v602423 (h : w449706 ω s γ) (e : σ ↪ σ') {ω' : σ' → ℕ} {M : ℕ} {t : MvPowerSeries σ' K} (M0 : 0 < M) (w : ∀ i, ω' (e i) = M * ω i) (c : ∀ α, coeff (embDomain e α) t = coeff α s)
    (o : ∀ (β : σ' →₀ ℕ) a, a ∉ Set.range e → β a ≠ 0 → coeff β t ≠ 0 → M * weight ω γ < ω' a) : w449706 ω' t (embDomain e γ) := by
  have k : ∀ α : σ →₀ ℕ, weight ω' (embDomain e α) = M * weight ω α := fun α => by
    rw [weight_apply ω' (embDomain e α), weight_apply ω α, sum_embDomain, mul_sum]
    exact sum_congr fun i _ => by rw [w, smul_eq_mul, smul_eq_mul, mul_left_comm]
  refine ⟨(c γ).trans_ne h.1, fun β n z => ?_⟩
  by_cases r : (β.support : Set σ') ⊆ Set.range e
  · rw [← embDomain_comapDomain r] at n z ⊢
    rw [k, k]
    exact Nat.mul_lt_mul_of_pos_left (h.2 _ (fun q => n (congrArg _ q)) ((c _).symm.trans_ne z)) M0
  · obtain ⟨a, p, q⟩ := Set.not_subset.1 r
    exact (k γ).trans_lt ((o β a q (mem_support_iff.1 p) z).trans_le (le_weight_of_ne_zero' ω' (mem_support_iff.1 p)))
theorem v387518 [CharZero L] (e : σ ↪ σ') (φ : K →+* L) {τ : K → MvPowerSeries σ K} {τ' : L → MvPowerSeries σ' L} {D : σ → K → K} {D' : σ' → L → L} (c : ∀ f, constantCoeff (τ f) = f)
    (c' : ∀ f, constantCoeff (τ' f) = f) (d : ∀ f i α, coeff α (τ (D i f)) = (α i + 1) * coeff (α + single i 1) (τ f))
    (d' : ∀ f i α, coeff α (τ' (D' i f)) = (α i + 1) * coeff (α + single i 1) (τ' f)) (h : ∀ i f, D' (e i) (φ f) = φ (D i f)) (α : σ →₀ ℕ) :
    ∀ f, coeff (embDomain e α) (τ' (φ f)) = φ (coeff α (τ f)) := by
  rw [← zero_add α]
  refine v777704 (P := fun α => ∀ f, coeff (embDomain e α) (τ' (φ f)) = φ (coeff α (τ f))) (fun α i p f => mul_left_cancel₀ (Nat.cast_add_one_ne_zero (R := L) (α i)) ?_) α 0 fun f => ?_
  · have := d' (φ f) (e i) (embDomain e α)
    rw [h, p, d, embDomain_apply_self, map_mul, map_add, map_natCast, map_one] at this
    rw [embDomain_add, embDomain_single, this]
  · rw [embDomain_zero, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, c, c']
theorem w684590 [CharZero K] {i : σ} (d : ∀ α, coeff α (0 : MvPowerSeries σ K) = (α i + 1) * coeff (α + single i 1) s) (n : γ i ≠ 0) : coeff γ s = 0 := by
  obtain ⟨δ, rfl⟩ := exists_add_of_le (single_le_iff.2 (Nat.one_le_iff_ne_zero.2 n))
  rw [add_comm]
  exact (mul_eq_zero_iff_left (Nat.cast_add_one_ne_zero (δ i))).1 ((d δ).symm.trans (map_zero _))
theorem w833574 {k : Type} [Field k] [CharZero k] [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L] {t : σ → K} (b : IsTranscendenceBasis k t) (D : Derivation k K K)
    (D' : Derivation k L L) (h : ∀ i, D' (algebraMap K L (t i)) = algebraMap K L (D (t i))) (c : K) : D' (algebraMap K L c) = algebraMap K L (D c) := by
  obtain ⟨δ, q⟩ : ∃ δ : Derivation k K L, ∀ x, δ x = D' (algebraMap K L x) - algebraMap K L (D x) := ⟨D'.compAlgebraMap K - (Algebra.linearMap K L).compDer D, fun _ => rfl⟩
  have a : ∀ x ∈ IntermediateField.adjoin k (Set.range t), δ x = 0 := fun x m => by
    induction m using IntermediateField.adjoin_induction with
    | mem x m => obtain ⟨i, rfl⟩ := m; rw [q, h, sub_self]
    | algebraMap x => exact δ.map_algebraMap x
    | add _ _ _ _ p r => rw [map_add, p, r, add_zero]
    | inv _ _ p => rw [δ.leibniz_inv, p, smul_zero]
    | mul _ _ _ _ p r => rw [δ.leibniz, p, r, smul_zero, smul_zero, add_zero]
  have e : ∀ p : Polynomial (IntermediateField.adjoin k (Set.range t)), δ (Polynomial.aeval c p) = Polynomial.aeval c p.derivative • δ c := fun p => by
    induction p using Polynomial.induction_on' with
    | add p r u w => rw [map_add, map_add, u, w, map_add, map_add, add_smul]
    | monomial n x =>
      rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial, δ.leibniz, a (algebraMap _ K x) x.2, smul_zero, add_zero, δ.leibniz_pow, map_mul, map_natCast,
        mul_smul, mul_smul, Nat.cast_smul_eq_nsmul]
  have := b.isAlgebraic_field
  have : CharZero (IntermediateField.adjoin k (Set.range t)) := charZero_of_injective_algebraMap (algebraMap k _).injective
  have z := e (minpoly _ c)
  rw [minpoly.aeval, map_zero] at z
  exact sub_eq_zero.1 ((q c).symm.trans ((smul_eq_zero.1 z.symm).resolve_left ((Algebra.IsSeparable.isSeparable _ c).aeval_derivative_ne_zero (minpoly.aeval _ c))))
theorem w763032 : IsTranscendenceBasis K (Empty.elim : Empty → K) ∧ (⊤ : IntermediateField K K).FG :=
  ⟨(isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic).2 ⟨algebraicIndependent_empty_type, Algebra.IsAlgebraic.extendScalars (algebraMap K _).injective⟩,
    IntermediateField.fg_top_iff.2 inferInstance⟩
theorem w942729 (γ : σ →₀ ℕ) (γ' : σ' →₀ ℕ) : (∀ i, (embDomain .inl γ + embDomain .inr γ' : σ ⊕ σ' →₀ ℕ) (.inl i) = γ i) ∧ ∀ i, (embDomain .inl γ + embDomain .inr γ' : σ ⊕ σ' →₀ ℕ) (.inr i) = γ' i := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [Finsupp.add_apply, embDomain_of_notMem_range .inr γ' (.inl i) fun ⟨_, h⟩ => Sum.inr_ne_inl h, add_zero]
    exact embDomain_apply_self .inl γ i
  · rw [Finsupp.add_apply, embDomain_of_notMem_range .inl γ (.inr i) fun ⟨_, h⟩ => Sum.inl_ne_inr h, zero_add]
    exact embDomain_apply_self .inr γ' i
theorem w220534 [Finite σ] {N N' j : ℕ} (w : ∀ i, γ i = N) (h : N' ≤ j * N) : ∃ δ : σ →₀ ℕ, (∀ i, δ i = N') ∧ δ ≤ j • γ :=
  ⟨equivFunOnFinite.symm fun _ => N', fun _ => rfl, le_def.2 fun i => by rw [Finsupp.smul_apply, w]; exact h⟩
theorem w986258 (f : K) : constantCoeff (Algebra.ofId K (MvPowerSeries σ K) f) = f := by
  rw [Algebra.ofId_apply, MvPowerSeries.algebraMap_apply, constantCoeff_C]
  rfl
end w803620.w075184
