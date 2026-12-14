import Mathlib
set_option autoImplicit false
noncomputable section
namespace w258468.w758792.S
open MvPolynomial Set IntermediateField
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem v467982 {π : Type} (E : MvPolynomial π L) : ∃ T : Set (MvPolynomial π k), (∀ A ∈ T, A.totalDegree ≤ E.totalDegree) ∧
    ∀ p : π → k, (∀ A ∈ T, eval p A = 0) ↔ eval (algebraMap k L ∘ p) E = 0 := by
  refine ⟨range fun φ : Module.Dual k L => ∑ m ∈ E.support, monomial m (φ (E.coeff m)), forall_mem_range.2 fun φ => totalDegree_finsetSum_le fun m a =>
    (totalDegree_monomial_le _ _).trans (le_totalDegree a), fun p => forall_mem_range.trans ((forall_congr' fun φ => Eq.congr_left ?_).trans (Module.forall_dual_apply_eq_zero_iff k _))⟩
  rw [map_sum, eval_eq, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [eval_monomial, Function.comp_apply, ← map_pow, ← map_prod]
  rw [mul_comm (E.coeff m), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  rfl

variable {σ ρ : Type} (τ : Finset (σ →₀ ℕ))
variable (k ρ) in
def gen : MvPolynomial σ (MvPolynomial (ρ ⊕ τ) k) := ∑ γ : τ, monomial γ.1 (X (.inr γ))
theorem w611470 (p : ρ ⊕ τ → k) : map (eval p) (gen k ρ τ) = ∑ γ : τ, monomial γ.1 (p (.inr γ)) := by simp [gen]
theorem rep {R : MvPolynomial σ k} (h : R.support ⊆ τ) : ∑ γ : τ, monomial γ.1 (R.coeff γ) = R :=
  ((τ.sum_coe_sort fun γ => monomial γ (R.coeff γ)).trans (Finset.sum_subset h fun γ _ n => by rw [notMem_support_iff.1 n, map_zero]).symm).trans R.as_sum.symm
theorem w177215 {R : MvPolynomial σ k} (h : R.support ⊆ τ) (ξ : σ → L) : ∑ γ : τ, R.coeff γ • γ.1.prod (fun i e => ξ i ^ e) = aeval ξ R := by
  conv_rhs => rw [← rep τ h, map_sum]
  simp only [aeval_monomial, Algebra.smul_def]
theorem w792774 {i : σ} {e : ℕ} (h : ∀ γ ∈ τ, γ i ≤ e) : (gen k ρ τ).degreeOf i ≤ e :=
  (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun γ _ => (degreeOf_monomial_eq _ _ (X_ne_zero _)).trans_le (h _ γ.2))

theorem v477196 [Fintype σ] [Fintype ρ] (β : ρ → L) {D : ℕ} (h : ∀ γ ∈ τ, ∑ i, γ i ≤ D) : ∃ T : Set (MvPolynomial ((Option σ × ρ) ⊕ τ) k), (∀ A ∈ T, A.totalDegree ≤ D + 1) ∧
    ∀ p, ∑ l, p (.inl (none, l)) • β l ≠ 0 → ((∀ A ∈ T, eval p A = 0) ↔
      aeval (fun o => (∑ l, p (.inl (some o, l)) • β l) / ∑ l, p (.inl (none, l)) • β l) (map (eval p) (gen k _ τ)) = 0) := by
  obtain ⟨a, a1, a2⟩ : ∃ a : Option σ → MvPolynomial ((Option σ × ρ) ⊕ τ) L, (∀ o, (a o).totalDegree ≤ 1) ∧
      ∀ o (p : _ → k), eval (algebraMap k L ∘ p) (a o) = ∑ l, p (.inl (o, l)) • β l :=
    ⟨fun o => ∑ l, β l • X (.inl (o, l)), fun o => totalDegree_finsetSum_le fun l _ => (totalDegree_smul_le _ _).trans (totalDegree_X _).le,
      fun o p => by simp [Algebra.smul_def, mul_comm]⟩
  have w857491 : ∀ o n, (a o ^ n).totalDegree ≤ n := fun o n => (totalDegree_pow _ _).trans (mul_le_of_le_one_right' (a1 o))
  obtain ⟨T, t1, t2⟩ := v467982 (k := k) (∑ γ : τ, (∏ o, a (some o) ^ γ.1 o) * a none ^ (D - ∑ o, γ.1 o) * X (.inr γ))
  refine ⟨T, fun A m => (t1 A m).trans (totalDegree_finsetSum_le fun γ _ => (totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans ((add_le_add
    ((totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun o _ => w857491 _ _)) (w857491 _ _)).trans (Nat.add_sub_cancel' (h _ γ.2)).le)) (totalDegree_X _).le)), fun p b => ?_⟩
  rw [t2, ← mul_eq_zero_iff_left (pow_ne_zero D b) (b := aeval _ _), w611470, map_sum, map_sum, Finset.mul_sum]
  refine Eq.congr_left (Finset.sum_congr rfl fun γ _ => ?_)
  rw [aeval_monomial, Finsupp.prod_pow]
  simp only [map_mul, map_prod, map_pow, a2, eval_X, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, Function.comp_apply,
    pow_sub₀ _ b (h _ γ.2)]
  ring

theorem v075138 {W : IntermediateField k L} {w : Option σ → W} (tb : IsTranscendenceBasis k (w ∘ some)) (top : adjoin k (range w) = ⊤) :
    AlgebraicIndependent k ((W.val ∘ w) ∘ some) ∧ ¬ AlgebraicIndependent k (W.val ∘ w) ∧ adjoin k (range (W.val ∘ w)) = W := by
  refine ⟨tb.1.map' (f := W.val) Subtype.val_injective, fun a => ((AlgebraicIndependent.option_iff (a := w none)).1 ?_).2 (tb.isAlgebraic.isAlgebraic _), ?_⟩
  · convert AlgebraicIndependent.of_comp _ a using 2 with o
    cases o <;> rfl
  · rw [range_comp]
    exact (lift_adjoin _ W _).symm.trans (top ▸ lift_top k W)

theorem w361913 {α ι : Type} [Fintype ι] {s : Set α} (γ : ι → Type) (𝒵 : ∀ i, Set (γ i)) (f : ∀ i, γ i → Set α) {B : ℕ} (b : ∀ i, (𝒵 i).encard ≤ B)
    (h : ∀ i, ∀ Z ∈ 𝒵 i, (f i Z).Subsingleton) (c : ∀ a ∈ s, ∃ i, ∃ Z ∈ 𝒵 i, a ∈ f i Z) : s.encard ≤ (Fintype.card ι * B : ℕ) := by
  have e : ∀ i, Nonempty (𝒵 i ↪ Fin B) := fun i => by
    have := (finite_of_encard_le_coe (b i)).fintype
    exact Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, ← Nat.cast_le (α := ℕ∞), coe_fintypeCard]; exact b i)
  choose i Z z m using c
  refine (ENat.card_le_card_of_injective (β := ι × Fin B) (f := fun a : s => (i a a.2, (e _).some ⟨_, z a a.2⟩)) fun a a' q => Subtype.ext ?_).trans_eq (by simp)
  have : ∀ j j' (Y : 𝒵 j) (Y' : 𝒵 j'), (j, (e j).some Y) = (j', (e j').some Y') → a.1 ∈ f j Y → a'.1 ∈ f j' Y' → a.1 = a'.1 := fun j j' Y Y' q u v => by
    obtain ⟨rfl, r⟩ := Prod.mk.inj q
    obtain rfl := (e j).some.injective r
    exact h j _ Y.2 u v
  exact this _ _ _ _ q (m a a.2) (m a' a'.2)

theorem v952775 {N c D : ℕ} (h : N + 8 ≤ c) (e : D = (N + 1) * (c + 2) ^ N) :
    (N + 1) * (D + 1) * (2 * (D + 1) + 4) ^ ((N + 2) * (c + N) ^ N + (D + (N + 1)) ^ (N + 1)) ≤ 2 ^ c ^ 2 ^ (N + 8) := by
  obtain ⟨v, w573381⟩ : ∃ v, v = c * (c * c) ^ N := ⟨_, rfl⟩
  have a1 : D ≤ v := e ▸ w573381 ▸ Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by nlinarith) _)
  have a2 : (N + 2) * (c + N) ^ N ≤ v := w573381 ▸ Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by nlinarith) _)
  have a3 : c ≤ v := w573381 ▸ Nat.le_mul_of_pos_right _ (Nat.pow_pos (by nlinarith))
  have w560602 : (c * v) ^ (N + 3) ≤ c ^ 2 ^ (N + 8) := by
    rw [show (c * v) ^ (N + 3) = c ^ ((2 * N + 2) * (N + 3)) by rw [w573381, pow_mul]; congr 1; ring]
    refine Nat.pow_le_pow_right (by omega) ?_
    clear * -
    induction N with
    | zero => norm_num
    | succ N ih => nlinarith [N.lt_two_pow_self, pow_add 2 N 8, pow_add 2 N 9]
  have w531508 : 8 * v ≤ c * v := Nat.mul_le_mul_right _ (by omega)
  generalize c * v = u at w560602 w531508
  have p : ∀ x ≤ u, x ≤ 2 ^ u := fun x l => l.trans u.lt_two_pow_self.le
  have w142267 : u ≤ u ^ (N + 1) := Nat.le_self_pow N.succ_ne_zero u
  refine (Nat.mul_le_mul (Nat.mul_le_mul (p _ (by omega)) (p _ (by omega))) (Nat.pow_le_pow_left (p _ (by omega)) _)).trans ?_
  rw [← pow_mul, ← pow_add, ← pow_add]
  refine Nat.pow_le_pow_right two_pos (le_trans ?_ w560602)
  have a7 : (D + (N + 1)) ^ (N + 1) ≤ u ^ (N + 1) := Nat.pow_le_pow_left (by omega) _
  rw [show u ^ (N + 3) = u * (u * u ^ (N + 1)) by ring, ← mul_two, ← mul_add]
  exact Nat.mul_le_mul_left _ (le_trans (by omega) (Nat.mul_le_mul_right _ (by omega : 4 ≤ u)))
end w258468.w758792.S
