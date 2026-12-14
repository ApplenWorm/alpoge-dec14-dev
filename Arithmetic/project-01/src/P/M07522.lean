import P.M62711
set_option autoImplicit false

noncomputable section
namespace w249175.P.w092529
open Matrix
open Fintype (card)
variable {ι κ T : Type} {k : w036667}

def V (k : w036667) (ι : Type) (e : ℕ) : Submodule k ((ι → Q) → Q) := .span k (Set.range fun w z => v454453 e z w)

theorem w534775 {e e' : ℕ} {f g : (ι → Q) → Q} (hf : f ∈ V k ι e) (hg : g ∈ V k ι e') : f * g ∈ V k ι (e + e') := by
  have : V k ι e * V k ι e' ≤ V k ι (e + e') := by
    rw [V, V, Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨w, rfl⟩, _, ⟨w', rfl⟩, rfl⟩
    exact ⟨Fin.append w w', funext fun z => by simp [v454453, Fin.prod_univ_add]⟩
  exact this (Submodule.mul_mem_mul hf hg)

theorem w833593 (n : ℕ) (f : ℕ → (ι → Q) → Q) (h : ∀ j, f j ∈ V k ι 2) : ∏ j ∈ Finset.range n, f j ∈ V k ι (2 * n) := by
  induction n with
  | zero => exact Submodule.subset_span ⟨Fin.elim0, funext fun z => Fin.prod_univ_zero _⟩
  | succ n ih =>
    rw [Finset.prod_range_succ]
    exact w534775 ih (h n)

theorem w430255 (e : ℕ) (c : Q) (y : ι → Q) : v454453 e (c • y) = c ^ e • v454453 e y := funext fun w => by
  simp [v454453, Finset.prod_mul_distrib]

theorem w778608 {u : ι → Q} {v : κ → Q} (u0 : u ≠ 0) (v0 : v ≠ 0) (h : w878349 k (w401430 u v)) : w878349 k u ∧ w878349 k v := by
  obtain ⟨w, hw, c, c0, e⟩ := h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 u0
  obtain ⟨j, hj⟩ := Function.ne_iff.1 v0
  have e' : ∀ i j, u i * v j = c * w (i, j) := fun i j => congrFun e (i, j)
  refine ⟨⟨fun i => w (i, j), fun _ => hw _, c / v j, div_ne_zero c0 hj, funext fun i => ?_⟩,
    ⟨fun j => w (i, j), fun _ => hw _, c / u i, div_ne_zero c0 hi, funext fun j => ?_⟩⟩
  · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e', mul_div_cancel_right₀ _ hj]
  · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e', mul_div_cancel_left₀ _ hi]

theorem w857491 (c : Q) {e N : ℕ} (h : e ≤ N) : ∃ w, c ^ e = 1 * v454453 N ![1, c] w := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨Fin.append (fun _ => 1) fun _ => 0, by simp [v454453, Fin.prod_univ_add]⟩

theorem w905812 {l : ℕ} {ζ : Q} (z0 : ζ ≠ 0) (h : ζ ^ l = 1) (t : ℕ → Q) (e : t l = t 0) :
    ∑ m ∈ Finset.range l, ζ⁻¹ ^ m * t (m + 1) = ζ * ∑ m ∈ Finset.range l, ζ⁻¹ ^ m * t m := by
  have h1 := (Finset.sum_range_succ' (fun m => ζ⁻¹ ^ m * t m) l).symm.trans (Finset.sum_range_succ _ l)
  rw [inv_pow ζ l, h, e, inv_one, pow_zero, add_left_inj] at h1
  rw [← h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [pow_succ', ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ z0, one_mul]

theorem w047990 {l : ℕ} {ζ : Q} (w702372 : 0 < l) (h : IsPrimitiveRoot ζ l) (t : ℕ → Q) (e : t l = t 0)
    (z : ∀ r : Fin l, 0 < r.1 → ∑ m ∈ Finset.range l, (ζ ^ r.1)⁻¹ ^ m * t m = 0) : t 1 = t 0 := by
  have := Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero (f := fun r : Fin l => (ζ ^ r.1)⁻¹) (v := fun m => t (m + 1) - t m)
    (fun r r' e => Fin.ext (h.pow_inj r.2 r'.2 (inv_injective e))) fun r => by
      rw [Fin.sum_univ_eq_sum_range fun m => (ζ ^ r.1)⁻¹ ^ m * (t (m + 1) - t m)]
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [w905812 (pow_ne_zero _ (h.ne_zero w702372.ne')) (by rw [← pow_mul, mul_comm, pow_mul, h.pow_eq_one, one_pow]) t e]
      rcases r.1.eq_zero_or_pos with w575353 | w575353
      · rw [w575353, pow_zero, one_mul, sub_self]
      · rw [z r w575353, mul_zero, sub_self]
  exact sub_eq_zero.1 (congrFun this ⟨0, w702372⟩)

variable [Fintype ι] [Fintype κ]

theorem w006388 {e : ℕ} {f : (ι → Q) → Q} (hf : f ∈ V k ι e) : ∃ p : w387038 e ι, w231743 k p ∧ ∀ z, p ⬝ᵥ v454453 e z = f z := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hf
  exact ⟨fun w => c w, fun w => (c w).2, fun z => by rw [Finset.sum_apply]; rfl⟩

theorem w737902 {L : w403676 ι} (hL : ∀ i, w231743 k (L i)) {y : ι → Q} (hy : w231743 k y) {α : ι × ι → Q} (hα : w231743 k α) : (fun z => α ⬝ᵥ v008408 L z y) ∈ V k ι 2 := by
  have e : (fun z => α ⬝ᵥ v008408 L z y) = ∑ p, ∑ q : (Fin 2 → ι) × (Fin 2 → ι),
      (⟨α p * L p q * v454453 2 y q.2, mul_mem (mul_mem (hα p) (hL p q)) (prod_mem fun _ _ => hy _)⟩ : k) • fun z => v454453 2 z q.1 := funext fun z => by
    simp only [v008408, dotProduct, mulVec, w401430, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    change _ = α p * L p q * v454453 2 y q.2 * v454453 2 z q.1
    ring
  rw [e]
  exact sum_mem fun p _ => sum_mem fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨q.1, rfl⟩)

theorem w963208 (L : w403676 ι) (c c' : Q) (y y' : ι → Q) : v008408 L (c • y) (c' • y') = (c ^ 2 * c' ^ 2) • v008408 L y y' := by
  rw [v008408, v008408, ← mulVec_smul, w430255, w430255]
  congr 1
  funext p
  simp only [w401430, Pi.smul_apply, smul_eq_mul]
  ring

theorem w283731 (α u : ι → Q) (β v : κ → Q) : w401430 α β ⬝ᵥ w401430 u v = (α ⬝ᵥ u) * (β ⬝ᵥ v) := by
  simp only [dotProduct, w401430, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def lam (ι : Type) [Fintype ι] (c : ℕ) (i : ι) : Q := (c : Q) ^ (Fintype.equivFin ι i).1

theorem v392561 {l : ℕ} (u : Fin l → ι → Q) (h : ∀ m, u m ≠ 0) : ∃ c : Fin (l * card ι + 1), ∀ m, lam ι c ⬝ᵥ u m ≠ 0 := by
  classical
  by_contra! hn
  have h0 : ∀ m, (∑ i, Polynomial.monomial (Fintype.equivFin ι i).1 (u m i)) ≠ 0 := fun m e => h m (funext fun i => by
    simpa [Polynomial.coeff_monomial, Fin.val_inj] using congrArg (Polynomial.coeff · (Fintype.equivFin ι i).1) e)
  refine Finset.prod_ne_zero_iff.2 (fun m _ => h0 m) (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (∏ m, _)
    (f := fun c : Fin (l * card ι + 1) => (c.1 : Q)) (fun c c' e => Fin.ext (Nat.cast_injective e)) (fun c => ?_) ?_)
  · obtain ⟨m, hm⟩ := hn c
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
    rw [Polynomial.eval_finsetSum, ← hm]
    exact Finset.sum_congr rfl fun i _ => by rw [Polynomial.eval_monomial, mul_comm]; rfl
  · rw [Fintype.card_fin, Nat.lt_succ_iff]
    refine (Polynomial.natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (card ι) fun m _ => ?_).trans (by simp))
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => (Polynomial.natDegree_monomial_le _).trans (Fintype.equivFin ι i).2.le

section w580392
variable (hk : w678707)
include hk

theorem w254759 (y : κ → Q) (h : ∀ j, y j = 0 ∨ y j = 1) : ht y ≤ 0 := by
  have h1 := (hk Unit Unit 1 1).2.2.2.2.1 0
  rw [Nat.cast_zero, zero_mul] at h1
  exact ((hk (Fin 0 → Unit) κ (v454453 0 1) y).2.2.2.2.2.1 fun j => (h j).imp_right fun e => ⟨default, 1, IsOfFinOrder.one, by simp [e, v454453]⟩).trans h1.le

theorem w081924 (s t : Q) : ht ![1, s + t] ≤ ht ![1, s] + (ht ![1, t] + 2) := by
  have h1 := (hk _ (Fin 2) (w401430 ![1, s] ![1, t]) 0).2.2.2.2.2.2.2 (of fun j p => if p.1.1 + p.2.1 = j.1 then 1 else 0)
  have h2 := w254759 hk (fun p : Fin 2 × Fin 2 × Fin 2 => if p.2.1.1 + p.2.2.1 = p.1.1 then (1 : Q) else 0) fun p => by split_ifs <;> simp
  have h3 := (hk _ _ ![1, s] ![1, t]).2.2.2.1 (fun e => one_ne_zero (congrFun e 0)) fun e => one_ne_zero (congrFun e 0)
  have e : (of fun (j : Fin 2) (p : Fin 2 × Fin 2) => if p.1.1 + p.2.1 = j.1 then (1 : Q) else 0) *ᵥ w401430 ![1, s] ![1, t] = ![1, s + t] := by
    funext j
    fin_cases j <;> simp [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, w401430, add_comm]
  have h4 : Real.log (card (Fin 2 × Fin 2)) ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (x := 2) two_pos
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, Real.log_mul two_ne_zero two_ne_zero]
    linarith
  rw [e, h3] at h1
  exact h1.trans (by simp only [of_apply]; linarith)

theorem v648556 (n : ℕ) (t : ℕ → Q) (B : ℝ) (h : ∀ m, ht ![1, t m] ≤ B) : ht ![1, ∑ m ∈ Finset.range n, t m] ≤ n * (B + 2) := by
  induction n with
  | zero => simpa using w254759 hk ![1, 0] fun j => by fin_cases j <;> simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linarith [w081924 hk (∑ m ∈ Finset.range n, t m) (t n), h n]

theorem v156560 (c : ℕ) (i : ι) (u : ι → Q) (h : lam ι c ⬝ᵥ u ≠ 0) {ζ : Q} (hζ : IsOfFinOrder ζ) :
    ht ![1, ζ * (u i / lam ι c ⬝ᵥ u)] ≤ card ι * (c * 2) + ht u + card ι := by
  classical
  have h1 := (hk _ _ ![1, u i / lam ι c ⬝ᵥ u] ![1, ζ * (u i / lam ι c ⬝ᵥ u)]).2.2.2.2.2.1 fun j => by
    fin_cases j
    · exact .inr ⟨0, 1, IsOfFinOrder.one, by simp⟩
    · exact .inr ⟨1, ζ, hζ, by simp⟩
  have h2 := (hk _ (Fin 2) u 0).2.2.2.2.2.2.2 (of ![lam ι c, Pi.single i 1])
  have h3 := (hk _ Unit (of ![lam ι c, Pi.single i 1] *ᵥ u) 0).2.1 ![1, u i / lam ι c ⬝ᵥ u] ⟨_, h, funext fun j => by
    fin_cases j
    · simp [mulVec]
    · simp [mulVec, mul_div_cancel₀ _ h]⟩
  have h4 := (hk _ _ (v454453 (card ι) ![1, (c : Q)]) fun p : Fin 2 × ι => (of ![lam ι c, Pi.single i 1] : Matrix _ _ Q) p.1 p.2).2.2.2.2.2.1 fun ⟨j, i'⟩ => by
    fin_cases j
    · obtain ⟨w, hw⟩ := w857491 (c : Q) (Fintype.equivFin ι i').2.le
      exact .inr ⟨w, 1, IsOfFinOrder.one, hw⟩
    · obtain ⟨w, hw⟩ := w857491 (c : Q) (Nat.zero_le (card ι))
      by_cases e : i' = i
      · exact .inr ⟨w, 1, IsOfFinOrder.one, by rw [← hw]; simp [e]⟩
      · exact .inl (by simp [e])
  have h5 := (hk _ Unit ![1, (c : Q)] 0).2.2.2.2.1 (card ι)
  have w911673 := v648556 hk c (fun _ => 1) 0 fun _ => w254759 hk _ fun j => by fin_cases j <;> simp
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, zero_add] at w911673
  have h7 := mul_le_mul_of_nonneg_left w911673 (Nat.cast_nonneg (α := ℝ) (card ι))
  linarith [Real.log_le_self (Nat.cast_nonneg (α := ℝ) (card ι))]
end w580392

variable [AddCommGroup T] {x : T → ι → Q} {L : w403676 ι} (w144888 : v176951 x L) (hL : ∀ i, w231743 k (L i))
include w144888 hL

theorem w831028 {a b : T} (ha : w878349 k (x a)) (hb : w878349 k (x b)) : w878349 k (x (a + b)) ∧ w878349 k (x (a - b)) := by
  obtain ⟨y, hy, c, c0, e⟩ := ha
  obtain ⟨y', hy', c', w090228, e'⟩ := hb
  obtain ⟨d, d0, h⟩ := w144888.add a b
  refine w778608 (w144888.ne _) (w144888.ne _) ⟨v008408 L y y', fun p => sum_mem fun q _ => mul_mem (hL p q) (mul_mem (prod_mem fun _ _ => hy _) (prod_mem fun _ _ => hy' _)),
    d⁻¹ * (c ^ 2 * c' ^ 2), mul_ne_zero (inv_ne_zero d0) (mul_ne_zero (pow_ne_zero _ c0) (pow_ne_zero _ w090228)), ?_⟩
  rw [mul_smul, ← w963208, ← e, ← e', h, inv_smul_smul₀ d0]

theorem w902978 {b : T} (hb : w878349 k (x b)) (m : ℕ) : ∃ y, w231743 k y ∧ ∀ a, w478944 (v008408 L (x a) y) (w401430 (x (a + m • b)) (x (a - m • b))) := by
  have h : w878349 k (x (m • b)) := by
    induction m with
    | zero => simpa using (w831028 w144888 hL hb hb).2
    | succ m ih => rw [succ_nsmul]; exact (w831028 w144888 hL ih hb).1
  obtain ⟨y, hy, c, c0, e⟩ := h
  refine ⟨y, hy, fun a => ?_⟩
  obtain ⟨d, d0, h⟩ := w144888.add a (m • b)
  have h1 := w963208 L 1 c (x a) y
  rw [one_smul, one_pow, one_mul, ← e, h] at h1
  exact ⟨(c ^ 2)⁻¹ * d, mul_ne_zero (inv_ne_zero (pow_ne_zero _ c0)) d0, by rw [mul_smul, h1, inv_smul_smul₀ (pow_ne_zero _ c0)]⟩

theorem w676138 {b : T} (hb : w878349 k (x b)) {l : ℕ} (w702372 : 0 < l) (lb : l • b = 0) (c : ℕ) (i : ι) {η : Q} (hη : η ∈ k) :
    ∃ P : Matrix (Fin 2) (Fin (2 * l) → ι) Q, (∀ j, w231743 k (P j)) ∧ ∀ a, (∀ m : ℕ, lam ι c ⬝ᵥ x (a + m • b) ≠ 0) →
      w478944 (P *ᵥ v454453 _ (x a)) ![1, ∑ m ∈ Finset.range l, η ^ m * (x (a + m • b) i / lam ι c ⬝ᵥ x (a + m • b))] := by
  classical
  choose y hy e using w902978 w144888 hL hb
  have hl : w231743 k (lam ι c) := fun _ => pow_mem (natCast_mem k c) _
  have v0 := fun m => w737902 hL (hy m) (α := w401430 (lam ι c) (lam ι c)) fun p => mul_mem (hl _) (hl _)
  have v1 := fun m => w737902 hL (hy m) (α := w401430 (Pi.single i 1) (lam ι c)) fun p => mul_mem (by
    rw [Pi.single_apply]
    split_ifs
    exacts [one_mem k, zero_mem k]) (hl _)
  obtain ⟨p₀, k₀, e₀⟩ := w006388 (w833593 l _ v0)
  obtain ⟨p₁, k₁, e₁⟩ := w006388 (sum_mem fun m (_ : m ∈ Finset.range l) => Submodule.smul_mem _ (⟨η ^ m, pow_mem hη m⟩ : k) (w833593 l
    (fun m' z => if m' = m then w401430 (Pi.single i 1) (lam ι c) ⬝ᵥ v008408 L z (y m') else w401430 (lam ι c) (lam ι c) ⬝ᵥ v008408 L z (y m')) fun m' => by
      split_ifs
      exacts [v1 m', v0 m']))
  refine ⟨of ![p₀, p₁], fun j => by fin_cases j; exacts [k₀, k₁], fun a ha => ⟨p₀ ⬝ᵥ v454453 _ (x a), ?_, funext fun j => ?_⟩⟩
  · rw [e₀, Finset.prod_apply]
    refine Finset.prod_ne_zero_iff.2 fun m _ => ?_
    obtain ⟨d, d0, h⟩ := e m a
    have : a - m • b = a + ((l - 1) * m) • b := by
      rw [sub_eq_iff_eq_add, add_assoc, ← add_nsmul, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel w702372, mul_nsmul, lb, nsmul_zero, add_zero]
    rw [h, dotProduct_smul, w283731, this]
    exact mul_ne_zero d0 (mul_ne_zero (ha _) (ha _))
  · fin_cases j
    · exact (mul_one _).symm
    · change p₁ ⬝ᵥ v454453 _ (x a) = p₀ ⬝ᵥ v454453 _ (x a) * ∑ m ∈ Finset.range l, η ^ m * (x (a + m • b) i / lam ι c ⬝ᵥ x (a + m • b))
      rw [e₀, e₁, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      change η ^ m * _ = _
      rw [Finset.prod_apply, Finset.prod_apply, mul_left_comm, ← Finset.mul_prod_erase _ _ hm, ← Finset.mul_prod_erase _ _ hm, if_pos rfl,
        Finset.prod_congr rfl fun m' h' => if_neg (Finset.ne_of_mem_erase h')]
      obtain ⟨d, d0, h⟩ := e m a
      have := ha m
      rw [h, dotProduct_smul, dotProduct_smul, w283731, w283731, single_one_dotProduct, smul_eq_mul, smul_eq_mul]
      field_simp

omit hL in
theorem v044035 (hk : w678707) {l : ℕ} {b : T} {w183258 : Q} (inj : ∀ a a', w478944 (x a) (x a') → a = a') (hl : l.Prime) (w277002 : b ≠ 0) (lb : l • b = 0)
    (hζ : IsPrimitiveRoot w183258 l) (a : T) : ∃ (c : Fin (l * card ι + 1)) (i : ι) (r : Fin l), 0 < r.1 ∧ (∀ m : ℕ, lam ι c ⬝ᵥ x (a + m • b) ≠ 0) ∧
      ∑ m ∈ Finset.range l, (w183258 ^ r.1)⁻¹ ^ m * (x (a + m • b) i / lam ι c ⬝ᵥ x (a + m • b)) ≠ 0 ∧ ∀ U : ℝ, (∀ m : ℕ, ht (x (a + m • b)) ≤ U) →
        ht ![1, ∑ m ∈ Finset.range l, (w183258 ^ r.1)⁻¹ ^ m * (x (a + m • b) i / lam ι c ⬝ᵥ x (a + m • b))] ≤ l * (U + (l * card ι + 1) ^ 2) := by
  obtain ⟨c, hc⟩ := v392561 (fun m : Fin l => x (a + m.1 • b)) fun _ => w144888.ne _
  have hc' : ∀ m : ℕ, lam ι c ⬝ᵥ x (a + m • b) ≠ 0 := fun m => by
    rw [nsmul_eq_mod_nsmul m lb]
    exact hc ⟨m % l, Nat.mod_lt _ hl.pos⟩
  obtain ⟨i, r, w575353, h⟩ : ∃ (i : ι) (r : Fin l), 0 < r.1 ∧ ∑ m ∈ Finset.range l, (w183258 ^ r.1)⁻¹ ^ m * (x (a + m • b) i / lam ι c ⬝ᵥ x (a + m • b)) ≠ 0 := by
    by_contra! hn
    have := inj (a + 1 • b) (a + 0 • b) ⟨_, div_ne_zero (hc' 1) (hc' 0), funext fun i => by
      have := w047990 hl.pos hζ (fun m => x (a + m • b) i / lam ι c ⬝ᵥ x (a + m • b)) (by rw [lb, zero_nsmul]) (hn i)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, ← this, div_mul_cancel₀ _ (hc' 1)]⟩
    exact w277002 (by simpa using this)
  refine ⟨c, i, r, w575353, hc', h, fun U hU => (v648556 hk l _ (card ι * (c.1 * 2) + U + card ι) fun m => (v156560 hk c i _ (hc' m) ?_).trans ?_).trans ?_⟩
  · refine isOfFinOrder_iff_pow_eq_one.2 ⟨l, hl.pos, ?_⟩
    rw [← pow_mul, mul_comm, pow_mul, inv_pow, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, inv_one, one_pow]
  · linarith [hU m]
  · have h1 : (c.1 : ℝ) ≤ l * card ι := by exact_mod_cast Nat.lt_succ_iff.1 c.2
    have h2 : (2 : ℝ) ≤ l := by exact_mod_cast hl.two_le
    have h3 : (1 : ℝ) ≤ card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
    have h4 : (2 : ℝ) * card ι ≤ l * card ι := mul_le_mul_of_nonneg_right h2 (by linarith)
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    nlinarith [mul_le_mul h4 h1 (Nat.cast_nonneg _) (by linarith)]

end w249175.P.w092529
