import P.M62711
set_option autoImplicit false

noncomputable section
open Matrix

namespace w249175.P.w493961

theorem w663965 (t : ℕ) (h : 10 ≤ t) : 10 * t ≤ (t ^ t ^ t ^ t ^ t).factorial := by
  have h0 : 0 < t := by omega
  have h1 : 2 ≤ t ^ t ^ t ^ t := le_trans (by omega) (Nat.le_self_pow (pow_pos h0 _).ne' t)
  calc 10 * t ≤ t * t := Nat.mul_le_mul_right t h
    _ = t ^ 2 := (pow_two t).symm
    _ ≤ t ^ t ^ t ^ t ^ t := Nat.pow_le_pow_right h0 h1
    _ ≤ _ := Nat.self_le_factorial _

variable {ι κ : Type}

theorem w168800 {x : ι → Q} (h : x ≠ 0) (e : ℕ) : v454453 e x ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  intro h0
  have h1 : ∏ _s : Fin e, x i = 0 := congrFun h0 fun _ => i
  exact Finset.prod_ne_zero_iff.2 (fun _ _ => hi) h1

theorem w391474 {x : ι → Q} {y : κ → Q} (hx : x ≠ 0) (hy : y ≠ 0) : w401430 x y ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  intro h0
  have h1 : x i * y j = 0 := congrFun h0 (i, j)
  exact mul_ne_zero hi hj h1

theorem w854379 {x y : ι → Q} (h : w478944 x y) (hy : y ≠ 0) : x ≠ 0 := by
  obtain ⟨c, hc, rfl⟩ := h
  exact smul_ne_zero hc hy

theorem w152979 (e : ℕ) (c : Q) (x : ι → Q) : v454453 e (c • x) = c ^ e • v454453 e x := by
  funext w
  simp [v454453, Finset.prod_mul_distrib]

def w263080 (L : w403676 ι) : Matrix (ι × ι) (Fin 4 → ι) Q :=
  Matrix.of fun p w => L p ((Fin.appendEquiv (α := ι) 2 2).symm w)

theorem w133747 (y : ι → Q) (u : (Fin 2 → ι) × (Fin 2 → ι)) :
    v454453 4 y (Fin.appendEquiv (α := ι) 2 2 u) = w401430 (v454453 2 y) (v454453 2 y) u := by
  have h := Fin.prod_univ_add (a := 2) (b := 2) fun s => y (Fin.append u.1 u.2 s)
  simp only [Fin.append_left, Fin.append_right] at h
  exact h

theorem w339601 [Fintype ι] (L : w403676 ι) (y : ι → Q) : w263080 L *ᵥ v454453 4 y = v008408 L y y := by
  funext p
  show ∑ w : Fin (2 + 2) → ι, L p ((Fin.appendEquiv (α := ι) 2 2).symm w) * v454453 4 y w =
    ∑ u, L p u * w401430 (v454453 2 y) (v454453 2 y) u
  symm
  refine Fintype.sum_equiv (Fin.appendEquiv (α := ι) 2 2) _ _ fun u => ?_
  rw [Equiv.symm_apply_apply, w133747]

theorem v537254 (w661475 : w573538) (hk : w678707) (w553964 : w062234) (w814753 : w435170) (w914363 : w665054) {T : Type} [Fintype ι] [AddCommGroup T]
    {R β : ℕ} (x : T → ι → Q) (L : w403676 ι) (G : Matrix (Fin β → ι) (Fin β → ι) Q)
    (hR : Fintype.card ι + β + 5 ≤ R) (w144888 : v176951 x L) (cut : ∀ y ≠ 0, G *ᵥ v454453 β y = 0 ↔ ∃ a, w478944 y (x a)) :
    w483981 (ht ∘ x) ∧ ∀ a, ht (x a) ≤ w626589 (ht ∘ x) a + w731930 3 R * (ht (co L G) + 1) := by
  have w491568 : ∀ a b, v008408 L (x a) (x b) ≠ 0 := fun a b => w854379 (w144888.add a b) (w391474 (w144888.ne _) (w144888.ne _))
  have w451795 : ∀ a b, ht (v008408 L (x a) (x b)) = ht (x (a + b)) + ht (x (a - b)) := fun a b =>
    ((hk (ι × ι) ι (v008408 L (x a) (x b)) (x a)).2.1 _ (w144888.add a b)).trans
      ((hk ι ι (x (a + b)) (x (a - b))).2.2.2.1 (w144888.ne _) (w144888.ne _))
  have hH : 0 ≤ ht (co L G) := (hk _ ι (co L G) 0).1
  have hL : ht (fun p : (ι × ι) × ((Fin 2 → ι) × (Fin 2 → ι)) => L p.1 p.2) ≤ ht (co L G) :=
    (hk _ _ (co L G) (fun p : (ι × ι) × ((Fin 2 → ι) × (Fin 2 → ι)) => L p.1 p.2)).2.2.2.2.2.1 fun p =>
      Or.inr ⟨some (Sum.inl p), 1, IsOfFinOrder.one, (one_mul _).symm⟩
  have hF : ht (co (w263080 L) G) ≤ ht (co L G) :=
    (hk _ _ (co L G) (co (w263080 L) G)).2.2.2.2.2.1 fun p => Or.inr (by
      rcases p with _ | p | p
      · exact ⟨none, 1, IsOfFinOrder.one, (one_mul _).symm⟩
      · exact ⟨some (Sum.inl (p.1, (Fin.appendEquiv (α := ι) 2 2).symm p.2)), 1, IsOfFinOrder.one, (one_mul _).symm⟩
      · exact ⟨some (Sum.inr p), 1, IsOfFinOrder.one, (one_mul _).symm⟩)
  have w342257 : R + 65536 ≤ w731930 2 R := w661475.2.1 2 R
  have w000344 : 10 * w731930 2 R ≤ w731930 3 R :=
    (w663965 (w731930 2 R) (le_trans (by omega) w342257)).trans (w661475.2.2.1 2 R (w731930 2 R) le_rfl)
  obtain ⟨Δ, hΔ, -, w573381⟩ := w814753 ι (ι × ι) (Fin β → ι) R 4 β (w263080 L) G (by omega) (by
    intro y h1 h2
    by_contra hy
    obtain ⟨a, c, hc, rfl⟩ := (cut y hy).1 h1
    rw [w152979, Matrix.mulVec_smul, w339601] at h2
    exact smul_ne_zero (pow_ne_zero 4 hc) (w491568 a a) h2)
  have w734129 : co (w263080 L) G ≠ 0 := fun h => one_ne_zero (congrFun h none)
  have w800715 : ∀ a, (4 : ℕ) * ht (x a) ≤ Real.log (w731930 2 R : ℕ) + (w731930 2 R : ℕ) * ht (co (w263080 L) G) +
      ht (w263080 L *ᵥ v454453 4 (x a)) := fun a =>
    w553964 _ _ _ (x a) (co (w263080 L) G) (w263080 L *ᵥ v454453 4 (x a)) Δ 4 (w731930 2 R) (w731930 2 R) hΔ w734129
      (by rw [w339601]; exact w491568 a a) (lt_of_lt_of_le (by omega) w342257) fun v =>
        (w573381 v).2 (x a) (w144888.ne a) ((cut (x a) (w144888.ne a)).2 ⟨a, 1, one_ne_zero, (one_smul _ _).symm⟩)
  have w974735 : ∀ a b, ht (v008408 L (x a) (x b)) ≤ ht (co L G) + (2 * ht (x a) + 2 * ht (x b)) + 4 * (R : ℝ) := by
    intro a b
    have h1 := (hk _ (ι × ι) (w401430 (v454453 2 (x a)) (v454453 2 (x b))) 0).2.2.2.2.2.2.2 L
    have h2 := (hk _ _ (v454453 2 (x a)) (v454453 2 (x b))).2.2.2.1 (w168800 (w144888.ne a) 2) (w168800 (w144888.ne b) 2)
    have h3 := (hk ι ι (x a) 0).2.2.2.2.1 2
    have h4 := (hk ι ι (x b) 0).2.2.2.2.1 2
    have h5 : Real.log (Fintype.card ((Fin 2 → ι) × (Fin 2 → ι)) : ℕ) ≤ 4 * (R : ℝ) := by
      have w911673 : Fintype.card ((Fin 2 → ι) × (Fin 2 → ι)) = Fintype.card ι ^ 4 := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
        ring
      have h7 : (Fintype.card ι : ℝ) ≤ R := by exact_mod_cast (by omega : Fintype.card ι ≤ R)
      have w376869 := Real.log_le_self (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
      rw [w911673, Nat.cast_pow, Real.log_pow]
      push_cast
      linarith
    rw [h2, h3, h4] at h1
    push_cast at h1
    have w004267 : ht (v008408 L (x a) (x b)) = ht (L *ᵥ w401430 (v454453 2 (x a)) (v454453 2 (x b))) := rfl
    linarith
  generalize w731930 3 R = w823203 at w000344 ⊢
  generalize w731930 2 R = t at w342257 w000344 w800715
  have w578171 : (R : ℝ) + 65536 ≤ t := by exact_mod_cast w342257
  have w601623 : 10 * (t : ℝ) ≤ w823203 := by exact_mod_cast w000344
  have w221876 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have w463900 := Real.log_le_self (Nat.cast_nonneg (α := ℝ) t)
  have htF : (t : ℝ) * ht (co (w263080 L) G) ≤ t * ht (co L G) := mul_le_mul_of_nonneg_left hF (Nat.cast_nonneg t)
  have w175679 : ht (co L G) ≤ (t : ℝ) * ht (co L G) := le_mul_of_one_le_left hH (by linarith)
  have w560598 : 10 * (t : ℝ) * (ht (co L G) + 1) ≤ w823203 * (ht (co L G) + 1) :=
    mul_le_mul_of_nonneg_right w601623 (by linarith)
  generalize ht (co L G) = H at hH w974735 htF w175679 w560598 ⊢
  have hA : ∀ a b, ht (x (a + b)) + ht (x (a - b)) ≤ 2 * ht (x a) + 2 * ht (x b) + 4 * (t * H + t) := by
    intro a b
    have h1 := w974735 a b
    rw [w451795] at h1
    linarith
  have hB0 : ∀ a, 4 * ht (x a) ≤ (t * H + t) + ht (x (a + a)) + ht (x 0) := by
    intro a
    have h1 := w800715 a
    rw [w339601, w451795, sub_self] at h1
    push_cast at h1
    linarith
  have w783849 : 2 * ht (x 0) ≤ t * H + t := by
    have h1 := hB0 0
    rw [add_zero] at h1
    linarith
  have hB : ∀ a b, 2 * ht (x a) + 2 * ht (x b) ≤ ht (x (a + b)) + ht (x (a - b)) + 4 * (t * H + t) := by
    intro a b
    have h1 := hA (a + b) (a - b)
    have e1 : a + b + (a - b) = a + a := by abel
    have e2 : a + b - (a - b) = b + b := by abel
    rw [e1, e2] at h1
    have h2 := hB0 a
    have h3 := hB0 b
    linarith
  have hneg : ∀ a b : T, a + -b = a - b ∧ a - -b = a + b := fun a b => ⟨by abel, by abel⟩
  obtain ⟨w087246, w105579⟩ := w914363 T (ht ∘ x) (4 * (t * H + t)) (fun a => (hk ι ι (x a) 0).1) (by
    intro a b
    have h1 := hA a b
    have h2 := hB a b
    have h3 := hA a (-b)
    have h4 := hB a (-b)
    rw [(hneg a b).1, (hneg a b).2] at h3 h4
    simp only [Function.comp_apply]
    rw [abs_le]
    constructor <;> linarith)
  refine ⟨w087246, fun a => ?_⟩
  have h1 := (abs_le.1 (w105579 a)).2
  simp only [Function.comp_apply] at h1
  have h2 := hB 0 a
  have h3 := hA 0 (-a)
  rw [(hneg 0 a).1, (hneg 0 a).2] at h3
  linarith

end w249175.P.w493961

theorem w249175.P.w309444 (w661475 : w249175.w573538) (hk : w249175.w678707) (w553964 : w249175.w062234) (w814753 : w249175.w435170) (w914363 : w249175.w665054) : w249175.w741569 := by
  intro ι T D _ _ _ k R β x ξ τ m L G e
  exact w249175.P.w493961.v537254 w661475 hk w553964 w814753 w914363 x L G m.le.1 e.w778835 e.cut
