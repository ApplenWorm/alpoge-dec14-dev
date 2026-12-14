module
public import P.M76318

@[expose] public section

noncomputable section

namespace w387988.w703637

open Finset

private theorem w121137 {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℤ) :
    MvPolynomial.finSuccEquiv ℚ n (f.map (Int.castRingHom ℚ)) =
      (MvPolynomial.finSuccEquiv ℤ n f).map (MvPolynomial.map (Int.castRingHom ℚ)) := by
  ext i m
  simp only [MvPolynomial.finSuccEquiv_coeff_coeff, Polynomial.coeff_map,
    MvPolynomial.coeff_map]

private theorem w840867 {n : ℕ} (q : MvPolynomial (Fin n) ℚ) :
    MvPolynomial.finSuccEquiv ℚ n (MvPolynomial.rename Fin.succ q) = Polynomial.C q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp, MvPolynomial.finSuccEquiv_X_succ]

private theorem w905555 {n : ℕ} (q : MvPolynomial (Fin n) ℚ)
    (h : IsUnit (MvPolynomial.rename Fin.succ q)) : IsUnit q := by
  simpa [MvPolynomial.killCompl_rename_app] using
    h.map (MvPolynomial.killCompl (R := ℚ) (Fin.succ_injective n))

private theorem w134611 {n : ℕ} (a b : Fin (n + 1) → ℤ) :
    #(Icc a b) = #(Icc (a 0) (b 0)) * #(Icc (Fin.tail a) (Fin.tail b)) := by
  rw [Pi.card_Icc, Pi.card_Icc, Fin.prod_univ_succ]
  rfl

private theorem w544174 {n : ℕ} (a b : Fin (n + 1) → ℤ)
    (P : (Fin n → ℤ) → Prop) [DecidablePred P] :
    #{x ∈ Icc a b | P (Fin.tail x)} ≤
      #(Icc (a 0) (b 0)) * #{y ∈ Icc (Fin.tail a) (Fin.tail b) | P y} := by
  rw [← card_product]
  refine le_trans (card_le_card ?_)
    (card_image_le (f := fun q : ℤ × (Fin n → ℤ) => (Fin.cons q.1 q.2 : Fin (n + 1) → ℤ)))
  intro x hx
  rw [mem_filter, mem_Icc] at hx
  rw [mem_image]
  refine ⟨(x 0, Fin.tail x), ?_, Fin.cons_self_tail x⟩
  simp only [mem_product, mem_Icc, mem_filter]
  exact ⟨⟨hx.1.1 0, hx.1.2 0⟩, ⟨fun i => hx.1.1 i.succ, fun i => hx.1.2 i.succ⟩, hx.2⟩

private theorem w532859 {n s d : ℕ} (G : Fin s → MvPolynomial (Fin (n + 1)) ℤ)
    (hG : w456105 G)
    (hd : ∀ i, (MvPolynomial.finSuccEquiv ℤ n (G i)).natDegree ≤ d) :
    w456105 (fun k : Fin (s * (d + 1)) =>
      (MvPolynomial.finSuccEquiv ℤ n (G (finProdFinEquiv.symm k).1)).coeff
        (finProdFinEquiv.symm k).2) := by
  intro q hq
  refine w905555 q (hG _ fun i => ?_)
  have hC : Polynomial.C q ∣
      (MvPolynomial.finSuccEquiv ℤ n (G i)).map (MvPolynomial.map (Int.castRingHom ℚ)) := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro j
    rw [Polynomial.coeff_map]
    by_cases hj : j ≤ d
    · simpa using hq (finProdFinEquiv (i, ⟨j, Nat.lt_succ_of_le hj⟩))
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hd i) (not_le.1 hj)),
        map_zero]
      exact dvd_zero _
  rw [← w121137, ← w840867] at hC
  exact (map_dvd_iff (MvPolynomial.finSuccEquiv ℚ n)).1 hC

private theorem w279324 {n e H : ℕ} (f : MvPolynomial (Fin (n + 1)) ℤ)
    (hf : w841495 e H f) (j : ℕ) : w841495 e H ((MvPolynomial.finSuccEquiv ℤ n f).coeff j) := by
  refine ⟨?_, fun m => ?_⟩
  · by_cases h : (MvPolynomial.finSuccEquiv ℤ n f).coeff j = 0
    · rw [h, MvPolynomial.totalDegree_zero]
      exact Nat.zero_le _
    · exact (Nat.le_add_right _ _).trans
        ((MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le f j h).trans hf.1)
  · rw [MvPolynomial.finSuccEquiv_coeff_coeff]
    exact hf.2 _

private theorem w596440 {n e H : ℕ}
    (f : MvPolynomial (Fin (n + 1)) ℤ) (hf : w841495 e H f) :
    (MvPolynomial.finSuccEquiv ℤ n f).natDegree ≤ e := by
  rw [MvPolynomial.natDegree_finSuccEquiv]
  exact (MvPolynomial.degreeOf_le_totalDegree f 0).trans hf.1

open scoped Classical in
theorem w066784 : w313160 := by
  intro w655704 w526700 n w213212 s G e H hG hsize a z hz X hX lo up w574495
  obtain ⟨_, R, hR, hsum, w585068⟩ := w655704 n s G e H hG hsize
  have hd : ∀ i, (MvPolynomial.finSuccEquiv ℤ n (G i)).natDegree ≤ e := fun i =>
    w596440 (G i) (hsize i)
  set c : Fin (s * (e + 1)) → MvPolynomial (Fin n) ℤ := fun k =>
    (MvPolynomial.finSuccEquiv ℤ n (G (finProdFinEquiv.symm k).1)).coeff
      (finProdFinEquiv.symm k).2
  have w579075 : ∀ k, w841495 e H (c k) := fun k => w279324 _ (hsize _) _
  have w285666 : (w957334 (n + 1) s e H a z : ℝ) =
      (w957334 n (s * (e + 1)) e H a z : ℝ) +
        (w425729 n (w986041 s e) (w599867 s n e H) a z : ℝ) := by
    rw [← Nat.cast_add]
    rfl
  have hX1 : (w957334 n (s * (e + 1)) e H a z : ℝ) ≤ X := by
    rw [w285666] at hX
    linarith [(Nat.cast_nonneg (w425729 n (w986041 s e) (w599867 s n e H) a z) :
      (0 : ℝ) ≤ _)]
  have hX2 : (w425729 n (w986041 s e) (w599867 s n e H) a z : ℝ) ≤ X := by
    rw [w285666] at hX
    linarith [(Nat.cast_nonneg (w957334 n (s * (e + 1)) e H a z) : (0 : ℝ) ≤ _)]
  have w960536 : w915541 X (1 / ((a : ℝ) + 1)) (Fin.tail lo) (Fin.tail up) := fun i => w574495 i.succ
  set A := {x ∈ Icc lo up | (fun y : Fin n → ℤ => ∃ p : ℕ, p.Prime ∧ z < p ∧
    ∀ k, (p : ℤ) ∣ MvPolynomial.eval y (c k)) (Fin.tail x)}
  set B : Fin s → Finset (Fin (n + 1) → ℤ) := fun i => {x ∈ Icc lo up | ∃ p : ℕ, p.Prime ∧
    z < p ∧ (p : ℤ) ∣ MvPolynomial.eval (Fin.tail x) R ∧
    (∃ j, ¬ (p : ℤ) ∣
      MvPolynomial.eval (Fin.tail x) ((MvPolynomial.finSuccEquiv ℤ n (G i)).coeff j)) ∧
    (p : ℤ) ∣ MvPolynomial.eval x (G i)}
  have hcover : {x ∈ Icc lo up | ∃ p : ℕ, p.Prime ∧ z < p ∧
      ∀ i, (p : ℤ) ∣ MvPolynomial.eval x (G i)} ⊆ A ∪ univ.biUnion B := by
    intro x hx
    rw [mem_filter] at hx
    obtain ⟨hxB, p, hp, w042980, w157548⟩ := hx
    by_cases w264725 : ∀ k, (p : ℤ) ∣ MvPolynomial.eval (Fin.tail x) (c k)
    · exact mem_union_left _ (mem_filter.2 ⟨hxB, p, hp, w042980, w264725⟩)
    · obtain ⟨k, hk⟩ := not_forall.1 w264725
      have w593010 : MvPolynomial.eval x (MvPolynomial.rename Fin.succ R) =
          MvPolynomial.eval (Fin.tail x) R := by
        rw [MvPolynomial.eval_rename]
        rfl
      have w396071 : (p : ℤ) ∣ MvPolynomial.eval (Fin.tail x) R := by
        rw [← w593010, ← hsum, map_sum]
        exact dvd_sum fun i _ => by
          rw [map_mul]
          exact dvd_mul_of_dvd_right (w157548 i) _
      refine mem_union_right _ (mem_biUnion.2 ⟨(finProdFinEquiv.symm k).1, mem_univ _, ?_⟩)
      exact mem_filter.2 ⟨hxB, p, hp, w042980, w396071, ⟨_, hk⟩, w157548 _⟩
  have hA : (#A : ℝ) ≤ #(Icc (lo 0) (up 0)) *
      ((w707188 n (s * (e + 1)) e H a : ℝ) / z * #(Icc (Fin.tail lo) (Fin.tail up))) := by
    have h1 := w544174 lo up (fun y : Fin n → ℤ => ∃ p : ℕ, p.Prime ∧ z < p ∧
      ∀ k, (p : ℤ) ∣ MvPolynomial.eval y (c k))
    have h2 := w213212 (s * (e + 1)) c e H (w532859 G hG hd) w579075 a z hz X hX1
      _ _ w960536
    unfold w505408 at h2
    calc (#A : ℝ) ≤ (#(Icc (lo 0) (up 0)) : ℝ) *
          (#{y ∈ Icc (Fin.tail lo) (Fin.tail up) | ∃ p : ℕ, p.Prime ∧ z < p ∧
            ∀ k, (p : ℤ) ∣ MvPolynomial.eval y (c k)} : ℕ) := by exact_mod_cast h1
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  have hB : ∀ i, (#(B i) : ℝ) ≤
      (w558849 n (w986041 s e) (w599867 s n e H) e a : ℝ) / z * #(Icc lo up) :=
    fun i => w526700 n R (G i) (w986041 s e) (w599867 s n e H) e hR w585068 (hsize i).1
      a z hz X hX2 lo up w574495
  unfold w505408
  have hcard : (#{x ∈ Icc lo up | ∃ p : ℕ, p.Prime ∧ z < p ∧
      ∀ i, (p : ℤ) ∣ MvPolynomial.eval x (G i)} : ℝ) ≤ #A + ∑ i, (#(B i) : ℝ) := by
    have := (card_le_card hcover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
    exact_mod_cast this
  have w046396 : (#(Icc lo up) : ℝ) =
      #(Icc (lo 0) (up 0)) * #(Icc (Fin.tail lo) (Fin.tail up)) := by
    rw [w134611]
    push_cast
    ring
  have hconst : (w707188 (n + 1) s e H a : ℝ) =
      (w707188 n (s * (e + 1)) e H a : ℝ) +
        s * (w558849 n (w986041 s e) (w599867 s n e H) e a : ℝ) := by
    rw [← Nat.cast_mul, ← Nat.cast_add]
    rfl
  calc _ ≤ (#A : ℝ) + ∑ i, (#(B i) : ℝ) := hcard
    _ ≤ (w707188 n (s * (e + 1)) e H a : ℝ) / z * #(Icc lo up) +
        ∑ _i : Fin s,
          (w558849 n (w986041 s e) (w599867 s n e H) e a : ℝ) / z * #(Icc lo up) := by
        refine add_le_add (hA.trans (le_of_eq ?_)) (sum_le_sum fun i _ => hB i)
        rw [w046396]
        ring
    _ = (w707188 (n + 1) s e H a : ℝ) / z * #(Icc lo up) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hconst]
        ring

end w387988.w703637
