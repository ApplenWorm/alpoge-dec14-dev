module
public import P.M88718

@[expose] public section

noncomputable section
namespace w439130.v648205.w626428
open MvPolynomial
open scoped Polynomial

namespace w835761

def w129736 (D : ℕ) (G : w260135) : Prop := ∀ m ∈ G.support, m 0 + m 1 ≤ D

def w558185 (n : ℕ) (G : w260135) : ℚ[X] :=
  ∑ m ∈ G.support.filter (fun m => m 0 + m 1 = n), Polynomial.monomial (m 0) (G.coeff m)

def slice (w : ℝ) (G : w260135) : ℝ[X] := aeval ![Polynomial.C w * Polynomial.X, Polynomial.X] G

def w075582 (v : ℝ) (G : w260135) : ℝ[X] := aeval ![Polynomial.X, Polynomial.C v] G

theorem w767091 (m : Fin 2 →₀ ℕ) : m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
  ext i; fin_cases i <;> simp

theorem w129736.mono {D D' : ℕ} {G : w260135} (h : w129736 D G) (hD : D ≤ D') : w129736 D' G :=
  fun m hm => (h m hm).trans hD

theorem w264229 (n j : ℕ) (G : w260135) : (w558185 n G).coeff j =
    if j ≤ n then G.coeff (Finsupp.single 0 j + Finsupp.single 1 (n - j)) else 0 := by
  classical
  simp only [w558185, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single (Finsupp.single 0 j + Finsupp.single 1 (n - j))]
    · simp
    · intro m hm w713276
      rw [Finset.mem_filter] at hm
      have hj : m 0 ≠ j := fun hj => w713276 (by rw [w767091 m, hj, show m 1 = n - j by omega])
      simp only [hj, ↓reduceIte]
    · intro hnot
      rw [Finset.mem_filter, not_and_or] at hnot
      rcases hnot with hnot | hnot
      · rw [notMem_support_iff.1 hnot]; simp
      · exact (hnot (by simp; omega)).elim
  · refine Finset.sum_eq_zero fun m hm => ?_
    rw [Finset.mem_filter] at hm
    have hj : m 0 ≠ j := by omega
    simp only [hj, ↓reduceIte]

theorem w140484 {D n : ℕ} {G : w260135} (h : w129736 D G) (hn : D < n) : w558185 n G = 0 :=
  Finset.sum_eq_zero fun m hm => by
    rw [Finset.mem_filter] at hm
    exact absurd (h m hm.1) (by omega)

theorem w014150 (n : ℕ) (G : w260135) :
    w558185 n (pderiv 0 G) = Polynomial.derivative (w558185 (n + 1) G) := by
  ext j
  rw [Polynomial.coeff_derivative, w264229, w264229, coeff_pderiv]
  by_cases h : j ≤ n
  · have h' : j + 1 ≤ n + 1 := by omega
    simp only [h, h', ↓reduceIte]
    have e : Finsupp.single (0 : Fin 2) j + Finsupp.single 1 (n - j) + Finsupp.single 0 1 =
        Finsupp.single 0 (j + 1) + Finsupp.single 1 (n + 1 - (j + 1)) := by
      ext i; fin_cases i <;> simp
    rw [e]
    simp
  · have h' : ¬ j + 1 ≤ n + 1 := by omega
    simp only [h, h', ↓reduceIte, zero_mul]

theorem w654407 (j : ℕ) : ∀ (n : ℕ) (G : w260135),
    w558185 n ((pderiv 0)^[j] G) = Polynomial.derivative^[j] (w558185 (n + j) G) := by
  induction j with
  | zero => intro n G; rfl
  | succ j ih =>
    intro n G
    rw [Function.iterate_succ_apply, ih, w014150, ← Function.iterate_succ_apply,
      show n + j + 1 = n + (j + 1) by omega]

theorem w578972 {D : ℕ} {G : w260135} (h : w129736 (D + 1) G) : w129736 D (pderiv 0 G) := by
  intro m hm
  rw [mem_support_iff, coeff_pderiv] at hm
  have := h _ (mem_support_iff.2 (left_ne_zero_of_mul hm))
  simp at this
  omega

theorem w896469 (j : ℕ) :
    ∀ {D : ℕ} {G : w260135}, w129736 (D + j) G → w129736 D ((pderiv 0)^[j] G) := by
  induction j with
  | zero => intro D G h; exact h
  | succ j ih =>
    intro D G h
    rw [Function.iterate_succ_apply']
    exact w578972 (ih (by rwa [show D + 1 + j = D + (j + 1) by omega]))

theorem w363425 (x : Fin 2 → ℝ[X]) (v : ℝ) (G : w260135) :
    (aeval x G).eval v = aeval (fun i => (x i).eval v) G := by
  induction G using MvPolynomial.induction_on with
  | C c => simp [Polynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem w328206 (w v : ℝ) (G : w260135) : (slice w G).eval v = aeval ![w * v, v] G := by
  rw [slice, w363425]
  congr 1
  ext i; fin_cases i <;> simp

theorem w823874 (u v : ℝ) (G : w260135) : (w075582 v G).eval u = aeval ![u, v] G := by
  rw [w075582, w363425]
  congr 1
  ext i; fin_cases i <;> simp

theorem w673128 (w : ℝ) (n : ℕ) (G : w260135) :
    (slice w G).coeff n = Polynomial.aeval w (w558185 n G) := by
  classical
  conv_lhs => rw [slice, G.as_sum]
  simp only [map_sum, aeval_monomial, Polynomial.finsetSum_coeff, w558185, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow,
    ← Polynomial.C_pow, Polynomial.algebraMap_apply]
  rw [show Polynomial.C (algebraMap ℚ ℝ (G.coeff m)) * (Polynomial.C (w ^ m 0) *
      Polynomial.X ^ m 0 * Polynomial.X ^ m 1) =
      Polynomial.C (algebraMap ℚ ℝ (G.coeff m) * w ^ m 0) * Polynomial.X ^ (m 0 + m 1) by
    rw [Polynomial.C_mul, pow_add]; ring]
  rw [Polynomial.coeff_C_mul_X_pow]
  by_cases h : m 0 + m 1 = n
  · simp [h, Polynomial.aeval_monomial]
  · simp [h, Ne.symm h]

theorem w855804 {D : ℕ} {G : w260135} (h : w129736 D G) (w : ℝ) : (slice w G).natDegree ≤ D :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun n hn => by
    rw [w673128, w140484 h hn, map_zero]

theorem w998849 {D : ℕ} {G : w260135} (h : w129736 D G) (v : ℝ) :
    (w075582 v G).natDegree ≤ D := by
  classical
  rw [w075582, G.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← Polynomial.C_pow,
    Polynomial.algebraMap_apply]
  rw [show Polynomial.C (algebraMap ℚ ℝ (G.coeff m)) *
        (Polynomial.X ^ m 0 * Polynomial.C (v ^ m 1)) =
      Polynomial.C (algebraMap ℚ ℝ (G.coeff m) * v ^ m 1) * Polynomial.X ^ m 0 by
    rw [Polynomial.C_mul]; ring]
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ((Nat.le_add_right _ _).trans (h m hm))

theorem w958673 (v : ℝ) (G : w260135) :
    Polynomial.derivative (w075582 v G) = w075582 v (pderiv 0 G) := by
  induction G using MvPolynomial.induction_on with
  | C c => simp [w075582, Polynomial.algebraMap_apply]
  | add p q hp hq => simp only [w075582, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [w075582, map_mul, aeval_X, Polynomial.derivative_mul, Derivation.leibniz,
      smul_eq_mul, map_add] at hp ⊢
    rw [hp]
    fin_cases i <;> simp [pderiv_X] <;> ring

theorem w641563 (v : ℝ) (j : ℕ) (G : w260135) :
    Polynomial.derivative^[j] (w075582 v G) = w075582 v ((pderiv 0)^[j] G) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, w958673, Function.iterate_succ_apply']

theorem w969352 (P : ℝ[X]) (M : ℕ) (hM : P.natDegree < M) (x s : ℝ) :
    P.eval (x + s) = ∑ i ∈ Finset.range M, (Polynomial.hasseDeriv i P).eval x * s ^ i := by
  rw [add_comm, ← Polynomial.taylor_eval,
    Polynomial.eval_eq_sum_range' (by rwa [Polynomial.natDegree_taylor])]
  simp [Polynomial.taylor_coeff]

theorem w976166 (P : ℝ[X]) (i : ℕ) (x : ℝ) :
    |(Polynomial.hasseDeriv i P).eval x| ≤ |(Polynomial.derivative^[i] P).eval x| := by
  have h := congrFun (Polynomial.factorial_smul_hasseDeriv (R := ℝ) (k := i)) P
  rw [LinearMap.smul_apply] at h
  rw [← h, Polynomial.eval_smul, nsmul_eq_mul, abs_mul, Nat.abs_cast]
  exact le_mul_of_one_le_left (abs_nonneg _)
    (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero i))

theorem w376017 (p : ℝ[X]) (k : ℕ) (hp : p.natDegree ≤ k) (v : ℝ) (w573381 : 1 ≤ v) :
    |p.eval v| ≤ (∑ i ∈ Finset.range (k + 1), |p.coeff i|) * v ^ k := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_pow, abs_of_pos (by linarith : (0 : ℝ) < v)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ w573381 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))) (abs_nonneg _)

theorem w381684 (f : w260135) (D j : ℕ) (hj : j ≤ D) (w : ℝ) :
    (slice w ((pderiv 0)^[j] f)).coeff (D - j) =
      (Polynomial.derivative^[j] ((w558185 D f).map (algebraMap ℚ ℝ))).eval w := by
  rw [w673128, w654407, Nat.sub_add_cancel hj, Polynomial.iterate_derivative_map,
    Polynomial.eval_map_algebraMap]

theorem w461183 (f : w260135) (k : ℕ) (a : ℝ) (hk : 1 ≤ k) (hf : w129736 (2 * k + 1) f)
    (hm : ((w558185 (2 * k + 1) f).map (algebraMap ℚ ℝ)).rootMultiplicity a = k) :
    ∃ b K : ℝ, ∀ v : ℝ, 1 ≤ v → |aeval ![a * v + b, v] ((pderiv 0)^[k - 1] f)| ≤ K * v ^ k := by
  generalize hE : (w558185 (2 * k + 1) f).map (algebraMap ℚ ℝ) = E at hm
  have w076856 : E ≠ 0 := by
    intro h
    rw [h, Polynomial.rootMultiplicity_zero] at hm
    omega
  generalize hg : (pderiv 0)^[k - 1] f = g
  have hgi : ∀ i, (pderiv 0)^[i] g = (pderiv 0)^[i + (k - 1)] f := fun i => by
    rw [← hg, Function.iterate_add_apply]
  have w795580 : ∀ i, w129736 (k + 2 - i) ((pderiv 0)^[i] g) := fun i => by
    rw [hgi]
    exact w896469 _ (hf.mono (by omega))
  have hpg : pderiv 0 g = (pderiv 0)^[k] f :=
    calc pderiv 0 g = (pderiv 0)^[1] g := rfl
      _ = (pderiv 0)^[k] f := by rw [hgi, show 1 + (k - 1) = k by omega]
  have h0 : (slice a g).coeff (k + 2) = 0 := by
    have := w381684 f (2 * k + 1) (k - 1) (by omega) a
    rw [show 2 * k + 1 - (k - 1) = k + 2 by omega, hE, hg] at this
    rw [this]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by rw [hm]; omega)
  have h1 : (slice a (pderiv 0 g)).coeff (k + 1) ≠ 0 := by
    have := w381684 f (2 * k + 1) k (by omega) a
    rw [show 2 * k + 1 - k = k + 1 by omega, hE, ← hpg] at this
    rw [this]
    have e1 := Polynomial.eval_iterate_derivative_rootMultiplicity (p := E) (t := a)
    have e2 := Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero a w076856
    rw [hm] at e1 e2
    rw [e1, nsmul_eq_mul]
    exact mul_ne_zero (by positivity) e2
  have w579870 : (slice a g).natDegree ≤ k + 2 := w855804 (w795580 0) a
  have w110546 : (slice a (pderiv 0 g)).natDegree ≤ k + 1 :=
    w855804 (by simpa using w795580 1) a
  obtain ⟨b, hb⟩ : ∃ b : ℝ,
      (slice a g).coeff (k + 1) + b * (slice a (pderiv 0 g)).coeff (k + 1) = 0 :=
    ⟨-(slice a g).coeff (k + 1) / (slice a (pderiv 0 g)).coeff (k + 1), by
      rw [div_mul_cancel₀ _ h1]; ring⟩
  have hq : (slice a g + Polynomial.C b * slice a (pderiv 0 g)).natDegree ≤ k := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun n hn => ?_
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul]
    rcases (show n = k + 1 ∨ n = k + 2 ∨ k + 2 < n by omega) with rfl | rfl | hn'
    · exact hb
    · rw [h0, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, add_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, add_zero]
  refine ⟨b,
      (∑ i ∈ Finset.range (k + 1),
          |(slice a g + Polynomial.C b * slice a (pderiv 0 g)).coeff i|) +
      ∑ i ∈ Finset.range (k + 1),
        (∑ j ∈ Finset.range (k + 1), |(slice a ((pderiv 0)^[i + 2] g)).coeff j|) * |b| ^ (i + 2),
      fun v w573381 => ?_⟩
  have hP : (w075582 v g).natDegree < k + 1 + 1 + 1 :=
    (w998849 (w795580 0) v).trans_lt (by omega)
  have hF0 : (w075582 v g).eval (a * v) = (slice a g).eval v := by rw [w823874, w328206]
  have w203289 : (Polynomial.derivative (w075582 v g)).eval (a * v) = (slice a (pderiv 0 g)).eval v := by
    rw [w958673, w823874, w328206]
  have hFi : ∀ i, |(Polynomial.hasseDeriv (i + 1 + 1) (w075582 v g)).eval (a * v) * b ^ (i + 1 + 1)| ≤
      (∑ j ∈ Finset.range (k + 1), |(slice a ((pderiv 0)^[i + 2] g)).coeff j|) * |b| ^ (i + 2) *
        v ^ k := by
    intro i
    have e : (Polynomial.derivative^[i + 1 + 1] (w075582 v g)).eval (a * v) =
        (slice a ((pderiv 0)^[i + 2] g)).eval v := by
      rw [w641563, w823874, w328206]
    have hs := w376017 (slice a ((pderiv 0)^[i + 2] g)) k
      (w855804 ((w795580 (i + 2)).mono (by omega)) a) v w573381
    rw [abs_mul, abs_pow]
    calc _ ≤ |(Polynomial.derivative^[i + 1 + 1] (w075582 v g)).eval (a * v)| * |b| ^ (i + 1 + 1) :=
          mul_le_mul_of_nonneg_right (w976166 _ _ _) (by positivity)
      _ = |(slice a ((pderiv 0)^[i + 2] g)).eval v| * |b| ^ (i + 2) := by rw [e]
      _ ≤ (∑ j ∈ Finset.range (k + 1), |(slice a ((pderiv 0)^[i + 2] g)).coeff j|) * v ^ k *
            |b| ^ (i + 2) := mul_le_mul_of_nonneg_right hs (by positivity)
      _ = _ := by ring
  have hqv := w376017 _ k hq v w573381
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at hqv
  rw [← w823874, w969352 _ _ hP,
    Finset.sum_range_succ', Finset.sum_range_succ', zero_add, pow_one, pow_zero, mul_one,
    Polynomial.hasseDeriv_one, Polynomial.hasseDeriv_zero, LinearMap.id_apply, w203289, hF0, add_assoc,
    show ∀ x y : ℝ, x * b + y = y + b * x from fun x y => by ring]
  have hS := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i (_ : i ∈ Finset.range (k + 1)) => hFi i)
  refine (abs_add_le _ _).trans ?_
  rw [← Finset.sum_mul] at hS
  rw [add_mul]
  linarith

end w835761
end w439130.v648205.w626428
