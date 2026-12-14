import P.M61093

noncomputable section
namespace w403962.w180618.w683542
open w439130
open D Polynomial

variable {F : Type} [Field F]

section Helpers
variable [NumberField F]
open NumberField Height

private lemma w324144 (x : F) : 0 ≤ w351061.ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma w060849 (x y : F) : w351061.ht (x * y) ≤ w351061.ht x + w351061.ht y := by
  unfold w351061.ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right (logHeight₁_mul_le x y) (Nat.cast_nonneg _)

private lemma w609513 (x : F) : w351061.ht x⁻¹ = w351061.ht x := by
  unfold w351061.ht
  rw [logHeight₁_inv]

private lemma w596917 (x : F) (n : ℕ) : w351061.ht (x ^ n) = n * w351061.ht x := by
  unfold w351061.ht
  rw [logHeight₁_pow, mul_div_assoc]

private lemma w803003 {α : Type*} (s : Finset α) (x : α → F) :
    w351061.ht (∑ a ∈ s, x a) ≤ Real.log s.card + ∑ a ∈ s, w351061.ht (x a) := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have w731930 : ((totalWeight F : ℕ) : ℝ) = Module.finrank ℚ F := by
    exact_mod_cast totalWeight_eq_finrank F
  have h := logHeight₁_sum_le s x
  rw [w731930] at h
  unfold w351061.ht
  rw [← Finset.sum_div, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

private lemma w055666 (n : ℕ) : Real.log n ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n by exact_mod_cast hn)
    linarith

private lemma w229109 (n : ℕ) : w351061.ht (n : F) ≤ Real.log n := by
  have h := w803003 (Finset.range n) (fun _ => (1 : F))
  have h1 : w351061.ht (1 : F) = 0 := by simp [w351061.ht]
  simpa [h1] using h

private lemma w772491 (m j : ℕ) : w351061.ht ((m.choose j : ℕ) : F) ≤ m := by
  refine (w229109 _).trans ?_
  rcases Nat.eq_zero_or_pos (m.choose j) with h | h
  · rw [h]; simp
  · have h2 : ((m.choose j : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.choose_le_two_pow m j
    have h3 := Real.log_le_log (by exact_mod_cast h) h2
    rw [Real.log_pow] at h3
    have h4 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    have h5 : (m : ℝ) * Real.log 2 ≤ m * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith

end Helpers

private lemma w473621 {N : ℕ} {G : MvPolynomial (Fin 3) F} (hH : G.IsHomogeneous N)
    {m : Fin 3 →₀ ℕ}
    (hm : m ∈ G.support) : m 0 + m 1 + m 2 = N := by
  have h := hH (MvPolynomial.mem_support_iff.mp hm)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun i => by simp)] at h
  simpa [Fin.sum_univ_three] using h

private lemma w797177 {N : ℕ} {G : MvPolynomial (Fin 3) F} (hH : G.IsHomogeneous N) :
    G.support.card ≤ (N + 1) ^ 2 := by
  classical
  have : G.support.card ≤ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun m => (m 0, m 2)) (by
      intro m hm
      have := w473621 hH hm
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio]
      omega) (by
      intro m hm m' hm' h
      have h1 := w473621 hH hm
      have h2 := w473621 hH hm'
      simp only [Prod.mk.injEq] at h
      ext i
      fin_cases i
      exacts [h.1, show m 1 = m' 1 by omega, h.2])
  simpa [Finset.card_product, sq] using this

private lemma w628234 {R : Type*} [CommSemiring R] (x y : R) {n N : ℕ} (hn : n ≤ N) :
    (x + y) ^ n = ∑ j ∈ Finset.range (N + 1), x ^ j * y ^ (n - j) * (n.choose j : R) := by
  rw [add_pow]
  refine Finset.sum_subset (fun j hj => ?_) (fun j _ hj => ?_)
  · simp only [Finset.mem_range] at hj ⊢
    omega
  · simp only [Finset.mem_range, not_lt] at hj
    simp [Nat.choose_eq_zero_of_lt (show n < j by omega)]

private lemma w762310 (j k : ℕ) (a : F) :
    MvPolynomial.monomial (Finsupp.single 0 j + Finsupp.single 1 k) a =
      MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ j * MvPolynomial.X 1 ^ k := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one, mul_one]

private lemma w832435 {N : ℕ} {G : MvPolynomial (Fin 3) F} (hH : G.IsHomogeneous N) (u v : F) :
    w667821 u v G = ∑ t ∈ G.support ×ˢ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)),
      Polynomial.monomial (N - t.2.1 - t.2.2)
        (MvPolynomial.monomial (Finsupp.single 0 t.2.1 + Finsupp.single 1 t.2.2)
          (G.coeff t.1 * (((t.1 0).choose t.2.1 :
              F) * u ^ (t.1 0 - t.2.1) * ((t.1 2).choose t.2.2 : F) *
            v ^ (t.1 2 - t.2.2)))) := by
  classical
  conv_lhs => rw [G.as_sum]
  rw [map_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd := w473621 hH hm
  rw [w667821, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
      Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
  rw [w628234 _ _ (show m 0 ≤ N by omega), w628234 _ _ (show m 2 ≤ N by omega),
    Finset.sum_product]
  rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hj : j ≤ m 0
  · by_cases hk : k ≤ m 2
    · have he : N - j - k = (m 0 - j) + m 1 + (m 2 - k) := by omega
      rw [he, w762310, ← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, map_mul, map_pow,
          map_natCast,
        pow_add, mul_pow]
      ring
    · simp [Nat.choose_eq_zero_of_lt (show m 2 < k by omega)]
  · simp [Nat.choose_eq_zero_of_lt (show m 0 < j by omega)]

private lemma w498586 [NumberField F] {ι : Type*} (T : Finset ι) (e : ι → ℕ) (f : ι → Fin 2 →₀ ℕ)
    (a : ι → F) (c : F) (P : Finset (ℕ × (Fin 2 →₀ ℕ))) (w246785 : ∀ t ∈ T, (e t, f t) ∈ P) :
    v152075 (Polynomial.C (MvPolynomial.C c) *
             ∑ t ∈ T, Polynomial.monomial (e t) (MvPolynomial.monomial (f t) (a t))) ≤
      P.card * w351061.ht c + ∑ t ∈ T, w351061.ht (a t) + T.card := by
  classical
  set H := Polynomial.C (MvPolynomial.C c) *
    ∑ t ∈ T, Polynomial.monomial (e t) (MvPolynomial.monomial (f t) (a t)) with hH
  have hcoeff : ∀ p : ℕ × (Fin 2 →₀ ℕ), (H.coeff p.1).coeff p.2 = c * ∑ t ∈ T with (e t, f t) = p,
      a t := by
    intro p
    rw [hH, Polynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, Polynomial.finsetSum_coeff,
      MvPolynomial.coeff_sum, Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Polynomial.coeff_monomial]
    by_cases h1 : e t = p.1 <;> by_cases h2 : f t = p.2 <;>
      simp [h1, h2, MvPolynomial.coeff_monomial, Prod.ext_iff]
  have hp : ∀ p : ℕ × (Fin 2 →₀ ℕ), w351061.ht ((H.coeff p.1).coeff p.2) ≤
      w351061.ht c + ∑ t ∈ T with (e t, f t) = p, (w351061.ht (a t) + 1) := by
    intro p
    rw [hcoeff]
    refine (w060849 _ _).trans ?_
    have h := w803003 (T.filter fun t => (e t, f t) = p) a
    have hl := w055666 (T.filter fun t => (e t, f t) = p).card
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  have hsub : ∀ x ∈ H.support.sigma (fun i => (H.coeff i).support), (x.1, x.2) ∈ P := by
    intro x hx
    rw [Finset.mem_sigma, Polynomial.mem_support_iff, MvPolynomial.mem_support_iff] at hx
    have h' : (H.coeff (x.1, x.2).1).coeff (x.1, x.2).2 ≠ 0 := hx.2
    rw [hcoeff] at h'
    obtain ⟨t, ht, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h')
    rw [Finset.mem_filter] at ht
    rw [← ht.2]
    exact w246785 t ht.1
  have w423081 := Finset.sum_fiberwise_of_maps_to (g := fun t => (e t, f t)) w246785
      (fun t => w351061.ht (a t) + 1)
  calc v152075 H = ∑ x ∈ H.support.sigma (fun i => (H.coeff i).support),
        w351061.ht ((H.coeff x.1).coeff x.2) := by
        simp only [D.v152075, D.v088786]
        rw [Finset.sum_sigma]
    _ = ∑ p ∈ (H.support.sigma fun i => (H.coeff i).support).image (fun x => (x.1, x.2)),
          w351061.ht ((H.coeff p.1).coeff p.2) := by
        rw [Finset.sum_image]
        intro x _ y _ hxy
        simp only [Prod.mk.injEq] at hxy
        exact Sigma.ext hxy.1 (heq_of_eq hxy.2)
    _ ≤ ∑ p ∈ P, w351061.ht ((H.coeff p.1).coeff p.2) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun _ _ _ => w324144 _)
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
        exact hsub x hx
    _ ≤ ∑ p ∈ P, (w351061.ht c + ∑ t ∈ T with (e t, f t) = p, (w351061.ht (a t) + 1)) :=
        Finset.sum_le_sum fun p _ => hp p
    _ = P.card * w351061.ht c + ∑ t ∈ T, (w351061.ht (a t) + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, w423081]
    _ = P.card * w351061.ht c + ∑ t ∈ T, w351061.ht (a t) + T.card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        ring

theorem w593523 [NumberField F] {N : ℕ} {G : MvPolynomial (Fin 3) F} (hH : G.IsHomogeneous N)
    {u v : ℕ}
    (hu : u ≤ N) (w573381 : v ≤ N) : v152075 (w043798 G u v) ≤ 6 * (N + 1) ^ 6 * (1 + v088786 G) := by
  classical
  set c : F := MvPolynomial.eval ![(u : F), 1, (v : F)] G with hc
  obtain ⟨T, hT⟩ : ∃ T : Finset ((Fin 3 →₀ ℕ) × ℕ × ℕ),
      T = G.support ×ˢ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)) := ⟨_, rfl⟩
  obtain ⟨P, w799076⟩ : ∃ P : Finset (ℕ × (Fin 2 →₀ ℕ)), P =
      (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).image
      (fun q => (N - q.1 - q.2, Finsupp.single 0 q.1 + Finsupp.single 1 q.2)) := ⟨_, rfl⟩
  have w246785 : ∀ t ∈ T, (N - t.2.1 - t.2.2, Finsupp.single 0 t.2.1 + Finsupp.single 1 t.2.2) ∈ P := by
    intro t ht
    rw [hT] at ht
    rw [w799076]
    exact Finset.mem_image.mpr ⟨t.2, (Finset.mem_product.mp ht).2, rfl⟩
  have key := w498586 T (fun t => N - t.2.1 - t.2.2)
      (fun t => Finsupp.single 0 t.2.1 + Finsupp.single 1 t.2.2)
    (fun t => G.coeff t.1 * (((t.1 0).choose t.2.1 : F) * (u : F) ^ (t.1 0 - t.2.1) *
      ((t.1 2).choose t.2.2 : F) * (v : F) ^ (t.1 2 - t.2.2))) c⁻¹ P w246785
  rw [w043798, w832435 hH, ← hT]
  refine key.trans ?_
  rw [w609513]
  have hS : (G.support.card : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by exact_mod_cast w797177 hH
  have hPc : (P.card : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by
    have : P.card ≤ (N + 1) ^ 2 := by
      rw [w799076]
      exact Finset.card_image_le.trans (by simp [Finset.card_product, sq])
    exact_mod_cast this
  have w236722 : (T.card : ℝ) = G.support.card * ((N : ℝ) + 1) ^ 2 := by
    rw [hT, Finset.card_product, Finset.card_product, Finset.card_range]
    push_cast
    ring
  have hu' : w351061.ht (u : F) ≤ N :=
    (w229109 u).trans ((w055666 u).trans (by exact_mod_cast hu))
  have hv' : w351061.ht (v : F) ≤ N :=
    (w229109 v).trans ((w055666 v).trans (by exact_mod_cast w573381))
  have hP0 : 0 ≤ v088786 G := Finset.sum_nonneg fun m _ => w324144 _
  have w077374 : v088786 G = ∑ m ∈ G.support, w351061.ht (G.coeff m) := rfl
  have w467374 : c = ∑ m ∈ G.support, G.coeff m * ((u : F) ^ m 0 * (v : F) ^ m 2) := by
    rw [hc, MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Fin.prod_univ_three]
    simp
  have hc_le : w351061.ht c ≤ G.support.card + v088786 G + G.support.card * ((N : ℝ) * N) := by
    rw [w467374]
    refine (w803003 _ _).trans ?_
    have h1 := w055666 G.support.card
    have h2 : ∑ m ∈ G.support, w351061.ht (G.coeff m * ((u : F) ^ m 0 * (v : F) ^ m 2)) ≤
        ∑ m ∈ G.support, (w351061.ht (G.coeff m) + (N : ℝ) * N) := by
      refine Finset.sum_le_sum fun m hm => (w060849 _ _).trans ?_
      have hd := w473621 hH hm
      have e1 := w060849 ((u : F) ^ m 0) ((v : F) ^ m 2)
      rw [w596917, w596917] at e1
      have p1 : ((m 0 : ℕ) : ℝ) * w351061.ht (u : F) ≤ (m 0 : ℝ) * N :=
        mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg _)
      have p2 : ((m 2 : ℕ) : ℝ) * w351061.ht (v : F) ≤ (m 2 : ℝ) * N :=
        mul_le_mul_of_nonneg_left hv' (Nat.cast_nonneg _)
      have w042049 : ((m 0 : ℝ) + m 2) * N ≤ (N : ℝ) * N :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : m 0 + m 2 ≤ N))
            (Nat.cast_nonneg _)
      nlinarith
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h2
    linarith
  have hc0 := w324144 c
  have hat : ∀ t ∈ T, w351061.ht (G.coeff t.1 * (((t.1 0).choose t.2.1 : F) * (u :
      F) ^ (t.1 0 - t.2.1) *
      ((t.1 2).choose t.2.2 : F) * (v : F) ^ (t.1 2 - t.2.2))) ≤
          w351061.ht (G.coeff t.1) + ((N : ℝ) + N * N) := by
    intro t ht
    rw [hT] at ht
    have hm : t.1 ∈ G.support := (Finset.mem_product.mp ht).1
    have hd := w473621 hH hm
    have e1 := w060849 (G.coeff t.1) (((t.1 0).choose t.2.1 : F) * (u : F) ^ (t.1 0 - t.2.1) *
      ((t.1 2).choose t.2.2 : F) * (v : F) ^ (t.1 2 - t.2.2))
    have e2 := w060849 (((t.1 0).choose t.2.1 : F) * (u : F) ^ (t.1 0 - t.2.1) *
      ((t.1 2).choose t.2.2 : F)) ((v : F) ^ (t.1 2 - t.2.2))
    have w694113 := w060849 (((t.1 0).choose t.2.1 : F) * (u : F) ^ (t.1 0 - t.2.1))
        ((t.1 2).choose t.2.2 : F)
    have w033666 := w060849 ((t.1 0).choose t.2.1 : F) ((u : F) ^ (t.1 0 - t.2.1))
    have c1 : w351061.ht ((t.1 0).choose t.2.1 : F) ≤ t.1 0 := w772491 _ _
    have c2 : w351061.ht ((t.1 2).choose t.2.2 : F) ≤ t.1 2 := w772491 _ _
    rw [w596917] at e2 w033666
    have p1 : ((t.1 0 - t.2.1 : ℕ) : ℝ) * w351061.ht (u : F) ≤ (t.1 0 : ℝ) * N :=
      mul_le_mul (by exact_mod_cast Nat.sub_le _ _) hu' (w324144 _) (Nat.cast_nonneg _)
    have p2 : ((t.1 2 - t.2.2 : ℕ) : ℝ) * w351061.ht (v : F) ≤ (t.1 2 : ℝ) * N :=
      mul_le_mul (by exact_mod_cast Nat.sub_le _ _) hv' (w324144 _) (Nat.cast_nonneg _)
    have w042049 : ((t.1 0 : ℝ) + t.1 2) * N ≤ (N : ℝ) * N :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : t.1 0 + t.1 2 ≤ N))
          (Nat.cast_nonneg _)
    have w182631 : (t.1 0 : ℝ) + t.1 2 ≤ N := by exact_mod_cast (by omega : t.1 0 + t.1 2 ≤ N)
    nlinarith
  have hsum := Finset.sum_le_sum hat
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  have w880711 : ∑ t ∈ T, w351061.ht (G.coeff t.1) = ((N : ℝ) + 1) ^ 2 * v088786 G := by
    rw [hT, Finset.sum_product, w077374, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  have A : (P.card : ℝ) * w351061.ht c ≤ ((N : ℝ) + 1) ^ 2 *
      (G.support.card + v088786 G + G.support.card * ((N : ℝ) * N)) :=
    mul_le_mul hPc hc_le hc0 (by positivity)
  have hx1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have B : (G.support.card : ℝ) * (((N : ℝ) + 1) ^ 2 * (2 + N + 2 * (N * N))) ≤
      ((N : ℝ) + 1) ^ 2 * (((N : ℝ) + 1) ^ 2 * (2 * ((N : ℝ) + 1) ^ 2)) := by
    refine mul_le_mul hS (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
        (by positivity)
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have C : ((N : ℝ) + 1) ^ 2 * v088786 G ≤ ((N : ℝ) + 1) ^ 6 * v088786 G :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx1 (by norm_num)) hP0
  rw [w236722] at hsum ⊢
  rw [w880711] at hsum
  nlinarith [A, B, C, hsum, hP0]

end w403962.w180618.w683542
