import P.M33800
import P.M83573
import P.M04365

noncomputable section
namespace w439130.D
open Polynomial

variable {K : Type} [Field K]

theorem w385417 (u : K[X][X]) (i : ℕ) : (v409239 u).coeff i = derivative (u.coeff i) := by
  simp only [v409239, Polynomial.sum_def, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

theorem w673528 (u v : K[X][X]) : v409239 (u + v) = v409239 u + v409239 v := by
  ext1 i; simp [w385417]

theorem w764091 (c : K[X]) : v409239 (C c) = C (derivative c) := by
  ext1 i; rw [w385417, coeff_C, coeff_C]; split_ifs <;> simp

theorem w727980 (u : K[X][X]) : v409239 (u * X) = v409239 u * X := by
  ext1 i; rcases i with _ | i <;> simp [w385417]

theorem w136953 (u : K[X][X]) (c : K[X]) : v409239 (u * C c) = v409239 u * C c + u * C (derivative c) := by
  ext1 i; simp [w385417, coeff_mul_C, derivative_mul]

theorem w082894 (F : w387038 K) : derivative (w940678 F) = w940678 (MvPolynomial.pderiv 1 F) := by
  induction F using MvPolynomial.induction_on with
  | C k => simp [w940678]
  | add P Q hP hQ => simp only [w940678, map_add, derivative_add] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [w940678, map_mul, derivative_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    rw [hP]; fin_cases j <;> simp [MvPolynomial.pderiv_X, Pi.single_apply] <;> ring

theorem w141371 (P : MvPolynomial (Fin 3) K) : derivative (w836335 P) = w836335 (MvPolynomial.pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [w836335]
  | add P Q hP hQ => simp only [w836335, map_add, derivative_add] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [w836335, map_mul, derivative_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    rw [hP]; fin_cases j <;> simp [MvPolynomial.pderiv_X, Pi.single_apply] <;> ring

theorem w018987 (P : MvPolynomial (Fin 3) K) : v409239 (w836335 P) = w836335 (MvPolynomial.pderiv 2 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [w836335, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, w764091]
  | add P Q hP hQ => simp only [w836335, map_add, w673528] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [w836335, map_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    fin_cases j
    · simpa [MvPolynomial.pderiv_X, Pi.single_apply] using hP
    · simp [MvPolynomial.pderiv_X, Pi.single_apply, w727980, hP]; ring
    · simp [MvPolynomial.pderiv_X, Pi.single_apply, w136953, hP]; ring

theorem w315522 (i : Fin 2) (G : (w387038 K)[X]) (n : ℕ) : (w269440 i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  simp only [w269440, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

theorem w461770 (G : (w387038 K)[X]) : derivative (w308761 G) = w308761 (derivative G) := by
  simp only [w308761, derivative_map]

theorem w794548 (G : (w387038 K)[X]) : w308761 (w269440 1 G) = v409239 (w308761 G) := by
  ext1 n; rw [w401135, w385417, w401135, w315522, w082894]

theorem w841639 {R : Type*} [CommSemiring R] (q : R[X]) (n : ℕ) :
    (X * derivative q).coeff n = n * q.coeff n := by
  rcases n with _ | n
  · simp
  · rw [coeff_X_mul, coeff_derivative]; push_cast; ring

theorem w394861 {a N : ℕ} {G : (w387038 K)[X]} (hG : w042895 a N G) :
    C (MvPolynomial.X 0) * w269440 0 G + C (MvPolynomial.X 1) * w269440 1 G + C (a : w387038 K) * (X * derivative G) =
      C ((a * N : ℕ) : w387038 K) * G := by
  ext1 n
  simp only [coeff_add, coeff_C_mul, w315522, w841639]
  by_cases hn : n ≤ N
  · have e := (hG.hom n hn).sum_X_mul_pderiv
    rw [Fin.sum_univ_two, nsmul_eq_mul] at e
    have h2 : a * (N - n) + a * n = a * N := by rw [← mul_add, Nat.sub_add_cancel hn]
    have h3 : ((a * (N - n) : ℕ) : w387038 K) + (a : w387038 K) * n = ((a * N : ℕ) : w387038 K) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, h2]
    linear_combination e + G.coeff n * h3
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]; simp

theorem w916333 {a N : ℕ} {G : (w387038 K)[X]} (hG : w042895 a N G) :
    w308761 (w269440 0 G) + C X * v409239 (w308761 G) + C (a : K[X]) * (X * derivative (w308761 G)) =
      C ((a * N : ℕ) : K[X]) * w308761 G := by
  have e := congrArg (Polynomial.map (MvPolynomial.aeval ![(1 : K[X]), (X : K[X])]).toRingHom) (w394861 hG)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, ← derivative_map] at e
  rw [← w794548]
  simpa [w308761] using e

private theorem w790397 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (w925569 G) = w925569 (G.map (MvPolynomial.map f)) := by
  simp only [w925569, Polynomial.hom_eval₂, Polynomial.eval₂_map, MvPolynomial.map_X]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_) <;> simp

theorem w776233 (G : (w387038 K)[X]) : w836335 (w925569 G) = w308761 G := by
  rw [w836335, w925569, w308761, Polynomial.map]
  rw [show (MvPolynomial.aeval ![(1 : K[X][X]), X, C X]) (eval₂ (MvPolynomial.rename ![(0 : Fin 3), 2]).toRingHom
      (MvPolynomial.X 1) G) = eval₂ ((MvPolynomial.aeval ![(1 : K[X][X]), X, C X]).toRingHom.comp
      (MvPolynomial.rename ![(0 : Fin 3), 2]).toRingHom) (MvPolynomial.aeval ![(1 : K[X][X]), X, C X] (MvPolynomial.X 1)) G
    from Polynomial.hom_eval₂ _ _ _ _]
  congr 1
  · refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [Polynomial.algebraMap_apply]
    · fin_cases i <;> simp
  · simp

theorem w502403 (a : ℕ) (n : ℤ) : w654877 a n (0 : K[X][X]) := fun i h => (h (coeff_zero i)).elim

theorem w667225 (a : ℕ) : w654877 a 0 (1 : K[X][X]) := by
  intro i hi
  rw [coeff_one] at hi ⊢
  split_ifs at hi ⊢ with h
  · subst h; simp
  · exact (hi rfl).elim

theorem w719129 {a : ℕ} {n : ℤ} {u : K[X][X]} :
    w654877 a n u ↔ ∀ i j, (u.coeff i).coeff j ≠ 0 → (j + a * i : ℤ) ≤ n := by
  constructor
  · intro h i j hij
    have hi : u.coeff i ≠ 0 := fun e => hij (by rw [e, coeff_zero])
    have h1 := h i hi
    have h2 : (j : ℤ) ≤ (u.coeff i).natDegree := by exact_mod_cast le_natDegree_of_ne_zero hij
    linarith
  · intro h i hi
    exact h i _ (leadingCoeff_ne_zero.mpr hi)

theorem w519813 {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : w654877 a n u) (c : K[X]) : w654877 a (n + c.natDegree) (C c * u) := by
  intro i hi
  rw [coeff_C_mul] at hi ⊢
  have h1 := hu i (right_ne_zero_of_mul hi)
  have h2 : ((c * u.coeff i).natDegree : ℤ) ≤ c.natDegree + (u.coeff i).natDegree := by
    exact_mod_cast natDegree_mul_le
  linarith

theorem w377246 (h0 : w399559) {a : ℕ} {n : ℤ} {ι : Type*} (s : Finset ι) (f : ι → K[X][X])
    (hf : ∀ i ∈ s, w654877 a n (f i)) : w654877 a n (∑ i ∈ s, f i) :=
  Finset.sum_induction f (w654877 a n) (fun u v hu w573381 => ((h0 K a).2.1 n u v hu w573381).1) (w502403 a n) hf

theorem w825072 (h0 : w399559) {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : w654877 a n u) (k : ℕ) : w654877 a (k * n) (u ^ k) := by
  induction k with
  | zero => simpa using w667225 (K := K) a
  | succ k ih =>
    rw [pow_succ]
    have := (h0 K a).1 _ _ _ _ ih hu
    convert this using 1; push_cast; ring

theorem w061135 {a N : ℕ} {G : (w387038 K)[X]} (hG : w042895 a N G) : w654877 a (a * N) (w308761 G) := by
  intro i hi
  rw [w401135] at hi ⊢
  by_cases w999028 : i ≤ N
  · have h1 := w588331 (hG.hom i w999028)
    have h2 : a * (N - i) + a * i = a * N := by rw [← mul_add, Nat.sub_add_cancel w999028]
    have h3 : ((w940678 (G.coeff i)).natDegree : ℤ) + a * i ≤ ((a * (N - i) + a * i : ℕ) : ℤ) := by
      push_cast; exact_mod_cast Nat.add_le_add_right h1 _
    rw [h2] at h3; exact_mod_cast h3
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)] at hi; exact (hi (by simp [w940678])).elim

theorem w864351 (P : MvPolynomial (Fin 3) K) :
    w836335 P = ∑ m ∈ P.support, C (C (P.coeff m) * X ^ m 2) * X ^ m 1 := by
  conv_lhs => rw [P.as_sum]
  simp only [w836335, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  simp [Polynomial.algebraMap_apply]; ring

theorem w639495 {a e : ℕ} {P : MvPolynomial (Fin 3) K} (hP : P.IsWeightedHomogeneous (w850106 a) e) :
    w654877 a e (w836335 P) := by
  rw [w719129]
  intro i j hij
  rw [w864351, finsetSum_coeff, finsetSum_coeff] at hij
  obtain ⟨m, hm, hm0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [coeff_mul_X_pow', coeff_C] at hm0
  by_cases h1 : m 1 ≤ i
  · rw [if_pos h1] at hm0
    split_ifs at hm0 with h2
    · rw [coeff_C_mul_X_pow] at hm0
      split_ifs at hm0 with h3
      · have hw := hP (MvPolynomial.mem_support_iff.mp hm)
        simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, w850106] at hw
        have hi : i = m 1 := by omega
        subst hi h3
        have : m 2 + a * m 1 ≤ e := by rw [← hw]; nlinarith
        exact_mod_cast this
      · exact (hm0 rfl).elim
    · exact (hm0 (by simp)).elim
  · rw [if_neg h1] at hm0; exact (hm0 (by simp)).elim

def w159106 (G : K[X][X]) (hG : G.Monic) : K[X][X] :=
  ∑ k ∈ Finset.range G.natDegree, C (C ((-1 : K) ^ (G.natDegree + 1)) *
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G (derivative G))).charpoly.coeff (k + 1)) *
      derivative G ^ k

theorem w629724 (G : K[X][X]) (hG : G.Monic) :
    G ∣ C (Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))) - w159106 G hG * derivative G := by
  rw [← AdjoinRoot.mk_eq_zero]
  set B := (AdjoinRoot.powerBasis' hG).basis
  set x := AdjoinRoot.mk G (derivative G)
  set χ := (Algebra.leftMulMatrix B x).charpoly
  have w618489 : aeval x χ = 0 := by
    apply Algebra.leftMulMatrix_injective B
    rw [map_zero, ← Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly]
  have w795580 : χ.natDegree = G.natDegree := by rw [Matrix.charpoly_natDegree_eq_dim]; simp [B]
  have hnorm : Algebra.norm K[X] x = (-1) ^ G.natDegree * χ.coeff 0 := by
    rw [Algebra.norm_eq_matrix_det B, Matrix.det_eq_sign_charpoly_coeff]; simp [B, χ]
  rw [aeval_eq_sum_range, w795580, Finset.sum_range_succ', pow_zero, ← Algebra.algebraMap_eq_smul_one] at w618489
  have hb : AdjoinRoot.mk G (w159106 G hG) * x =
      (-1) ^ (G.natDegree + 1) * ∑ k ∈ Finset.range G.natDegree, χ.coeff (k + 1) • x ^ (k + 1) := by
    rw [w159106, map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [AdjoinRoot.mk_C, Algebra.smul_def, AdjoinRoot.algebraMap_eq, x, χ, B, pow_succ]
    ring
  rw [map_sub, map_mul, hb, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq, hnorm, map_mul, map_pow, map_neg, map_one]
  linear_combination (-1 : AdjoinRoot G) ^ G.natDegree * w618489

theorem w920787 (h0 : w399559) (w918091 : w999544) {a N : ℕ} {G : K[X][X]} (hG : G.Monic) (w795580 : G.natDegree = N)
    (hN : 1 ≤ N) (hw : w654877 a (a * N) G) : w654877 a (a * (N - 1) * (N - 1)) (w159106 G hG) := by
  have hw' : w654877 a ((a * N : ℕ) : ℤ) G := by push_cast; exact hw
  have hd : w654877 a ((a * (N - 1) : ℕ) : ℤ) (derivative G) := by
    have := (h0 K a).2.2.2.2.1 _ _ hw
    convert this using 1; push_cast [Nat.cast_sub hN]; ring
  refine w377246 h0 _ _ fun k hk => ?_
  rw [Finset.mem_range, w795580] at hk
  have hc := w519813 (w825072 h0 hd k) (C ((-1 : K) ^ (G.natDegree + 1)) *
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G (derivative G))).charpoly.coeff (k + 1))
  refine (h0 K a).2.2.1 _ _ _ ?_ hc
  have h1 := w918091 K a N (a * (N - 1)) G (derivative G) hG w795580 hw' hd (N - 1 - k) (by omega)
  rw [show N - (N - 1 - k) = k + 1 by omega] at h1
  have h2 := (natDegree_C_mul_le ((-1 : K) ^ (G.natDegree + 1)) _).trans h1
  have e1 : k * (a * (N - 1)) + (N - 1 - k) * (a * (N - 1)) = (N - 1) * (a * (N - 1)) := by
    rw [← add_mul]; congr 1; omega
  have h3 : k * (a * (N - 1)) + (C ((-1 : K) ^ (G.natDegree + 1)) *
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G (derivative G))).charpoly.coeff
        (k + 1)).natDegree ≤ (N - 1) * (a * (N - 1)) := e1 ▸ Nat.add_le_add_left h2 _
  have h4 := (Nat.cast_le (α := ℤ)).mpr h3
  push_cast [Nat.cast_sub hN] at h4 ⊢
  linarith

theorem w195070 (n : ℕ) : ((n : w387038 K) + 1).IsHomogeneous 0 := by
  simpa using MvPolynomial.isHomogeneous_C (Fin 2) ((n : K) + 1)

theorem w736480 {a N : ℕ} {G : (w387038 K)[X]} (hG : w042895 a N G) (i : ℕ) :
    ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [coeff_derivative]
  by_cases hi : i + 1 ≤ N
  · have := (hG.hom (i + 1) hi).mul (w195070 (K := K) i)
    convert this using 1
    rw [← mul_tsub, add_zero, show N - 1 - i = N - (i + 1) by omega]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem w916418 {a N : ℕ} {G : (w387038 K)[X]} (hG : w042895 a N G) {i : ℕ}
    (hi : a * (N - 1) < a * i) : (derivative G).coeff i = 0 := by
  have := lt_of_mul_lt_mul_left hi (Nat.zero_le a)
  rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]

theorem w104230 (G : (w387038 K)[X]) (α β : K) (lam : w387038 K) (i : ℕ) :
    (w900527 G α β lam).coeff i = MvPolynomial.C α * MvPolynomial.pderiv 0 (G.coeff i) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (G.coeff i) + lam * (G.coeff (i + 1) * ((i : w387038 K) + 1)) := by
  simp [w900527, w315522, coeff_derivative]

theorem w422073 {a N : ℕ} {G : (w387038 K)[X]} (hG : w042895 a N G) (α β : K) (lam : w387038 K) {i : ℕ}
    (hi : N ≤ i) : (w900527 G α β lam).coeff i = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : K, G.coeff i = MvPolynomial.C c := by
    rcases hi.lt_or_eq with h | h
    · exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; exact h)]; simp⟩
    · subst h; exact ⟨1, by rw [← hG.deg, hG.monic.coeff_natDegree]; simp⟩
  rw [w104230, coeff_eq_zero_of_natDegree_lt (p := G) (n := i + 1) (by rw [hG.deg]; omega), hc]
  simp

theorem w747213 {a N : ℕ} {G : (w387038 K)[X]} (hG : w042895 a N G) (ha : 1 ≤ a) (α β : K)
    {lam : w387038 K} (w605702 : lam.IsHomogeneous (a - 1)) (i : ℕ) :
    ((w900527 G α β lam).coeff i).IsHomogeneous (a * N - 1 - a * i) := by
  by_cases hi : i < N
  · have e1 : a * (N - i) = a * N - a * i := mul_tsub a N i
    have e2 : a * (N - (i + 1)) = a * N - a * (i + 1) := mul_tsub a N (i + 1)
    have w694113 : a * (i + 1) ≤ a * N := Nat.mul_le_mul_left a hi
    rw [mul_add, mul_one] at e2 w694113
    have t1 := (MvPolynomial.isHomogeneous_C (Fin 2) α).mul (MvPolynomial.IsHomogeneous.pderiv (i := 0) (hG.hom i hi.le))
    have t2 := (MvPolynomial.isHomogeneous_C (Fin 2) β).mul (MvPolynomial.IsHomogeneous.pderiv (i := 1) (hG.hom i hi.le))
    have w823203 := w605702.mul ((hG.hom (i + 1) hi).mul (w195070 (K := K) i))
    rw [e1] at t1 t2
    rw [e2] at w823203
    rw [w104230]
    generalize a * N = P at *
    generalize a * i = Q at *
    rw [show 0 + (P - Q - 1) = P - 1 - Q by omega] at t1 t2
    rw [show a - 1 + (P - (Q + a) + 0) = P - 1 - Q by omega] at w823203
    exact (t1.add t2).add w823203
  · rw [w422073 hG α β lam (by omega)]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem w776376 {a N : ℕ} {G : (w387038 K)[X]} (hG : w042895 a N G) (ha : 1 ≤ a) (α β : K) (lam : w387038 K)
    {i : ℕ} (hi : a * N - 1 < a * i) : (w900527 G α β lam).coeff i = 0 := by
  refine w422073 hG α β lam (not_lt.mp fun h => ?_)
  have w694113 : a * (i + 1) ≤ a * N := Nat.mul_le_mul_left a h
  rw [mul_add, mul_one] at w694113
  generalize a * N = P at *
  generalize a * i = Q at *
  omega

theorem w538981 (G : (w387038 K)[X]) (α β : K) (lam : w387038 K) :
    w308761 (w900527 G α β lam) = C (C α) * w308761 (w269440 0 G) + C (C β) * v409239 (w308761 G) + C (w940678 lam) * derivative (w308761 G) := by
  rw [← w794548, w461770]
  simp [w900527, w308761, w940678, Polynomial.map_add, Polynomial.map_mul, Polynomial.algebraMap_apply]

theorem w851461 (h0 : w399559) (w918091 : w999544)
    (hres : ∀ {K : Type} [Field K] {a N w : ℕ} {G H : (w387038 K)[X]}, w042895 a N G →
      (∀ i, (H.coeff i).IsHomogeneous (w - a * i)) → (∀ i, w < a * i → H.coeff i = 0) →
        (v163401 G H).IsHomogeneous (N * w)) : w029816 := by
  intro p _ K _ _ _ a N w486039 C0 hL
  obtain ⟨α, β, lam, hd⟩ := hL.data
  have hF := hd.form
  have hm := w284608 hF
  have w795580 := w476420 hF
  have ha := hd.a1
  have hN2 := hd.N2
  have hD := hres hF (w736480 hF) (fun i hi => w916418 hF hi)
  have hΦ := hres hF (w747213 hF ha α β hd.w605702) (fun i hi => w776376 hF ha α β lam hi)
  have hnorm : w940678 (v163401 (w486039.map (MvPolynomial.map w933866)) (derivative (w486039.map (MvPolynomial.map w933866)))) =
      Algebra.norm K[X] (AdjoinRoot.mk (w308761 (w486039.map (MvPolynomial.map w933866)))
        (derivative (w308761 (w486039.map (MvPolynomial.map w933866))))) := by
    rw [w461770]; exact w662468 (MvPolynomial.aeval ![(1 : K[X]), X]).toRingHom hF.monic _
  have w779334 : (w940678 (v163401 (w486039.map (MvPolynomial.map w933866)) (derivative (w486039.map (MvPolynomial.map w933866))))).natDegree =
      a * N * (N - 1) := by
    rw [w854919 hD hL.w675595]; ring
  have hpos : 0 < a * N * (N - 1) := Nat.mul_pos (Nat.mul_pos ha (by omega)) (by omega)
  refine ⟨w159106 _ hm, ?_⟩
  refine ⟨ha, hN2, hm, w795580, w061135 hF, w533651 hF hd.w403806, hnorm, w779334,
    w920787 h0 w918091 hm w795580 (by omega) (w061135 hF), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hnorm]; exact w629724 _ hm
  · have := w639495 hL.hom
    convert this using 1; push_cast; ring
  · have h1 : w836335 (MvPolynomial.pderiv 1 (w925569 (w486039.map (MvPolynomial.map w933866)))) =
        derivative (w308761 (w486039.map (MvPolynomial.map w933866))) := by rw [← w141371, w776233]
    have h2 := w776233 (w486039.map (MvPolynomial.map w933866))
    have h3 : w836335 (MvPolynomial.X 1 : MvPolynomial (Fin 3) K) = X := by simp [w836335]
    rw [w141371, hL.w849597 1, w790397]
    simp only [w836335] at h1 h2 h3 ⊢
    simp only [map_sub, map_mul, map_pow, h1, h2, h3]
  · have h1 : w836335 (MvPolynomial.pderiv 2 (w925569 (w486039.map (MvPolynomial.map w933866)))) =
        v409239 (w308761 (w486039.map (MvPolynomial.map w933866))) := by rw [← w018987, w776233]
    have h2 := w776233 (w486039.map (MvPolynomial.map w933866))
    have h3 : w836335 (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) = C X := by simp [w836335]
    rw [w018987, hL.w849597 2, w790397]
    simp only [w836335] at h1 h2 h3 ⊢
    simp only [map_sub, map_mul, map_pow, h1, h2, h3, w504903]
  · refine ⟨C (w940678 lam) - C (C ((a : K) * α)) * X, C (C β - C α * X), fun h hΔ w763155 => ?_⟩
    have key : AdjoinRoot.mk (w308761 (w486039.map (MvPolynomial.map w933866)))
        ((C (w940678 lam) - C (C ((a : K) * α)) * X) * derivative (w308761 (w486039.map (MvPolynomial.map w933866))) +
          C (C β - C α * X) * v409239 (w308761 (w486039.map (MvPolynomial.map w933866)))) =
        AdjoinRoot.mk (w308761 (w486039.map (MvPolynomial.map w933866))) (w308761 (w900527 (w486039.map (MvPolynomial.map w933866)) α β lam)) := by
      rw [AdjoinRoot.mk_eq_mk]
      refine ⟨C (C (-(((a * N : ℕ) : K) * α))), ?_⟩
      have e := w916333 hF
      rw [w538981]
      simp only [map_mul, map_sub, map_neg, map_natCast] at e ⊢
      push_cast at e ⊢
      linear_combination (-(C (C α) : K[X][X])) * e
    have hn2 : w940678 (v163401 (w486039.map (MvPolynomial.map w933866)) (w900527 (w486039.map (MvPolynomial.map w933866)) α β lam)) =
        Algebra.norm K[X] (AdjoinRoot.mk (w308761 (w486039.map (MvPolynomial.map w933866)))
          (w308761 (w900527 (w486039.map (MvPolynomial.map w933866)) α β lam))) :=
      w662468 (MvPolynomial.aeval ![(1 : K[X]), X]).toRingHom hF.monic _
    rw [key, ← hn2] at w763155
    have hD0 : w940678 (v163401 (w486039.map (MvPolynomial.map w933866)) (derivative (w486039.map (MvPolynomial.map w933866)))) ≠ 0 := by
      intro e; rw [e, natDegree_zero] at w779334; omega
    have w918091 : h ≠ 0 := by rintro rfl; exact hD0 (zero_dvd_iff.mp hΔ)
    have := hd.R (w169362 h.natDegree h) (w067331 hD hΔ) (w067331 hΦ w763155)
    rwa [w202049 w918091] at this

theorem w646184 (h0 : w399559) (w918091 : w999544) : w029816 :=
  w851461 h0 w918091 fun hG hH w837062 => w125007 hG hH w837062

end w439130.D
