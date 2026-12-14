import P.M27491
import P.M52566
import P.M51297
import P.M78197

noncomputable section
namespace w403962.w897473
open Polynomial

variable {K : Type} [Field K]

theorem w938222 (u : K[X][X]) (i : ℕ) : (w950630 u).coeff i = derivative (u.coeff i) := by
  simp only [w950630, Polynomial.sum_def, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

private theorem w053389 (u v : K[X][X]) : w950630 (u + v) = w950630 u + w950630 v := by
  ext1 i; simp [w938222]

private theorem w264608 (c : K[X]) : w950630 (C c) = C (derivative c) := by
  ext1 i; rw [w938222, coeff_C, coeff_C]; split_ifs <;> simp

private theorem w960430 (u : K[X][X]) : w950630 (u * X) = w950630 u * X := by
  ext1 i; rcases i with _ | i <;> simp [w938222]

private theorem w709904 (u : K[X][X]) (c : K[X]) :
    w950630 (u * C c) = w950630 u * C c + u * C (derivative c) := by
  ext1 i; simp [w938222, coeff_mul_C, derivative_mul]

private theorem w302315 (F : w439130.D.w387038 K) :
    derivative (w206176 F) = w206176 (MvPolynomial.pderiv 1 F) := by
  induction F using MvPolynomial.induction_on with
  | C k => simp [w206176]
  | add P Q hP hQ => simp only [w206176, map_add] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [w206176, map_mul, derivative_mul, Derivation.leibniz, smul_eq_mul,
      map_add] at *
    rw [hP]
    fin_cases j
    · simp [MvPolynomial.pderiv_X]
    · simp [MvPolynomial.pderiv_X]; ring

private theorem w245285 (P : MvPolynomial (Fin 3) K) :
    derivative (w087833 P) = w087833 (MvPolynomial.pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [w087833]
  | add P Q hP hQ => simp only [w087833, map_add] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [w087833, map_mul, derivative_mul, Derivation.leibniz, smul_eq_mul,
      map_add] at *
    rw [hP]
    fin_cases j
    · simp [MvPolynomial.pderiv_X]
    · simp [MvPolynomial.pderiv_X]; ring
    · simp [MvPolynomial.pderiv_X]; ring

private theorem w215389 (P : MvPolynomial (Fin 3) K) :
    w950630 (w087833 P) = w087833 (MvPolynomial.pderiv 2 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [w087833, Polynomial.algebraMap_apply, w264608]
  | add P Q hP hQ => simp only [w087833, map_add, w053389] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [w087833, map_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    fin_cases j
    · simpa [MvPolynomial.pderiv_X] using hP
    · simp [MvPolynomial.pderiv_X, w960430, hP]; ring
    · simp [MvPolynomial.pderiv_X, w709904, hP]; ring

theorem w110176 (i : Fin 2) (G : (w439130.D.w387038 K)[X]) (n : ℕ) : (w439130.D.w269440 i G).coeff n
    = MvPolynomial.pderiv i (G.coeff n) := by
  simp only [w439130.D.w269440, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

private theorem w708261 (G : (w439130.D.w387038 K)[X]) :
    derivative (w295700 G) = w295700 (derivative G) := by
  simp only [w295700, derivative_map]

private theorem w012693 (G : (w439130.D.w387038 K)[X]) :
    w295700 (w439130.D.w269440 1 G) = w950630 (w295700 G) := by
  ext1 n
  rw [w344811, w938222, w344811, w110176,
    w302315]

private theorem w841639 {R : Type*} [CommSemiring R] (q : R[X]) (n : ℕ) :
    (X * derivative q).coeff n = n * q.coeff n := by
  rcases n with _ | n
  · simp
  · rw [coeff_X_mul, coeff_derivative]; push_cast; ring

private theorem w571069 {a N : ℕ} {G : (w439130.D.w387038 K)[X]} (hG : w439130.D.w042895 a N G) :
    C (MvPolynomial.X 0) * w439130.D.w269440 0 G + C (MvPolynomial.X 1) * w439130.D.w269440 1 G +
      C (a : w439130.D.w387038 K) * (X * derivative G) = C ((a * N : ℕ) : w439130.D.w387038 K) * G := by
  ext1 n
  simp only [coeff_add, coeff_C_mul, w110176, w841639]
  by_cases hn : n ≤ N
  · have e := (hG.hom n hn).sum_X_mul_pderiv
    rw [Fin.sum_univ_two, nsmul_eq_mul] at e
    have h : ((a * (N - n) : ℕ) : w439130.D.w387038 K) + (a : w439130.D.w387038 K) * n = ((a * N : ℕ) :
        w439130.D.w387038 K) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, ← mul_add, Nat.sub_add_cancel hn]
    linear_combination e + G.coeff n * h
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]; simp

private theorem w504006 {a N : ℕ} {G : (w439130.D.w387038 K)[X]}
    (hG : w439130.D.w042895 a N G) :
    w295700 (w439130.D.w269440 0 G) + C X * w950630 (w295700 G) +
      C (a : K[X]) * (X * derivative (w295700 G)) =
      C ((a * N : ℕ) : K[X]) * w295700 G := by
  have e := congrArg (Polynomial.map (MvPolynomial.aeval ![(1 : K[X]), (X : K[X])]).toRingHom)
    (w571069 hG)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    ← derivative_map] at e
  rw [← w012693]
  simpa [w295700] using e

private theorem w160218 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (w324745 G) = w324745 (G.map (MvPolynomial.map f)) := by
  simp only [w324745, Polynomial.hom_eval₂, Polynomial.eval₂_map, MvPolynomial.map_X]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_) <;> simp

private theorem w437263 (G : (w439130.D.w387038 K)[X]) :
    w087833 (w324745 G) = w295700 G := by
  change (MvPolynomial.aeval _).toRingHom (eval₂ _ _ G) = _
  rw [w295700, Polynomial.map, Polynomial.hom_eval₂]
  congr 1
  · refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [Polynomial.algebraMap_apply]
    · fin_cases i <;> simp
  · simp

private theorem w443658 {a : ℕ} {n : ℤ} {u : K[X][X]} :
    w476273 a n u ↔ ∀ i j, (u.coeff i).coeff j ≠ 0 → (j + a * i : ℤ) ≤ n := by
  refine ⟨fun h i j hij => ?_, fun h i hi => h i _ (leadingCoeff_ne_zero.mpr hi)⟩
  have h1 := h i fun e => hij (by rw [e, coeff_zero])
  have h2 : (j : ℤ) ≤ (u.coeff i).natDegree := by exact_mod_cast le_natDegree_of_ne_zero hij
  linarith

private theorem w538500 {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : w476273 a n u) (c : K[X]) :
    w476273 a (n + c.natDegree) (C c * u) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using w476273.v665726 (K := K) (a := a) _
  · exact (w476273.w026871 hc).mpr hu

private theorem w335483 {a : ℕ} {n : ℤ} {ι : Type*} (s : Finset ι) (f : ι → K[X][X])
    (hf : ∀ i ∈ s, w476273 a n (f i)) : w476273 a n (∑ i ∈ s, f i) :=
  Finset.sum_induction f (w476273 a n) (fun _ _ => w476273.add) (w476273.v665726 n) hf

private theorem w372360 {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : w476273 a n u) (k : ℕ) :
    w476273 a (k * n) (u ^ k) := by
  induction k with
  | zero => simpa using w476273.w795537 (K := K) (a := a) 0 0
  | succ k ih => rw [pow_succ]; convert ih.mul hu using 1; push_cast; ring

private theorem w179830 {a N : ℕ} {G : (w439130.D.w387038 K)[X]}
    (hG : w439130.D.w042895 a N G) : w476273 a (a * N) (w295700 G) := by
  intro i hi
  rw [w344811] at hi ⊢
  by_cases w999028 : i ≤ N
  · have h1 := w648388 (hG.hom i w999028)
    have h2 : a * (N - i) + a * i = a * N := by rw [← mul_add, Nat.sub_add_cancel w999028]
    have h3 : ((w206176 (G.coeff i)).natDegree + a * i : ℕ) ≤ a * N := by omega
    exact_mod_cast h3
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)] at hi
    exact (hi (by simp [w206176])).elim

private theorem w206485 (P : MvPolynomial (Fin 3) K) :
    w087833 P = ∑ m ∈ P.support, C (C (P.coeff m) * X ^ m 2) * X ^ m 1 := by
  conv_lhs => rw [P.as_sum]
  simp only [w087833, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  simp [Polynomial.algebraMap_apply]; ring

private theorem w753553 {a e : ℕ} {P : MvPolynomial (Fin 3) K}
    (hP : P.IsWeightedHomogeneous (w814969 a) e) : w476273 a e (w087833 P) := by
  rw [w443658]
  intro i j hij
  rw [w206485, finsetSum_coeff, finsetSum_coeff] at hij
  obtain ⟨m, hm, hm0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [coeff_mul_X_pow', coeff_C] at hm0
  split_ifs at hm0 with h1 h2
  · rw [coeff_C_mul_X_pow] at hm0
    split_ifs at hm0 with h3
    · have : m 2 + a * m 1 ≤ e := by
        rw [← hP (MvPolynomial.mem_support_iff.mp hm)]
        simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, w814969]
        nlinarith
      obtain rfl : i = m 1 := by omega
      subst h3
      exact_mod_cast this
    · exact (hm0 rfl).elim
  · exact (hm0 (coeff_zero j)).elim
  · exact (hm0 (coeff_zero j)).elim

private def w159106 (G : K[X][X]) (hG : G.Monic) : K[X][X] :=
  ∑ k ∈ Finset.range G.natDegree, C (C ((-1 : K) ^ (G.natDegree + 1)) *
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis
      (AdjoinRoot.mk G (derivative G))).charpoly.coeff (k + 1)) * derivative G ^ k

private theorem w629724 (G : K[X][X]) (hG : G.Monic) :
    G ∣ C (Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))) -
      w159106 G hG * derivative G := by
  rw [← AdjoinRoot.mk_eq_zero]
  set B := (AdjoinRoot.powerBasis' hG).basis
  set x := AdjoinRoot.mk G (derivative G)
  set χ := (Algebra.leftMulMatrix B x).charpoly
  have w618489 : aeval x χ = 0 := by
    apply Algebra.leftMulMatrix_injective B
    rw [map_zero, ← Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly]
  have w795580 : χ.natDegree = G.natDegree := by rw [Matrix.charpoly_natDegree_eq_dim]; simp
  have hnorm : Algebra.norm K[X] x = (-1) ^ G.natDegree * χ.coeff 0 := by
    rw [Algebra.norm_eq_matrix_det B, Matrix.det_eq_sign_charpoly_coeff]; simp [χ]
  rw [aeval_eq_sum_range, w795580, Finset.sum_range_succ', pow_zero,
    ← Algebra.algebraMap_eq_smul_one] at w618489
  have hb : AdjoinRoot.mk G (w159106 G hG) * x =
      (-1) ^ (G.natDegree + 1) * ∑ k ∈ Finset.range G.natDegree, χ.coeff (k + 1) • x ^ (k + 1) := by
    rw [w159106, map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [AdjoinRoot.mk_C, Algebra.smul_def, AdjoinRoot.algebraMap_eq, x, χ, B, pow_succ]
    ring
  rw [map_sub, map_mul, hb, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq, hnorm, map_mul, map_pow,
    map_neg, map_one]
  linear_combination (-1 : AdjoinRoot G) ^ G.natDegree * w618489

private theorem w709883 {a N : ℕ} {G : K[X][X]} (hG : G.Monic)
    (w795580 : G.natDegree = N) (hN : 1 ≤ N) (hw : w476273 a (a * N) G) :
    w476273 a (a * (N - 1) * (N - 1)) (w159106 G hG) := by
  have hw' : w476273 a ((a * N : ℕ) : ℤ) G := by push_cast; exact hw
  have hd : w476273 a ((a * (N - 1) : ℕ) : ℤ) (derivative G) := by
    convert hw.w264976 using 1; push_cast [Nat.cast_sub hN]; ring
  refine w335483 _ _ fun k hk => ?_
  rw [Finset.mem_range, w795580] at hk
  refine w476273.mono ?_ (w538500 (w372360 hd k) _)
  have h1 := w603077 hG w795580 hw' hd (i := N - 1 - k) (by omega)
  rw [show N - (N - 1 - k) = k + 1 by omega] at h1
  have h2 := (natDegree_C_mul_le ((-1 : K) ^ (G.natDegree + 1)) _).trans h1
  have e1 : k * (a * (N - 1)) + (N - 1 - k) * (a * (N - 1)) = (N - 1) * (a * (N - 1)) := by
    rw [← add_mul]; congr 1; omega
  have h3 := (Nat.cast_le (α := ℤ)).mpr (e1 ▸ Nat.add_le_add_left h2 (k * (a * (N - 1))))
  push_cast [Nat.cast_sub hN] at h3 ⊢
  linarith

private theorem w195070 (n : ℕ) :
    ((n : w439130.D.w387038 K) + 1).IsHomogeneous 0 := by
  simpa using MvPolynomial.isHomogeneous_C (Fin 2) ((n : K) + 1)

theorem w736480 {a N : ℕ} {G : (w439130.D.w387038 K)[X]}
    (hG : w439130.D.w042895 a N G) (i : ℕ) :
    ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [coeff_derivative]
  by_cases hi : i + 1 ≤ N
  · convert (hG.hom (i + 1) hi).mul (w195070 (K := K) i)
      using 1
    rw [← mul_tsub, add_zero, show N - 1 - i = N - (i + 1) by omega]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem w916418 {a N : ℕ} {G : (w439130.D.w387038 K)[X]} (hG : w439130.D.w042895 a N G)
    {i : ℕ} (hi : a * (N - 1) < a * i) : (derivative G).coeff i = 0 := by
  have := lt_of_mul_lt_mul_left hi (Nat.zero_le a)
  rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]

theorem w497032 (G : (w439130.D.w387038 K)[X]) (α β : K) (lam : w439130.D.w387038 K) (i : ℕ) :
    (w439130.D.w900527 G α β lam).coeff i = MvPolynomial.C α * MvPolynomial.pderiv 0 (G.coeff i) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (G.coeff i) + lam * (G.coeff (i + 1) *
        ((i : w439130.D.w387038 K) + 1)) := by
  simp [w439130.D.w900527, w110176, coeff_derivative]

private theorem w664476 {a N : ℕ} {G : (w439130.D.w387038 K)[X]}
    (hG : w439130.D.w042895 a N G) (α β : K) (lam : w439130.D.w387038 K) {i : ℕ} (hi : N ≤ i) :
    (w439130.D.w900527 G α β lam).coeff i = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : K, G.coeff i = MvPolynomial.C c := by
    rcases hi.lt_or_eq with h | rfl
    · exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; exact h)]; simp⟩
    · exact ⟨1, by rw [← hG.deg, hG.monic.coeff_natDegree]; simp⟩
  rw [w497032, coeff_eq_zero_of_natDegree_lt (p := G) (n := i + 1)
    (by rw [hG.deg]; omega), hc]
  simp

private theorem w809803 {a N : ℕ} {G : (w439130.D.w387038 K)[X]}
    (hG : w439130.D.w042895 a N G) (ha : 1 ≤ a) (α β : K) {lam : w439130.D.w387038 K}
    (w605702 : lam.IsHomogeneous (a - 1)) (i : ℕ) :
    ((w439130.D.w900527 G α β lam).coeff i).IsHomogeneous (a * N - 1 - a * i) := by
  by_cases hi : i < N
  · have e1 : a * (N - i) = a * N - a * i := mul_tsub a N i
    have e2 : a * (N - (i + 1)) = a * N - a * (i + 1) := mul_tsub a N (i + 1)
    have w694113 : a * (i + 1) ≤ a * N := Nat.mul_le_mul_left a hi
    rw [mul_add, mul_one] at e2 w694113
    have t1 := (MvPolynomial.isHomogeneous_C (Fin 2) α).mul
      ((hG.hom i hi.le).pderiv (i := 0))
    have t2 := (MvPolynomial.isHomogeneous_C (Fin 2) β).mul
      ((hG.hom i hi.le).pderiv (i := 1))
    have w823203 := w605702.mul ((hG.hom (i + 1) hi).mul
      (w195070 (K := K) i))
    rw [e1] at t1 t2
    rw [e2] at w823203
    rw [w497032]
    generalize a * N = P at *
    generalize a * i = Q at *
    rw [show 0 + (P - Q - 1) = P - 1 - Q by omega] at t1 t2
    rw [show a - 1 + (P - (Q + a) + 0) = P - 1 - Q by omega] at w823203
    exact (t1.add t2).add w823203
  · rw [w664476 hG α β lam (by omega)]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem w834486 {a N : ℕ} {G : (w439130.D.w387038 K)[X]}
    (hG : w439130.D.w042895 a N G) (ha : 1 ≤ a) (α β : K) (lam : w439130.D.w387038 K)
    {i : ℕ} (hi : a * N - 1 < a * i) : (w439130.D.w900527 G α β lam).coeff i = 0 := by
  refine w664476 hG α β lam (not_lt.mp fun h => ?_)
  have w694113 : a * (i + 1) ≤ a * N := Nat.mul_le_mul_left a h
  rw [mul_add, mul_one] at w694113
  generalize a * N = P at *
  generalize a * i = Q at *
  omega

private theorem w159067 (G : (w439130.D.w387038 K)[X]) (α β : K)
    (lam : w439130.D.w387038 K) :
    w295700 (w439130.D.w900527 G α β lam) = C (C α) * w295700 (w439130.D.w269440 0 G) +
      C (C β) * w950630 (w295700 G) +
        C (w206176 lam) * derivative (w295700 G) := by
  rw [← w012693, w708261]
  simp [w439130.D.w900527, w295700, w206176, Polynomial.map_add, Polynomial.map_mul]

theorem w145450 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [IsAlgClosed K] [CharP K p]
    {a N : ℕ} {w486039 : (MvPolynomial (Fin 2) (WittVector p K))[X]} {C0 : MvPolynomial (Fin 3) K}
    (hL : w789119 p K a N w486039 C0) :
    ∃ b : K[X][X], w193718 p a N (w295700 (w486039.map (MvPolynomial.map w186276))) b
      (w087833 C0)
      (w206176 (w439130.D.v163401 (w486039.map (MvPolynomial.map w186276))
        (derivative (w486039.map (MvPolynomial.map w186276))))) := by
  obtain ⟨α, β, lam, hd⟩ := hL.w622568
  set G := w486039.map (MvPolynomial.map w186276) with w281082
  have hF := hd.w981559
  have hm := w085834 hF
  have w795580 := w974083 hF
  have ha := hd.one_le
  have hN2 := hd.two_le
  have hD := w594378 hF (w736480 hF)
    fun i hi => w916418 hF hi
  have hΦ := w594378 hF
    (w809803 hF ha α β hd.w486456)
    fun i hi => w834486 hF ha α β lam hi
  have hnorm : w206176 (w439130.D.v163401 G (derivative G)) =
      Algebra.norm K[X] (AdjoinRoot.mk (w295700 G) (derivative (w295700 G))) := by
    rw [w708261]
    exact w662468 (MvPolynomial.aeval ![(1 : K[X]), X]).toRingHom hF.monic _
  have w779334 : (w206176 (w439130.D.v163401 G (derivative G))).natDegree =
      a * N * (N - 1) := by
    rw [w248833 hD hL.w246636]; ring
  have hpos : 0 < a * N * (N - 1) := Nat.mul_pos (Nat.mul_pos ha (by omega)) (by omega)
  refine ⟨w159106 _ hm, ha, hN2, hm, w795580, w179830 hF,
    w537833 hF hd.irreducible, hnorm, w779334,
    w709883 hm w795580 (by omega) (w179830 hF), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hnorm]; exact w629724 _ hm
  · convert w753553 hL.w986610 using 1; push_cast; ring
  · have h1 : w087833 (MvPolynomial.pderiv 1 (w324745 G)) =
        derivative (w295700 G) := by
      rw [← w245285, w437263]
    have h2 := w437263 G
    have h3 : w087833 (MvPolynomial.X 1 : MvPolynomial (Fin 3) K) = X := by
      simp [w087833]
    rw [w245285, hL.w589898 1, w160218, ← w281082]
    simp only [w087833] at h1 h2 h3 ⊢
    simp only [map_sub, map_mul, map_pow, h1, h2, h3]
  · have h1 : w087833 (MvPolynomial.pderiv 2 (w324745 G)) =
        w950630 (w295700 G) := by
      rw [← w215389, w437263]
    have h2 := w437263 G
    have h3 : w087833 (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) = C X := by
      simp [w087833]
    rw [w215389, hL.w589898 2, w160218, ← w281082]
    simp only [w087833] at h1 h2 h3 ⊢
    simp only [map_sub, map_mul, map_pow, h1, h2, h3, w556010]
  · refine ⟨C (w206176 lam) - C (C ((a : K) * α)) * X, C (C β - C α * X),
      fun h hΔ w763155 => ?_⟩
    have key : AdjoinRoot.mk (w295700 G)
        ((C (w206176 lam) - C (C ((a : K) * α)) * X) * derivative (w295700 G) +
          C (C β - C α * X) * w950630 (w295700 G)) =
        AdjoinRoot.mk (w295700 G) (w295700 (w439130.D.w900527 G α β lam)) := by
      rw [AdjoinRoot.mk_eq_mk]
      refine ⟨C (C (-(((a * N : ℕ) : K) * α))), ?_⟩
      have e := w504006 hF
      rw [w159067]
      simp only [map_mul, map_sub, map_neg, map_natCast] at e ⊢
      push_cast at e ⊢
      linear_combination (-(C (C α) : K[X][X])) * e
    have hn2 : w206176 (w439130.D.v163401 G (w439130.D.w900527 G α β lam)) =
        Algebra.norm K[X] (AdjoinRoot.mk (w295700 G)
          (w295700 (w439130.D.w900527 G α β lam))) :=
      w662468 (MvPolynomial.aeval ![(1 : K[X]), X]).toRingHom hF.monic _
    rw [key, ← hn2] at w763155
    have h0 : h ≠ 0 := by
      rintro rfl
      rw [zero_dvd_iff.mp hΔ, natDegree_zero] at w779334
      omega
    have := hd.w852237 (w570433 h.natDegree h) (w380312 hD hΔ)
      (w380312 hΦ w763155)
    rwa [w410689 h0] at this

end w403962.w897473
