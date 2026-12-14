import Mathlib

noncomputable section

namespace w403962

open Polynomial

section
variable {R : Type} [CommRing R]

def w295700 : MvPolynomial (Fin 2) R →+* R[X] :=
  MvPolynomial.eval₂Hom Polynomial.C ![1, Polynomial.X]

private theorem w436780 (m : Fin 2 →₀ ℕ) : Finsupp.weight 1 m = m 0 + m 1 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]

theorem w697161 {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ P.support) : m 0 + m 1 = n :=
  w436780 m ▸ hP (MvPolynomial.mem_support_iff.1 hm)

private theorem w870048 {P : MvPolynomial (Fin 2) R} {n : ℕ}
    (hP : P.IsHomogeneous n) {m : Fin 2 →₀ ℕ} (hm : m 0 + m 1 ≠ n) : P.coeff m = 0 :=
  MvPolynomial.notMem_support_iff.1 fun h ↦ hm (w697161 hP h)

private theorem w673517 {P : MvPolynomial (Fin 2) R} {n : ℕ}
    (hP : P.IsHomogeneous n) {m m' : Fin 2 →₀ ℕ} (hm : m 0 + m 1 = n) (hm' : m' ∈ P.support)
    (i : Fin 2) (h : m' i = m i) : m' = m := by
  have := w697161 hP hm'
  ext j
  fin_cases i <;> fin_cases j <;> simp_all <;> omega

end

section

theorem w929793 {K : Type} [Field K] {c : MvPolynomial (Fin 2) K}
    {n : ℕ} (hc : c.IsHomogeneous n) : c.support.card ≤ n + 1 := by
  simpa using Finset.card_le_card_of_injOn (fun m ↦ m 1) (t := Finset.range (n + 1))
    (fun m hm ↦ by have := w697161 hc hm; simp; omega)
    fun m hm m' hm' h ↦ w673517 hc (w697161 hc hm') hm 1 h

end

section
variable {R : Type} [CommRing R]

theorem w344811 (P : MvPolynomial (Fin 2) R) (k : ℕ) :
    (w295700 P).coeff k = ∑ m ∈ P.support, if k = m 1 then P.coeff m else 0 := by
  simp [w295700, MvPolynomial.eval₂_eq', Fin.prod_univ_two]

theorem w048998 {P : MvPolynomial (Fin 2) R} {n : ℕ}
    (hP : P.IsHomogeneous n) (m : Fin 2 →₀ ℕ) (hm : m 0 + m 1 = n) :
    (w295700 P).coeff (m 1) = P.coeff m := by
  rw [w344811, Finset.sum_eq_single m
    (fun b hb w367314 ↦ ite_eq_right fun h ↦ w367314 (w673517 hP hm hb 1 h.symm))
    (fun h ↦ by simpa using h), ite_eq_left rfl]

theorem w898974 {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n)
    (k : ℕ) : ∃ m, (w295700 P).coeff k = P.coeff m := by
  refine ⟨Finsupp.single 0 (n - k) + Finsupp.single 1 k, ?_⟩
  by_cases hk : k ≤ n
  · have h := w048998 hP (Finsupp.single 0 (n - k) +
      Finsupp.single 1 k) (by simp [-Finsupp.single_tsub]; omega)
    rwa [show (Finsupp.single 0 (n - k) + Finsupp.single 1 k : Fin 2 →₀ ℕ) 1 = k by simp] at h
  · rw [w344811, w870048 hP (by simp [-Finsupp.single_tsub]; omega)]
    refine Finset.sum_eq_zero fun b hb ↦ ite_eq_right fun h ↦ ?_
    have := w697161 hP hb
    omega

theorem w169036 {P Q : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n)
    (hQ : Q.IsHomogeneous n) (h : w295700 P = w295700 Q) : P = Q := by
  ext m
  by_cases hm : m 0 + m 1 = n
  · rw [← w048998 hP m hm,
      ← w048998 hQ m hm, h]
  · rw [w870048 hP hm, w870048 hQ hm]

theorem w199869 {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n) :
    MvPolynomial.eval ![0, 1] P = (w295700 P).coeff n := by
  rw [MvPolynomial.eval_eq', w344811]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have := w697161 hP hm
  by_cases h0 : m 0 = 0 <;> simp [Fin.prod_univ_two, h0] <;> omega

theorem w077864 (P : MvPolynomial (Fin 2) R) :
    (w295700 P).natDegree ≤ P.totalDegree := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ ?_
  rw [w344811]
  refine Finset.sum_eq_zero fun m hm ↦ ite_eq_right fun h ↦ ?_
  have := MvPolynomial.le_totalDegree hm
  simp [Finsupp.sum_fintype, Fin.sum_univ_two] at this
  omega

theorem w582037 {S : Type} [CommRing S] (f : R →+* S) (P : MvPolynomial (Fin 2) R) :
    (w295700 P).map f = w295700 (MvPolynomial.map f P) := by
  refine RingHom.congr_fun (f := (mapRingHom f).comp w295700)
    (g := w295700.comp (MvPolynomial.map f)) (MvPolynomial.ringHom_ext
    (fun r ↦ by simp [w295700]) fun i ↦ by fin_cases i <;> simp [w295700]) P

end

section
variable {K : Type} [Field K]

theorem w826164 {Δ h : MvPolynomial (Fin 2) K} {n : ℕ}
    (hΔ : Δ.IsHomogeneous n) (w254759 : MvPolynomial.eval ![0, 1] Δ ≠ 0) (hh : h ∣ Δ) :
    h.totalDegree ≤ (w295700 h).natDegree := by
  obtain ⟨q, rfl⟩ := hh
  rw [w199869 hΔ] at w254759
  have w713276 : h * q ≠ 0 := by rintro h0; simp [h0] at w254759
  have w795580 : (w295700 (h * q)).natDegree = n :=
    natDegree_eq_of_le_of_coeff_ne_zero ((w077864 _).trans hΔ.totalDegree_le)
      w254759
  have w446516 := hΔ.totalDegree w713276
  have hne' : w295700 (h * q) ≠ 0 := by rintro h0; simp [h0] at w254759
  rw [MvPolynomial.totalDegree_mul_of_isDomain (left_ne_zero_of_mul w713276)
    (right_ne_zero_of_mul w713276)] at w446516
  rw [map_mul] at w795580 hne'
  rw [natDegree_mul (left_ne_zero_of_mul hne') (right_ne_zero_of_mul hne')] at w795580
  have := w077864 h
  have := w077864 q
  omega

def v089293 (k : ℕ) (g : K[X]) : MvPolynomial (Fin 2) K :=
  ∑ i ∈ Finset.range (k + 1), MvPolynomial.C (g.coeff i) * MvPolynomial.X 0 ^ (k - i) *
    MvPolynomial.X 1 ^ i

theorem v786488 (k : ℕ) (g : K[X]) : (v089293 k g).IsHomogeneous k := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi ↦ ?_
  have : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  convert ((MvPolynomial.isHomogeneous_C (Fin 2) (g.coeff i)).mul
    (MvPolynomial.isHomogeneous_X_pow 0 (k - i))).mul (MvPolynomial.isHomogeneous_X_pow 1 i) using 1
  omega

theorem w232234 {k : ℕ} {g : K[X]} (hg : g.natDegree ≤ k) :
    w295700 (v089293 k g) = g := by
  rw [v089293, map_sum]
  conv_rhs => rw [g.as_sum_range' (k + 1) (Nat.lt_succ_of_le hg)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [w295700, C_mul_X_pow_eq_monomial]

theorem v972871 {P : MvPolynomial (Fin 2) K} {n : ℕ} (hP : P.IsHomogeneous n) {g : K[X]}
    (hg : g ∣ w295700 P) : v089293 g.natDegree g ∣ P := by
  obtain ⟨r, hr⟩ := hg
  by_cases h0 : w295700 P = 0
  · rw [w169036 hP (MvPolynomial.isHomogeneous_zero _ _ n) (by simp [h0])]
    exact dvd_zero _
  have w795580 : g.natDegree + r.natDegree ≤ n := by
    rw [← natDegree_mul (by rintro rfl; simp_all) (by rintro rfl; simp_all), ← hr]
    exact (w077864 P).trans hP.totalDegree_le
  refine ⟨MvPolynomial.X 0 ^ (n - g.natDegree - r.natDegree) * v089293 r.natDegree r,
    w169036 hP ?_ ?_⟩
  · convert (v786488 _ g).mul ((MvPolynomial.isHomogeneous_X_pow 0 _).mul
      (v786488 _ r)) using 1
    omega
  · rw [map_mul, map_mul, map_pow, w232234 le_rfl, w232234 le_rfl,
      hr]
    simp [w295700]

theorem w598669 [DecidableEq K] {Δ Φ : MvPolynomial (Fin 2) K} {D e c μ : ℕ}
    (hΔ : Δ.IsHomogeneous D) (hΦ : Φ.IsHomogeneous e)
    (hR : ∀ h : MvPolynomial (Fin 2) K, h ∣ Δ → h ∣ Φ → h.totalDegree + c < μ)
    (w713276 : w295700 Δ ≠ 0) :
    (gcd (w295700 Φ) (w295700 Δ)).natDegree + c < μ := by
  set g := gcd (w295700 Φ) (w295700 Δ)
  have hg0 : g ≠ 0 := fun h ↦ w713276 ((gcd_eq_zero_iff _ _).1 h).2
  have hne' : v089293 g.natDegree g ≠ 0 := fun h ↦ hg0 <| by
    rw [← w232234 (le_refl g.natDegree), h, map_zero]
  have := hR _ (v972871 hΔ (gcd_dvd_right _ _)) (v972871 hΦ (gcd_dvd_left _ _))
  rwa [(v786488 g.natDegree g).totalDegree hne'] at this

end

section

theorem w366945 {R S ι : Type} [CommSemiring R] [CommSemiring S]
    {f : R →+* S} (hf : Function.Injective f) {φ : MvPolynomial ι R} {n : ℕ}
    (h : (MvPolynomial.map f φ).IsHomogeneous n) : φ.IsHomogeneous n :=
  h.of_map hf

end

section

theorem w119904 {R : Type} [CommRing R] {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (hp : p.IsHomogeneous n) (μ x z : R) :
    MvPolynomial.eval ![μ * x, μ * z] p = μ ^ n * MvPolynomial.eval ![x, z] p := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [← w697161 hp he]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, pow_add]
  ring

theorem w351137 {R : Type} [CommRing R] {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (hp : p.IsHomogeneous n) (i : Fin 2) : (MvPolynomial.pderiv i p).IsHomogeneous (n - 1) :=
  hp.pderiv

end

section
variable {R : Type} [CommRing R]

private theorem w671063 (p : MvPolynomial (Fin 2) R) :
    MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p = w295700 p :=
  rfl

theorem w301819 (p : MvPolynomial (Fin 2) R) (k : ℕ) :
    (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff k =
      ∑ e ∈ p.support.filter (fun e ↦ e 1 = k), p.coeff e := by
  simp_rw [w671063, w344811, Finset.sum_filter, eq_comm]

theorem w042848 (p : MvPolynomial (Fin 2) R) (k : ℕ) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → R[X]) p).coeff k =
      ∑ e ∈ p.support.filter (fun e ↦ e 0 = k), p.coeff e := by
  simp [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Fin.prod_univ_two, Finset.sum_filter,
    eq_comm]

theorem w393080 {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (hp : p.IsHomogeneous n) {e e' : Fin 2 →₀ ℕ} (he : e ∈ p.support) (w681963 : e' ∈ p.support)
    (i : Fin 2) (h : e i = e' i) : e = e' :=
  w673517 hp (w697161 hp w681963) he i h

theorem w152062 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n)
    {e : Fin 2 →₀ ℕ} (he : e ∈ p.support) (i : Fin 2) :
    ∑ e' ∈ p.support.filter (fun e' ↦ e' i = e i), p.coeff e' = p.coeff e :=
  Finset.sum_eq_single_of_mem e (Finset.mem_filter.2 ⟨he, rfl⟩) fun _ hb hbe ↦
    absurd (w393080 hp (Finset.mem_filter.1 hb).1 he i
      (Finset.mem_filter.1 hb).2) hbe

theorem w314758 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n)
    (k : ℕ) :
    (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff k = 0 ∨
      ∃ e, (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff k = p.coeff e :=
  Or.inr (w898974 hp k)

theorem w744057 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) :
    (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff n = p.coeff (Finsupp.single 1 n) := by
  have h := w048998 hp (Finsupp.single 1 n) (by simp)
  rwa [Finsupp.single_eq_same] at h

theorem w583992 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n)
    (h0 : p ≠ 0) : MvPolynomial.aeval (![X, 1] : Fin 2 → R[X]) p ≠ 0 := by
  obtain ⟨e, he⟩ := MvPolynomial.ne_zero_iff.1 h0
  intro hq
  have h := congrArg (coeff · (e 0)) hq
  simp only [coeff_zero, w042848,
    w152062 hp (MvPolynomial.mem_support_iff.2 he) 0] at h
  exact he h

theorem w496658 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → R[X]) p).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ ?_
  rw [w042848]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  rw [Finset.mem_filter] at he
  have := w697161 hp he.1
  omega

end

section

theorem w450815 {K : Type} [Field K] (p : MvPolynomial (Fin 2) K) (x : K) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → K[X]) p).eval x = MvPolynomial.eval ![x, 1] p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih => fin_cases i <;> simp [ih]

theorem w313900 {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (p : MvPolynomial (Fin 2) R) (x : S) :
    Polynomial.aeval x (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p) =
      MvPolynomial.eval ![1, x] (MvPolynomial.map (algebraMap R S) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih => fin_cases i <;> simp [ih]

end

end w403962
