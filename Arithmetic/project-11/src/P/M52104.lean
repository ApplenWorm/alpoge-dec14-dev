import P.M51297

noncomputable section
namespace w403962.w897473
open Polynomial

private theorem w883142 {K : Type} [Field K] (u : K[X][X]) (h : K[X]) :
    ∃ m ρ : K[X][X], u = C h * m + ρ ∧ ∀ i, ρ.coeff i = u.coeff i % h := by
  refine ⟨∑ i ∈ u.support, monomial i (u.coeff i / h),
    ∑ i ∈ u.support, monomial i (u.coeff i % h), ?_, fun j => ?_⟩
  · ext1 j
    rw [coeff_add, coeff_C_mul, finsetSum_coeff, finsetSum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with hj
    · exact (EuclideanDomain.div_add_mod _ _).symm
    · rw [notMem_support_iff.1 hj]; simp
  · rw [finsetSum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with hj
    · rfl
    · rw [notMem_support_iff.1 hj, EuclideanDomain.zero_mod]

private theorem w372360 {K : Type} [Field K] {a : ℕ} {n : ℤ} {x : K[X][X]}
    (hx : w476273 a n x) (k : ℕ) : w476273 a (k * n) (x ^ k) := by
  induction k with
  | zero => simpa using w476273.w795537 (K := K) (a := a) 0 0
  | succ k ih => simpa [pow_succ, add_mul] using ih.mul hx

theorem w577986 {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {a N : ℕ} {G b c : K[X][X]} {Δ : K[X]} (hA : w193718 p a N G b c Δ)
    (hp : 12 * a * N ^ 2 < p) {q qs w020806 R R' : K[X][X]}
    (h : w660772 p G b c Δ q qs w020806 R R') (hR : w532386 p a N 0 R R') :
    ∃ q' w939531 w558500 : K[X][X], w660772 p G b c Δ q' w939531 w558500 R R' ∧
      w476273 a (w218196 p a N : ℕ) q' ∧
      w476273 a ((w218196 p a N : ℤ) - (a + 1) * p) w939531 ∧
      w476273 a ((w218196 p a N : ℤ) - 2 * p) w558500 := by
  obtain ⟨r1, r2⟩ := h
  obtain ⟨w963894, w653749⟩ := hR
  have hG := hA.monic
  have hpp : p.Prime := Fact.out
  have w350689 := hA.one_le
  have hN2 := hA.two_le
  have w417284 : G ≠ 1 := by
    rintro rfl; have := hA.natDegree_eq; rw [natDegree_one] at this; omega
  have w214820 : (Δ ^ p).natDegree = p * (a * N * (N - 1)) := by
    rw [natDegree_pow, hA.w060258]
  have w701250 : (Δ ^ p).natDegree ≠ 0 := by
    rw [w214820]
    exact (Nat.mul_pos hpp.pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))).ne'
  have w767044 : Δ ^ p ≠ 0 := fun h => w701250 (by rw [h, natDegree_zero])
  rw [← w214820] at w963894 w653749
  have hp' : (12 : ℤ) * a * N ^ 2 < p := by exact_mod_cast hp
  have w440422 : (1 : ℤ) ≤ a := by exact_mod_cast w350689
  have w193780 : (2 : ℤ) ≤ N := by exact_mod_cast hN2
  have haN : (0 : ℤ) ≤ a * N := by positivity
  have key : (a : ℤ) * N < p := by
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ 12 * N by linarith) haN]
  have w308790 : (0 : ℤ) ≤ p * a * N := by positivity
  have w580543 : (1 : ℤ) ≤ a * (N - 1) := by nlinarith
  have w514300 : w476273 a (a * N - a) (derivative G) := hA.w344710.w264976
  have w628235 : w476273 a (a * N - 1) (w950630 G) := hA.w344710.w395097
  have w598157 : ∀ (n : ℤ) (x Y : K[X][X]), C (Δ ^ p) * x = Y → w476273 a n Y →
      w476273 a (n - (Δ ^ p).natDegree) x := fun n x Y w364623 hY =>
    (w476273.w026871 w767044).1 (by rw [sub_add_cancel, w364623]; exact hY)
  have w245098 : ∀ {n : ℤ} {u : K[X][X]}, w476273 a n u → w476273 a n (u %ₘ G) := fun hu =>
    (w476273.w925325 hG hA.natDegree_eq hA.w344710 hu).1
  obtain ⟨m, ρ, hu, hρ⟩ := w883142 ((b ^ p * qs) %ₘ G) (Δ ^ p)
  have w013593 : w476273 a ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1)) ρ := by
    intro i hi
    have hui : ((b ^ p * qs) %ₘ G).coeff i ≠ 0 := by
      intro h; apply hi; rw [hρ, h, EuclideanDomain.zero_mod]
    have h1 : (ρ.coeff i).natDegree < (Δ ^ p).natDegree := by
      rw [hρ]; exact natDegree_mod_lt _ w701250
    have h2 := le_natDegree_of_ne_zero hui
    have h3 := natDegree_modByMonic_lt (b ^ p * qs) hG w417284
    rw [hA.natDegree_eq] at h3
    have h4 : ((ρ.coeff i).natDegree : ℤ) + 1 ≤ (Δ ^ p).natDegree := by exact_mod_cast h1
    have h5 : (i : ℤ) + 1 ≤ N := by exact_mod_cast (show i + 1 ≤ N by omega)
    nlinarith
  have w062960 : ∀ x : K[X][X], AdjoinRoot.mk G (x %ₘ G) = AdjoinRoot.mk G x := fun x =>
    AdjoinRoot.mk_eq_mk.2 ⟨-(x /ₘ G), by linear_combination modByMonic_add_div x G⟩
  have hD : AdjoinRoot.mk G (C Δ) ^ p =
      AdjoinRoot.mk G b ^ p * AdjoinRoot.mk G (derivative G) ^ p := by
    rw [AdjoinRoot.mk_eq_mk.2 hA.w577594, map_mul, mul_pow]
  have e1 := AdjoinRoot.mk_eq_zero.2 r1
  have e2 := AdjoinRoot.mk_eq_zero.2 r2
  have w012213 := congrArg (AdjoinRoot.mk G) hu
  simp only [map_sub, map_mul, map_pow, map_add, w062960] at e1 e2 w012213
  have hlt : ∀ x : K[X][X], (C (Δ ^ p) * (x %ₘ G)).degree < G.degree := fun x => by
    rw [degree_C_mul w767044]; exact degree_modByMonic_lt _ hG
  have heq : ∀ x y : K[X][X], AdjoinRoot.mk G (C (Δ ^ p) * x - y) = 0 →
      C (Δ ^ p) * (x %ₘ G) = y %ₘ G := fun x y hxy => by
    refine sub_eq_zero.1 (eq_zero_of_dvd_of_degree_lt ?_
      ((degree_sub_le _ _).trans_lt (max_lt (hlt x) (degree_modByMonic_lt _ hG))))
    rw [← AdjoinRoot.mk_eq_zero]; simpa only [map_sub, map_mul, w062960] using hxy
  have hq : C (Δ ^ p) * ((q - c * m) %ₘ G) = (R + c * ρ) %ₘ G := heq _ _ (by
    simp only [map_sub, map_mul, map_pow, map_add]
    linear_combination e1 + AdjoinRoot.mk G c * w012213)
  have hs : C (Δ ^ p) * ((qs - derivative G ^ p * m) %ₘ G) = (derivative G ^ p * ρ) %ₘ G :=
    heq _ _ (by
      simp only [map_sub, map_mul, map_pow]
      linear_combination AdjoinRoot.mk G qs * hD + AdjoinRoot.mk G (derivative G) ^ p * w012213)
  have ht : C (Δ ^ p) * ((w020806 - w950630 G ^ p * m) %ₘ G) = (R' + w950630 G ^ p * ρ) %ₘ G :=
    heq _ _ (by
      simp only [map_sub, map_mul, map_pow, map_add]
      linear_combination e2 + AdjoinRoot.mk G (w950630 G) ^ p * w012213)
  refine ⟨(q - c * m) %ₘ G, (qs - derivative G ^ p * m) %ₘ G, (w020806 - w950630 G ^ p * m) %ₘ G,
    ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, w062960]
    linear_combination e1 - AdjoinRoot.mk G c * AdjoinRoot.mk G m * hD
  · rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, w062960]
    linear_combination e2 - AdjoinRoot.mk G (w950630 G) ^ p * AdjoinRoot.mk G m * hD
  · have w011574 : w476273 a (p * a * N + ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1))) R :=
      w963894.mono (by linarith)
    refine (w598157 _ _ _ hq (w245098 (w011574.add (hA.w480603.mul w013593)))).mono ?_
    unfold w218196; push_cast; nlinarith
  · refine (w598157 _ _ _ hs (w245098 ((w372360 w514300 p).mul w013593))).mono ?_
    unfold w218196; push_cast; nlinarith
  · have w011574 : w476273 a (p * (a * N - 1) + ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1))) R' :=
      w653749.mono (by nlinarith)
    refine (w598157 _ _ _ ht (w245098 (w011574.add ((w372360 w628235 p).mul w013593)))).mono ?_
    unfold w218196; push_cast; nlinarith

end w403962.w897473
