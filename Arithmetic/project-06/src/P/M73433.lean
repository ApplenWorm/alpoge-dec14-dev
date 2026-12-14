import P.M65069

noncomputable section
namespace w439130.w660845
open w439130.D hiding w049288 w943200 w456038 w601201 w556601 w792882 w003172 w075576 w093960 w172429
open Polynomial

private theorem w883142 {K : Type} [Field K] (u : K[X][X]) (h : K[X]) :
    ∃ m ρ : K[X][X], u = C h * m + ρ ∧ ∀ i, ρ.coeff i = u.coeff i % h := by
  refine ⟨∑ i ∈ u.support, monomial i (u.coeff i / h), ∑ i ∈ u.support, monomial i (u.coeff i % h), ?_,
    fun j => ?_⟩
  · ext1 j
    rw [coeff_add, coeff_C_mul, finset_sum_coeff, finset_sum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with hj
    · exact (EuclideanDomain.div_add_mod _ _).symm
    · rw [notMem_support_iff.1 hj]; simp
  · rw [finset_sum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with hj
    · rfl
    · rw [notMem_support_iff.1 hj, EuclideanDomain.zero_mod]

private theorem w372229 {K : Type} [Field K] {G x y : K[X][X]} (h : G ∣ x - y)
    (hx : x.degree < G.degree) (hy : y.degree < G.degree) : x = y :=
  sub_eq_zero.1 (eq_zero_of_dvd_of_degree_lt h ((degree_sub_le x y).trans_lt (max_lt hx hy)))

theorem w811784 (h0 : w399559) : w261675 := by
  unfold w261675
  intro K _ _ p _ _ a N G b c Δ hA hp q qs w020806 R R' hrep w387345
  unfold w399559 at h0
  obtain ⟨hmul, w081924, hmono, hdt, w197245, w245098, w181380, w295639⟩ := h0 K a
  obtain ⟨r1, r2⟩ := hrep
  obtain ⟨w963894, w653749⟩ := w387345
  have hG := hA.monic
  have hpp : p.Prime := Fact.out
  have w417284 : G ≠ 1 := by
    intro h; have h1 := hA.deg; rw [h, natDegree_one] at h1; have := hA.N2; omega
  have w214820 : (Δ ^ p).natDegree = p * Δ.natDegree := natDegree_pow _ _
  have w701250 : (Δ ^ p).natDegree ≠ 0 := by
    have := hA.w178677
    have : 0 < p * Δ.natDegree := Nat.mul_pos hpp.pos (by omega)
    omega
  have w767044 : Δ ^ p ≠ 0 := fun h => w701250 (by rw [h, natDegree_zero])
  rw [← w214820] at w963894 w653749
  have hp' : (30 : ℤ) * a * N ^ 2 < p := by exact_mod_cast hp
  have w350689 : (1 : ℤ) ≤ a := by exact_mod_cast hA.a1
  have hN2 : (2 : ℤ) ≤ N := by exact_mod_cast hA.N2
  have haN : (0 : ℤ) ≤ a * N := by positivity
  have key : (a : ℤ) * N < p := by
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ 30 * N by linarith) haN]
  have w308790 : (0 : ℤ) ≤ p * a * N := by positivity
  have w580543 : (1 : ℤ) ≤ a * (N - 1) := by nlinarith
  have w038838 : (0 : ℤ) ≤ v407895 p N := Nat.cast_nonneg _
  have w352017 : w654877 a 0 (1 : K[X][X]) := by simpa using w295639 0 0
  have w174656 : ∀ (k : ℕ) (n : ℤ) (x : K[X][X]), w654877 a n x → w654877 a (k * n) (x ^ k) := by
    intro k n x hx
    induction k with
    | zero => simpa using w352017
    | succ k ih =>
      rw [pow_succ, show ((k + 1 : ℕ) : ℤ) * n = k * n + n by push_cast; ring]
      exact hmul _ _ _ _ ih hx
  have w514300 : w654877 a (a * N - a) (derivative G) := w197245 _ _ hA.w289551
  have w628235 : w654877 a (a * N - 1) (v409239 G) := hdt _ _ hA.w289551
  have w598157 : ∀ (n : ℤ) (x Y : K[X][X]), C (Δ ^ p) * x = Y → w654877 a n Y →
      w654877 a (n - (Δ ^ p).natDegree) x := fun n x Y w364623 hY =>
    (w181380 (n - (Δ ^ p).natDegree) (Δ ^ p) x w767044).1 (by rw [sub_add_cancel, w364623]; exact hY)
  obtain ⟨m, ρ, hu, hρ⟩ := w883142 ((b ^ p * qs) %ₘ G) (Δ ^ p)
  have w013593 : w654877 a ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1)) ρ := by
    intro i hi
    have hui : ((b ^ p * qs) %ₘ G).coeff i ≠ 0 := by
      intro h; apply hi; rw [hρ, h, EuclideanDomain.zero_mod]
    have h1 : (ρ.coeff i).natDegree < (Δ ^ p).natDegree := by
      rw [hρ]; exact natDegree_mod_lt _ w701250
    have h2 := le_natDegree_of_ne_zero hui
    have h3 := natDegree_modByMonic_lt (b ^ p * qs) hG w417284
    rw [hA.deg] at h3
    have h4 : ((ρ.coeff i).natDegree : ℤ) + 1 ≤ (Δ ^ p).natDegree := by exact_mod_cast h1
    have h5 : (i : ℤ) + 1 ≤ N := by exact_mod_cast (show i + 1 ≤ N by omega)
    nlinarith
  have w062960 : ∀ x : K[X][X], AdjoinRoot.mk G (x %ₘ G) = AdjoinRoot.mk G x := fun x =>
    AdjoinRoot.mk_eq_mk.2 ⟨-(x /ₘ G), by linear_combination modByMonic_add_div x G⟩
  have hD : AdjoinRoot.mk G (C Δ) ^ p = AdjoinRoot.mk G b ^ p * AdjoinRoot.mk G (derivative G) ^ p := by
    rw [AdjoinRoot.mk_eq_mk.2 hA.hb, map_mul, mul_pow]
  have e1 := AdjoinRoot.mk_eq_zero.2 r1
  have e2 := AdjoinRoot.mk_eq_zero.2 r2
  have w012213 := congrArg (AdjoinRoot.mk G) hu
  simp only [map_sub, map_mul, map_pow, map_add, w062960] at e1 e2 w012213
  have hlt : ∀ x : K[X][X], (C (Δ ^ p) * (x %ₘ G)).degree < G.degree := fun x => by
    rw [degree_C_mul w767044]; exact degree_modByMonic_lt _ hG
  have hq : C (Δ ^ p) * ((q - c * m) %ₘ G) = (R + c * ρ) %ₘ G := by
    refine w372229 ?_ (hlt _) (degree_modByMonic_lt _ hG)
    rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, map_add, w062960]
    linear_combination e1 + AdjoinRoot.mk G c * w012213
  have hs : C (Δ ^ p) * ((qs - derivative G ^ p * m) %ₘ G) = (derivative G ^ p * ρ) %ₘ G := by
    refine w372229 ?_ (hlt _) (degree_modByMonic_lt _ hG)
    rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, map_add, w062960]
    linear_combination AdjoinRoot.mk G qs * hD + AdjoinRoot.mk G (derivative G) ^ p * w012213
  have ht : C (Δ ^ p) * ((w020806 - v409239 G ^ p * m) %ₘ G) = (R' + v409239 G ^ p * ρ) %ₘ G := by
    refine w372229 ?_ (hlt _) (degree_modByMonic_lt _ hG)
    rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, map_add, w062960]
    linear_combination e2 + AdjoinRoot.mk G (v409239 G) ^ p * w012213
  have w672845 : ∀ x : K[X][X], G ∣ x %ₘ G - x := fun x => AdjoinRoot.mk_eq_mk.1 (w062960 x)
  refine ⟨(q - c * m) %ₘ G, (qs - derivative G ^ p * m) %ₘ G, (w020806 - v409239 G ^ p * m) %ₘ G, ρ, And.intro ?_ ?_, ?_, ?_, ?_,
    hmono _ _ _ (by rw [w214820]; linarith) w013593, by rw [hq]; exact w672845 _, by rw [hs]; exact w672845 _, by rw [ht]; exact w672845 _⟩
  · rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, w062960]
    linear_combination e1 - AdjoinRoot.mk G c * AdjoinRoot.mk G m * hD
  · rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, w062960]
    linear_combination e2 - AdjoinRoot.mk G (v409239 G) ^ p * AdjoinRoot.mk G m * hD
  · have w011574 : w654877 a (p * a * N + ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1))) R :=
      hmono _ _ _ (by linarith) w963894
    have W := w598157 _ _ _ hq (w245098 N _ G _ hG hA.deg hA.w289551 (w081924 _ _ _ w011574 (hmul _ _ _ _ hA.w127315 w013593)).1).1
    refine hmono _ _ _ ?_ W
    unfold D.w601201; push_cast; nlinarith
  · have W := w598157 _ _ _ hs (w245098 N _ G _ hG hA.deg hA.w289551 (hmul _ _ _ _ (w174656 p _ _ w514300) w013593)).1
    refine hmono _ _ _ ?_ W
    unfold D.w601201; push_cast; nlinarith
  · have w011574 : w654877 a (p * (a * N - 1) + ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1))) R' :=
      hmono _ _ _ (by nlinarith) w653749
    have W := w598157 _ _ _ ht
      (w245098 N _ G _ hG hA.deg hA.w289551 (w081924 _ _ _ w011574 (hmul _ _ _ _ (w174656 p _ _ w628235) w013593)).1).1
    refine hmono _ _ _ ?_ W
    unfold D.w601201; push_cast; nlinarith

end w439130.w660845
