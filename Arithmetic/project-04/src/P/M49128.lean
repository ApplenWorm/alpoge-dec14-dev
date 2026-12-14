module
public import P.M39924

@[expose] public section

namespace w387988.v622112


open Polynomial
open scoped NNReal

noncomputable def w376912 {R K : Type*} [CommRing R] [Field K] (f : R →+* K)
    (Q : Polynomial (MvPolynomial (Fin 2) R)) (a : K) : K[X][X] :=
  Q.map (MvPolynomial.eval₂Hom (Polynomial.C.comp f) ![Polynomial.C a, Polynomial.X])

noncomputable def w147784 {K : Type*} [Field K] (Q : K[X][X]) (x : K) (e : ℕ) : K[X] :=
  ∑ i ∈ Finset.range (Q.natDegree + 1),
    C (((Q.coeff i) /ₘ (X - C x) ^ ((Q.natDegree - i) * e)).eval x) * X ^ i

theorem w693768 {K : Type*} [Field K] {Q : K[X][X]} (hQ : Q.Monic) (x : K) (e : ℕ) :
    (w147784 Q x e).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one Q.natDegree
  · refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  · simp only [w147784, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single Q.natDegree]
    · simp [hQ.coeff_natDegree]
    · intro b _ hb
      simp [Ne.symm hb]
    · intro h
      simp at h

theorem w761143 {K E : Type*} [Field K] [Field E] (σ : K →+* E) (Q : K[X][X]) (x : K)
    (e : ℕ) : (w147784 Q x e).map σ = w147784 (Q.map (mapRingHom σ)) (σ x) e := by
  have hinj : Function.Injective (mapRingHom σ) := map_injective σ σ.injective
  have w795580 : (Q.map (mapRingHom σ)).natDegree = Q.natDegree :=
    natDegree_map_eq_of_injective hinj Q
  have key : ∀ i, σ (((Q.coeff i) /ₘ (X - C x) ^ ((Q.natDegree - i) * e)).eval x) =
      (((Q.coeff i).map σ) /ₘ (X - C (σ x)) ^ ((Q.natDegree - i) * e)).eval (σ x) := by
    intro i
    rw [← eval₂_at_apply, ← eval_map, map_divByMonic σ ((monic_X_sub_C x).pow _)]
    simp [Polynomial.map_pow]
  simp only [w147784, w795580, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow,
    map_X, coeff_map, coe_mapRingHom, key]

private lemma w593598 {K : Type*} [Field K] (v : Valuation K ℝ≥0) {t : K}
    {r w S : ℝ≥0} (ht : v t ≤ r) (G : K[X])
    (h : ∀ m, v (((X - C t) * G).coeff m) * (r ^ m * w) ≤ S) (m : ℕ) :
    v (G.coeff m) * (r ^ m * (r * w)) ≤ S := by
  suffices H : ∀ n m, G.natDegree < m + n → v (G.coeff m) * (r ^ m * (r * w)) ≤ S from
    H (G.natDegree + 1) m (by omega)
  intro n
  induction n with
  | zero =>
    intro m hm
    rw [coeff_eq_zero_of_natDegree_lt (by simpa using hm)]
    simp
  | succ n ih =>
    intro m hm
    have h1 := ih (m + 1) (by omega)
    have hc : G.coeff m = ((X - C t) * G).coeff (m + 1) + t * G.coeff (m + 1) := by
      rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]
      ring
    rw [hc]
    have hA : v (((X - C t) * G).coeff (m + 1)) * (r ^ m * (r * w)) ≤ S := by
      calc _ = v (((X - C t) * G).coeff (m + 1)) * (r ^ (m + 1) * w) := by ring
        _ ≤ S := h (m + 1)
    have hB : v (t * G.coeff (m + 1)) * (r ^ m * (r * w)) ≤ S := by
      calc v (t * G.coeff (m + 1)) * (r ^ m * (r * w))
          ≤ r * v (G.coeff (m + 1)) * (r ^ m * (r * w)) := by
            rw [map_mul]
            gcongr
        _ = v (G.coeff (m + 1)) * (r ^ (m + 1) * (r * w)) := by ring
        _ ≤ S := h1
    calc _ ≤ max (v (((X - C t) * G).coeff (m + 1))) (v (t * G.coeff (m + 1))) *
          (r ^ m * (r * w)) := mul_le_mul_of_nonneg_right (v.map_add _ _) (by positivity)
      _ ≤ S := by
        rcases le_total (v (((X - C t) * G).coeff (m + 1))) (v (t * G.coeff (m + 1))) with
          hle | hle
        · rw [max_eq_right hle]
          exact hB
        · rw [max_eq_left hle]
          exact hA

private lemma w687702 {K : Type*} [Field K] (v : Valuation K ℝ≥0) {t : K}
    {r : ℝ≥0} (ht : v t ≤ r) (k : ℕ) :
    ∀ (G : K[X]) (w S : ℝ≥0), (∀ m, v (((X - C t) ^ k * G).coeff m) * (r ^ m * w) ≤ S) →
      ∀ m, v (G.coeff m) * (r ^ m * (r ^ k * w)) ≤ S := by
  induction k with
  | zero =>
    intro G w S h m
    simpa using h m
  | succ k ih =>
    intro G w S h m
    have h' := ih ((X - C t) * G) w S (by simpa only [pow_succ, mul_assoc] using h)
    calc _ = v (G.coeff m) * (r ^ m * (r * (r ^ k * w))) := by ring
      _ ≤ S := w593598 v ht G h' m

private lemma w296117 {K : Type*} [Field K] (v : Valuation K ℝ≥0) {t : K} {r B : ℝ≥0}
    (ht : v t ≤ r) (G : K[X]) (h : ∀ m, v (G.coeff m) * r ^ m ≤ B) : v (G.eval t) ≤ B := by
  rw [eval_eq_sum_range]
  refine v.map_sum_le fun i _ => ?_
  rw [map_mul, map_pow]
  calc v (G.coeff i) * v t ^ i ≤ v (G.coeff i) * r ^ i := by gcongr
    _ ≤ B := h i

private lemma w740858 {K : Type*} [Field K] (v : Valuation K ℝ≥0) (d : ℕ)
    (a : ℕ → K) (B : ℝ≥0) (ha : ∀ i < d, v (a i) ≤ B ^ (d - i)) (y : K)
    (hy : ∑ i ∈ Finset.range d, a i * y ^ i + y ^ d = 0) : v y ≤ B := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 < v y := lt_of_le_of_lt (by positivity) hlt
  have w590547 : y ^ d = -∑ i ∈ Finset.range d, a i * y ^ i := by linear_combination hy
  have hsum : v (∑ i ∈ Finset.range d, a i * y ^ i) < v y ^ d := by
    refine v.map_sum_lt (pow_ne_zero _ hpos.ne') fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [map_mul, map_pow]
    calc v (a i) * v y ^ i ≤ B ^ (d - i) * v y ^ i := by
          gcongr
          exact ha i hi'
      _ < v y ^ (d - i) * v y ^ i :=
          mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt (by positivity) (by omega)) (pow_pos hpos _)
      _ = v y ^ d := by rw [← pow_add, Nat.sub_add_cancel hi'.le]
  have h3 : v y ^ d = v (∑ i ∈ Finset.range d, a i * y ^ i) := by
    rw [← map_pow, w590547, Valuation.map_neg]
  exact hsum.ne h3.symm

theorem w494706 {K : Type*} [Field K] (v : Valuation K ℝ≥0)
    (Q : K[X][X]) (hQ : Q.Monic) (x₀ x₁ : K) (e : ℕ) (μ : ℝ) (r : ℝ≥0) (hr : 0 < r) (hr1 : r ≤ 1)
    (hx : v (x₁ - x₀) ≤ r)
    (w157548 : ∀ i, (X - C x₁) ^ ((Q.natDegree - i) * e) ∣ Q.coeff i)
    (w685657 : ∀ i m, v (((Q.coeff i).comp (X + C x₀)).coeff m) * r ^ m ≤
      r ^ (((Q.natDegree - i : ℕ) : ℝ) * μ))
    (y : K) (hy : (w147784 Q x₁ e).IsRoot y) : v y ≤ r ^ (μ - e) := by
  have hlead : Q.coeff Q.natDegree = 1 := hQ.coeff_natDegree
  set d := Q.natDegree with hd
  set B : ℝ≥0 := r ^ (μ - e) with hB
  let a : ℕ → K := fun i => ((Q.coeff i) /ₘ (X - C x₁) ^ ((d - i) * e)).eval x₁
  have ha : ∀ i < d, v (a i) ≤ B ^ (d - i) := by
    intro i hi
    set k := (d - i) * e with hk
    set q := (Q.coeff i) /ₘ (X - C x₁) ^ k with hq
    have hP : ((X - C x₁) ^ k).Monic := (monic_X_sub_C x₁).pow k
    have w173639 : Q.coeff i = (X - C x₁) ^ k * q := by
      have := modByMonic_add_div (Q.coeff i) ((X - C x₁) ^ k)
      rw [(modByMonic_eq_zero_iff_dvd hP).mpr (w157548 i), zero_add] at this
      exact this.symm
    have hcomp : (Q.coeff i).comp (X + C x₀) = (X - C (x₁ - x₀)) ^ k * q.comp (X + C x₀) := by
      rw [w173639, mul_comp, pow_comp, sub_comp, X_comp, C_comp, C_sub]
      ring
    have h1 := w687702 v hx k (q.comp (X + C x₀)) 1
      (r ^ (((d - i : ℕ) : ℝ) * μ)) (fun m => by rw [← hcomp, mul_one]; exact w685657 i m)
    have h2 : ∀ m, v ((q.comp (X + C x₀)).coeff m) * r ^ m ≤
        r ^ (((d - i : ℕ) : ℝ) * μ) / r ^ k := by
      intro m
      rw [le_div_iff₀ (pow_pos hr k)]
      calc _ = v ((q.comp (X + C x₀)).coeff m) * (r ^ m * (r ^ k * 1)) := by ring
        _ ≤ _ := h1 m
    have hai : a i = (q.comp (X + C x₀)).eval (x₁ - x₀) := by
      rw [eval_comp]
      simp [a, q, k]
    rw [hai]
    refine (w296117 v hx _ h2).trans (le_of_eq ?_)
    rw [hB, ← NNReal.rpow_natCast r k, ← NNReal.rpow_natCast _ (d - i), ← NNReal.rpow_mul,
      ← NNReal.rpow_sub hr.ne']
    congr 1
    rw [hk, Nat.cast_mul]
    ring
  have hy' : ∑ i ∈ Finset.range d, a i * y ^ i + y ^ d = 0 := by
    simp only [IsRoot, w147784, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] at hy
    rw [Finset.sum_range_succ, ← hd] at hy
    simpa [a, hlead, hQ.leadingCoeff] using hy
  exact w740858 v d a B ha y hy'

end w387988.v622112
