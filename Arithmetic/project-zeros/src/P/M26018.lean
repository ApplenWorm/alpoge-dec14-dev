module
public import P.M26214
public import P.M85138
public import P.M19127
public import P.M29584

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace w920300.v493898.w704916.w453591

open w357961 w883580 w883580.Field w903466

theorem w090501 {K : Type} [CommRing K] (Q F : K[X]) {n r : ℕ} (hr : r < n) :
    ∑ j : Fin n, (Q * X ^ (j : ℕ)).coeff r * F.coeff j = (Q * F).coeff r := by
  rw [mul_comm Q F, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a c => F.coeff a * Q.coeff c)]
  simp only [Fin.sum_univ_eq_sum_range (fun j => (Q * X ^ j).coeff r * F.coeff j) n]
  simp_rw [coeff_mul_X_pow', ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hs : (Finset.range n).filter (fun j => j ≤ r) = Finset.range (r + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hs]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem w769242 {K : Type} [CommRing K] (Q R : K[X]) (n : ℕ) :
    w904492.w165934 Q n n * w904492.w165934 R n n = w904492.w165934 (Q * R) n n := by
  ext r i
  simp only [Matrix.mul_apply, w904492.w165934]
  rw [w090501 Q (R * X ^ (i : ℕ)) r.2, mul_assoc]

theorem w538107 {K : Type} [Field K] (Q : K[X]) (hQ : Q.coeff 0 ≠ 0) (n : ℕ) :
    ∃ R : K[X], w904492.w165934 Q n n * w904492.w165934 R n n = 1 := by
  have hX : IsCoprime (X ^ n : K[X]) Q := by
    apply IsCoprime.pow_left
    rw [Irreducible.coprime_iff_not_dvd irreducible_X, X_dvd_iff]
    exact hQ
  obtain ⟨a, c, hac⟩ := hX
  refine ⟨c, ?_⟩
  rw [w769242]
  have w894379 : Q * c = 1 - a * X ^ n := by rw [← hac]; ring
  ext r i
  simp only [w904492.w165934, Matrix.one_apply]
  rw [w894379, sub_mul, one_mul, coeff_sub, mul_assoc, ← pow_add, coeff_mul_X_pow', coeff_X_pow]
  have hr : ¬ (n + (i : ℕ) ≤ r) := by omega
  rw [if_neg hr, sub_zero]; simp only [Fin.ext_iff]

section Blocks

variable {L : Type} [Field L] {k m : ℕ}

def w683382 (f : Fin k → Matrix (Fin m) (Fin m) L) : Matrix (Fin k × Fin m) (Fin k × Fin m) L :=
  Matrix.of fun p p' => if p.1 = p'.1 then f p.1 p.2 p'.2 else 0

theorem w687994 (f g : Fin k → Matrix (Fin m) (Fin m) L) : w683382 f * w683382 g = w683382 fun v => f v * g v := by
  ext p p'
  simp only [w683382, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p.1]
  · by_cases hp : p.1 = p'.1
    · simp [hp, Matrix.mul_apply]
    · simp [hp]
  · intro w _ hw
    simp [Ne.symm hw]
  · simp

theorem w051372 : w683382 (fun _ : Fin k => (1 : Matrix (Fin m) (Fin m) L)) = 1 := by
  ext p p'
  simp only [w683382, Matrix.of_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h1 : p.1 = p'.1 <;> by_cases h2 : p.2 = p'.2 <;> simp [h1, h2]

end Blocks

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {k : ℕ}

theorem w634196 (E : h.w555175 k) (b : ℕ) :
    (w902066.w289933 E b).map (algebraMap (𝓞 L) L) =
      w683382 fun v => w904492.w165934 ((w902066.w827376 E b v).map (algebraMap (𝓞 L) L)) (2 * b) (2 * b) := by
  ext p p'
  simp only [w902066.w289933, w683382, Matrix.map_apply, Matrix.of_apply]
  split_ifs
  · simp only [w904492.w165934, ← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  · simp

theorem w169323 (E : h.w555175 k) (b : ℕ) :
    (toF (v042171 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (w779527 k b)) L) *
      (toF (v024928 E b) : Matrix (Fin (w779527 k b)) (Fin k × Fin (2 * b)) L) =
      w683382 fun v => w904492.w165934 ((w902066.w827376 E b v).map (algebraMap (𝓞 L) L)) (2 * b) (2 * b) := by
  rw [← Matrix.map_mul, w902066.w825689, w634196]

theorem w333260 (z : Fin k → h.W.M.F) (b : ℕ) (q : Fin k → L[X]) :
    v747052.Sub.map (w683382 fun v => w904492.w165934 (q v) (2 * b) (2 * b)) (v515891 h z b) ≤ v515891 h z b := by
  rw [v747052.Sub.w122697, v747052.Sub.v186788]
  intro x hx
  rw [v747052.Sub.v205885]
  unfold v515891 at hx ⊢
  rw [w904492.w380618] at hx ⊢
  intro p
  rw [w830422]
  have e : (fun _ : Unit => ∑ p', (w683382 fun v => w904492.w165934 (q v) (2 * b) (2 * b)) p p' • x p') =
      ∑ p', (w683382 fun v => w904492.w165934 (q v) (2 * b) (2 * b)) p p' • (fun _ : Unit => x p') := by
    funext u; simp [Finset.sum_apply]
  rw [e]
  refine Submodule.sum_mem _ fun p' _ => ?_
  by_cases hp : p.1 = p'.1 ∧ (p'.2 : ℕ) ≤ p.2
  · refine Submodule.smul_mem _ _ ?_
    have hle : (z p'.1).step ((b : ℝ) - (p'.2 : ℝ)) ≤ (z p.1).step ((b : ℝ) - (p.2 : ℝ)) := by
      rw [hp.1]
      apply (z p'.1).anti
      have : ((p'.2 : ℕ) : ℝ) ≤ (p.2 : ℕ) := by exact_mod_cast hp.2
      linarith
    exact v747052.Sub.v186788.mp hle (hx p')
  · have h0 : (w683382 fun v => w904492.w165934 (q v) (2 * b) (2 * b)) p p' = 0 := by
      simp only [w683382, Matrix.of_apply, w904492.w165934]
      split_ifs with h1
      · rw [coeff_mul_X_pow', if_neg fun hle => hp ⟨h1, hle⟩]
      · rfl
    rw [h0, zero_smul]; exact Submodule.zero_mem _

theorem w259770 (E : h.w555175 k) (z : Fin k → h.W.M.F) (b : ℕ) :
    v747052.Sub.map ((toF (v042171 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (w779527 k b)) L) *
      (toF (v024928 E b) : Matrix (Fin (w779527 k b)) (Fin k × Fin (2 * b)) L)) (v515891 h z b) ≤ v515891 h z b := by
  rw [w169323]
  exact w333260 z b _

theorem w014343 (E : h.w555175 k) (b : ℕ) :
    ((toF (v042171 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (w779527 k b)) L) *
      (toF (v024928 E b) : Matrix (Fin (w779527 k b)) (Fin k × Fin (2 * b)) L)).det ≠ 0 := by
  choose R hR using fun v => w538107 ((w902066.w827376 E b v).map (algebraMap (𝓞 L) L))
    (by rw [Polynomial.coeff_map]; exact NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (w902066.w549652 E b v))
    (2 * b)
  have h1 : (toF (v042171 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (w779527 k b)) L) *
      (toF (v024928 E b) : Matrix (Fin (w779527 k b)) (Fin k × Fin (2 * b)) L) *
        w683382 (fun v => w904492.w165934 (R v) (2 * b) (2 * b)) = 1 := by
    rw [w169323, w687994]
    simp only [hR]
    exact w051372
  intro h0
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h2
  exact zero_ne_one h2

theorem w776822 {ι : Type} [Fintype ι] [DecidableEq ι] {t : Matrix ι ι L} (ht : t.det ≠ 0)
    {X : h.W.M.Sub ι} (hX : v747052.Sub.map t X ≤ X) : v747052.Sub.map t X = X := by
  refine w904492.w042289.w260732 hX ?_
  rw [w904492.w042289.w669972 (w904492.w042289.w489767 ht)]

theorem w165225 (E : h.w555175 k) (h₀ : E.w932892 (0, 1)) :
    algebraMap (𝓞 L) L ((w304344 E).coeff 0) ≠ 0 := by
  have hc : (w304344 E).coeff 0 = ∏ v, E.w858857 v 0 1 := by
    simp [w304344, w282760, w904492.w881701, coeff_zero_prod]
  rw [hc, map_prod]
  refine Finset.prod_ne_zero_iff.mpr fun v _ => ?_
  have w573381 := h₀.2 v
  simp only [w904492.v999155.v957874, mul_zero, mul_one, zero_add] at w573381
  rw [E.cast v] at w573381
  simpa only [toF, Matrix.map_apply] using w573381

end w920300.v493898.w704916.w453591
