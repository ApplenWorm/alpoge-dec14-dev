module
public import P.M05035
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

noncomputable section
namespace w439130.w966260.w930355

open MvPolynomial

namespace w297708

theorem w061178 {ω : ℂ} {n : ℕ} (hω : IsPrimitiveRoot ω n) {m a : ℕ} (hm : m < n)
    (ha : a < n) :
    ∑ j : Fin n, (ω ^ (m + (n - a))) ^ (j : ℕ) = if m = a then (n : ℂ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (ω ^ (m + (n - a))) ^ j)]
  split_ifs with h
  · subst h
    have h1 : ω ^ (m + (n - m)) = 1 := by rw [Nat.add_sub_cancel' hm.le]; exact hω.pow_eq_one
    simp [h1]
  · have w713276 : ω ^ (m + (n - a)) ≠ 1 := by
      rw [Ne, hω.pow_eq_one_iff_dvd]
      rintro ⟨c, hc⟩
      rcases c with _ | _ | c
      · omega
      · omega
      · have h2 : n * 2 ≤ n * (c + 1 + 1) := Nat.mul_le_mul_left n (by omega)
        omega
    rw [geom_sum_eq w713276, div_eq_zero_iff]
    left
    rw [sub_eq_zero, ← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]

theorem w932836 {σ : Type} [Fintype σ] [DecidableEq σ] (P : MvPolynomial σ ℤ) {ω : ℂ} {n : ℕ}
    (hω : IsPrimitiveRoot ω n) (hn : P.totalDegree < n) (a : σ →₀ ℕ) (ha : ∀ i, a i < n) (r : ℂ) :
    ∑ j : σ → Fin n, aeval (fun i => r * ω ^ (j i : ℕ)) P * ∏ i, (ω ^ (n - a i)) ^ (j i : ℕ) =
      (n : ℂ) ^ Fintype.card σ * (∏ i, r ^ a i) * (P.coeff a : ℂ) := by
  classical
  have hd : ∀ d ∈ P.support, ∀ i, d i < n := fun d hdP i =>
    lt_of_le_of_lt ((Finsupp.le_degree i d).trans (le_totalDegree hdP)) hn
  have w354342 : ∀ j : σ → Fin n, aeval (fun i => r * ω ^ (j i : ℕ)) P =
      ∑ d ∈ P.support, (P.coeff d : ℂ) * ∏ i, (r * ω ^ (j i : ℕ)) ^ d i := by
    intro j
    simp only [aeval_def, eval₂_eq', algebraMap_int_eq, eq_intCast]
  have key : ∀ d ∈ P.support, ∑ j : σ → Fin n,
      (∏ i, (r * ω ^ (j i : ℕ)) ^ d i) * ∏ i, (ω ^ (n - a i)) ^ (j i : ℕ) =
      ∏ i, (r ^ d i * if d i = a i then (n : ℂ) else 0) := by
    intro d hdP
    have h1 : ∀ i, r ^ d i * (if d i = a i then (n : ℂ) else 0) =
        ∑ k : Fin n, r ^ d i * (ω ^ (d i + (n - a i))) ^ (k : ℕ) := by
      intro i
      rw [← Finset.mul_sum, w061178 hω (hd d hdP i) (ha i)]
    simp only [h1]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    ring
  calc ∑ j : σ → Fin n, aeval (fun i => r * ω ^ (j i : ℕ)) P * ∏ i, (ω ^ (n - a i)) ^ (j i : ℕ)
      = ∑ d ∈ P.support, (P.coeff d : ℂ) * ∑ j : σ → Fin n,
          (∏ i, (r * ω ^ (j i : ℕ)) ^ d i) * ∏ i, (ω ^ (n - a i)) ^ (j i : ℕ) := by
        simp only [w354342, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ d ∈ P.support, (P.coeff d : ℂ) * ∏ i, (r ^ d i * if d i = a i then (n : ℂ) else 0) :=
        Finset.sum_congr rfl fun d hdP => by rw [key d hdP]
    _ = (P.coeff a : ℂ) * ∏ i, (r ^ a i * (n : ℂ)) := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro d _ hda
          obtain ⟨i, hi⟩ : ∃ i, d i ≠ a i := by
            by_contra h
            exact hda (Finsupp.ext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
          rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
        · intro ha'
          rw [notMem_support_iff.1 ha', Int.cast_zero, zero_mul]
    _ = (n : ℂ) ^ Fintype.card σ * (∏ i, r ^ a i) * (P.coeff a : ℂ) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
        ring

theorem w152162 {σ : Type} [Fintype σ] [DecidableEq σ] (P : MvPolynomial σ ℤ) (M r : ℝ) (hr : 0 ≤ r)
    (hP : ∀ t : σ → ℂ, (∀ i, ‖t i‖ ≤ r) → ‖aeval t P‖ ≤ M) (a : σ →₀ ℕ) :
    |(P.coeff a : ℝ)| * r ^ (∑ i, a i) ≤ M := by
  classical
  have hM : 0 ≤ M := le_trans (norm_nonneg _) (hP (fun _ => 0) (fun _ => by simp [hr]))
  by_cases w745873 : a ∈ P.support
  swap
  · rw [notMem_support_iff.1 w745873, Int.cast_zero, abs_zero, zero_mul]
    exact hM
  have w143865 : P.totalDegree + 1 ≠ 0 := Nat.succ_ne_zero _
  have hω := Complex.isPrimitiveRoot_exp (P.totalDegree + 1) w143865
  have w700684 := hω.norm'_eq_one w143865
  have ha : ∀ i, a i < P.totalDegree + 1 := fun i =>
    Nat.lt_succ_of_le ((Finsupp.le_degree i a).trans (le_totalDegree w745873))
  have h := w932836 P hω (Nat.lt_succ_self _) a ha (r : ℂ)
  set n := P.totalDegree + 1 with hn
  set ω := Complex.exp (2 * Real.pi * Complex.I / n) with w151379
  have hnorm : ‖∑ j : σ → Fin n, aeval (fun i => (r : ℂ) * ω ^ (j i : ℕ)) P *
      ∏ i, (ω ^ (n - a i)) ^ (j i : ℕ)‖ ≤ (n : ℝ) ^ Fintype.card σ * M := by
    calc _ ≤ ∑ j : σ → Fin n, ‖aeval (fun i => (r : ℂ) * ω ^ (j i : ℕ)) P *
          ∏ i, (ω ^ (n - a i)) ^ (j i : ℕ)‖ := norm_sum_le _ _
      _ ≤ ∑ _j : σ → Fin n, M := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul, norm_prod]
          simp only [norm_pow, w700684, one_pow, Finset.prod_const_one, mul_one]
          apply hP
          intro i
          rw [norm_mul, norm_pow, w700684, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg hr]
      _ = (n : ℝ) ^ Fintype.card σ * M := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin]
          push_cast
          ring
  rw [h, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, norm_prod, Complex.norm_intCast] at hnorm
  simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr] at hnorm
  rw [Finset.prod_pow_eq_pow_sum] at hnorm
  have hnpos : (0 : ℝ) < (n : ℝ) ^ Fintype.card σ := by positivity
  have h2 : (n : ℝ) ^ Fintype.card σ * (|(P.coeff a : ℝ)| * r ^ (∑ i, a i)) ≤
      (n : ℝ) ^ Fintype.card σ * M := by
    calc _ = (n : ℝ) ^ Fintype.card σ * r ^ (∑ i, a i) * |(P.coeff a : ℝ)| := by ring
      _ ≤ _ := hnorm
  exact le_of_mul_le_mul_left h2 hnpos

theorem w567542 {X : ℕ} (hX : 2 ≤ X) : ∀ b : ℕ, b + 1 ≤ X ^ b
  | 0 => by simp
  | b + 1 => by
      have ih := w567542 hX b
      rw [pow_succ]
      nlinarith

theorem w797177 {s b : ℕ} (P : w222586 s) (hP : P.totalDegree ≤ b) :
    P.support.card ≤ (b + 1) ^ s := by
  classical
  have hle : ∀ a ∈ P.support, ∀ i, a i ≤ b := fun a ha i =>
    ((Finsupp.le_degree i a).trans (le_totalDegree ha)).trans hP
  have h := Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin s → Fin (b + 1))))
    (fun (a : Fin s →₀ ℕ) (i : Fin s) => (⟨min (a i) b, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (b + 1)))
    (fun a _ => Finset.mem_coe.2 (Finset.mem_univ _)) (by
      intro a ha a' ha' e
      ext i
      have e' := congrArg Fin.val (congrFun e i)
      simp only at e'
      rwa [min_eq_left (hle a ha i), min_eq_left (hle a' ha' i)] at e')
  simpa [Fintype.card_fun, Fintype.card_fin] using h

end w297708

open w297708 in
theorem w629616 : w297708 := by
  intro w095606 X b s P hX hH
  have w107972 : ∀ (t : Fin s → ℂ) (r : ℝ), 1 ≤ r → (∀ i, ‖t i‖ ≤ r) →
      ‖aeval t P‖ ≤ ((X : ℝ) * r) ^ b := by
    intro t r hr ht
    obtain ⟨χ, hχ⟩ := w095606 s t
    have e : ∀ Q : w222586 s, χ (v671116 Q) = aeval t Q := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C c =>
        rw [aeval_C, algebraMap_int_eq, eq_intCast]
        exact eq_intCast ((χ.comp v671116).comp C) c
      | add p q hp hq =>
        rw [map_add, map_add, hp, hq, map_add]
      | mul_X p i hp =>
        rw [map_mul, map_mul, hp, hχ i, map_mul, aeval_X]
    rw [← e P]
    exact hH χ r hr fun i => by rw [hχ i]; exact ht i
  have w639332 : ∀ (a : Fin s →₀ ℕ) (r : ℝ), 1 ≤ r →
      |(P.coeff a : ℝ)| * r ^ (∑ i, a i) ≤ ((X : ℝ) * r) ^ b := fun a r hr =>
    w152162 P _ r (by linarith) (fun t ht => w107972 t r hr ht) a
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have w795580 : P.totalDegree ≤ b := by
    unfold totalDegree
    apply Finset.sup_le
    intro a ha
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    by_contra hlt
    push Not at hlt
    have hc : (1 : ℝ) ≤ |(P.coeff a : ℝ)| := by
      have h0 : P.coeff a ≠ 0 := mem_support_iff.1 ha
      have h1 : (1 : ℤ) ≤ |P.coeff a| := Int.one_le_abs h0
      exact_mod_cast h1
    set r : ℝ := (X : ℝ) ^ b + 1 with hr
    have hr1 : 1 ≤ r := by have := pow_nonneg (by linarith : (0 : ℝ) ≤ X) b; linarith
    have h := w639332 a r hr1
    have h1 : r ^ (b + 1) ≤ r ^ (∑ i, a i) := pow_le_pow_right₀ hr1 hlt
    have h2 : r ^ (∑ i, a i) ≤ |(P.coeff a : ℝ)| * r ^ (∑ i, a i) :=
      le_mul_of_one_le_left (by positivity) hc
    have h3 : ((X : ℝ) * r) ^ b < r ^ (b + 1) := by
      rw [mul_pow, pow_succ, mul_comm]
      exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
    linarith
  refine ⟨w795580, ?_, ?_⟩
  ·
    have w461985 : ∀ a, |P.coeff a| ≤ (X : ℤ) ^ b := by
      intro a
      have h := w639332 a 1 le_rfl
      rw [one_pow, mul_one, mul_one] at h
      exact_mod_cast h
    intro a
    have h : ((P.coeff a).natAbs : ℤ) ≤ ((X ^ b : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]
      push_cast
      exact w461985 a
    exact_mod_cast h
  ·
    refine ⟨w795580.trans (Nat.le_add_right _ _), ?_⟩
    have w815301 : ∀ a, (P.coeff a).natAbs ≤ X ^ b := by
      intro a
      have h := w639332 a 1 le_rfl
      rw [one_pow, mul_one, mul_one] at h
      have h' : |P.coeff a| ≤ (X : ℤ) ^ b := by exact_mod_cast h
      have h'' : ((P.coeff a).natAbs : ℤ) ≤ ((X ^ b : ℕ) : ℤ) := by
        rw [Int.natCast_natAbs]; push_cast; exact h'
      exact_mod_cast h''
    calc w526300 P = ∑ a ∈ P.support, (P.coeff a).natAbs := rfl
      _ ≤ ∑ _a ∈ P.support, X ^ b := Finset.sum_le_sum fun a _ => w815301 a
      _ = P.support.card * X ^ b := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (b + 1) ^ s * X ^ b := Nat.mul_le_mul_right _ (w797177 P w795580)
      _ ≤ (X ^ b) ^ s * X ^ b :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (w567542 hX b) s)
      _ = X ^ (b + s * b) := by rw [← pow_mul, ← pow_add]; ring_nf

end w439130.w966260.w930355
