module
public import P.M99718
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.FieldTheory.Perfect

@[expose] public section

noncomputable section
namespace w387988.Integral
open NumberField Height Module Polynomial w439130.V w351061 w387988.w897473

private lemma w482293 (a : ℕ) (A B : ℤ[X]) (x y : ℤ) :
    w011551 a (A + B) x y = w011551 a A x y + w011551 a B x y := by
  simp only [w011551, coeff_add, add_mul, Finset.sum_add_distrib]

private lemma w845406 (a : ℕ) (A : ℤ[X]) (x y : ℤ) :
    ((w011551 a A x y : ℤ) : ℚ) = w011551 a (A.map (Int.castRingHom ℚ)) x y := by
  simp [w011551, coeff_map]

private lemma w584503 {K : Type} [CommRing K] (a : ℕ) (A : K[X]) (x : K) :
    w011551 a A x 0 = A.coeff a * x ^ a := by
  rw [w011551, Finset.sum_eq_single a]
  · simp
  · intro i hi w713276
    have : 0 < a - i := by have := Finset.mem_range.mp hi; omega
    simp [zero_pow this.ne']
  · simp

private lemma w498240 {K : Type} [Field K] (a : ℕ) (A : K[X]) (hA : A.natDegree ≤ a)
    (x y : K) (hy : y ≠ 0) : w011551 a A x y = y ^ a * A.eval (x / y) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hA), w011551, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  conv_rhs => rw [← Nat.sub_add_cancel hi', pow_add]
  rw [div_pow]
  field_simp

private lemma w211524 {K : Type} [Field K] (a b : ℕ) (A B : K[X])
    (hA : A.natDegree ≤ a) (hB : B.natDegree ≤ b) (x y : K) :
    w011551 (a + b) (A * B) x y = w011551 a A x y * w011551 b B x y := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [w584503, w584503, w584503,
      coeff_mul_add_eq_of_natDegree_le hA hB, pow_add]
    ring
  · rw [w498240 _ _ (natDegree_mul_le.trans (add_le_add hA hB)) _ _ hy,
      w498240 _ _ hA _ _ hy, w498240 _ _ hB _ _ hy, eval_mul, pow_add]
    ring

private lemma w964048 (a b : ℕ) (A B : ℤ[X]) (hA : A.natDegree ≤ a)
    (hB : B.natDegree ≤ b) (x y : ℤ) :
    w011551 (a + b) (A * B) x y = w011551 a A x y * w011551 b B x y := by
  have h := w211524 a b (A.map (Int.castRingHom ℚ)) (B.map (Int.castRingHom ℚ))
    (natDegree_map_le.trans hA) (natDegree_map_le.trans hB) x y
  rw [← Polynomial.map_mul, ← w845406, ← w845406, ← w845406] at h
  exact_mod_cast h

private lemma w723840 (k : ℕ) (r x y : ℤ) :
    w011551 k (C r * X ^ k) x y = r * x ^ k := by
  rw [w011551, Finset.sum_eq_single k]
  · simp
  · intro i _ w713276
    simp [coeff_X_pow, w713276]
  · simp

private lemma w364494 (k : ℕ) (r x y : ℤ) :
    w011551 k (C r * 1) x y = r * y ^ k := by
  rw [w011551, Finset.sum_eq_single 0]
  · simp
  · intro i _ w713276
    rw [mul_one, coeff_C]
    simp [w713276]
  · simp

private lemma w559950 (a : ℕ) (A : ℤ[X]) (B : ℤ) (hB : ∀ i, |A.coeff i| ≤ B)
    (x y : ℤ) :
    |w011551 a A x y| ≤ ((a + 1 : ℕ) : ℤ) * B * max |x| |y| ^ a := by
  unfold w011551
  calc |∑ i ∈ Finset.range (a + 1), A.coeff i * x ^ i * y ^ (a - i)|
      ≤ ∑ i ∈ Finset.range (a + 1), |A.coeff i * x ^ i * y ^ (a - i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range (a + 1), B * max |x| |y| ^ a := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [abs_mul, abs_mul, abs_pow, abs_pow]
        have h1 : |x| ^ i ≤ max |x| |y| ^ i :=
          pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) _
        have h2 : |y| ^ (a - i) ≤ max |x| |y| ^ (a - i) :=
          pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _
        have he : max |x| |y| ^ a = max |x| |y| ^ i * max |x| |y| ^ (a - i) := by
          rw [← pow_add, Nat.add_sub_cancel' hi']
        rw [he, mul_assoc]
        exact mul_le_mul (hB i) (mul_le_mul h1 h2 (by positivity) (by positivity)) (by positivity)
          ((abs_nonneg _).trans (hB i))
    _ = ((a + 1 : ℕ) : ℤ) * B * max |x| |y| ^ a := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

private lemma w810856 (f g : ℤ[X]) (m : ℕ) (B : ℤ) (hB0 : 0 ≤ B)
    (hf : ∀ i, |f.coeff i| ≤ B) (hg : ∀ i, |g.coeff i| ≤ B) (i j : Fin (m + m)) :
    |sylvester f g m m i j| ≤ B := by
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs <;> simp [hg, hB0]
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs <;> simp [hf, hB0]

private lemma w337850 {k : ℕ} (S : Matrix (Fin k) (Fin k) ℤ) (B : ℤ)
    (hS : ∀ i j, |S i j| ≤ B) :
    |S.det| ≤ k.factorial * B ^ k := by
  simpa [nsmul_eq_mul] using Matrix.det_le (abv := AbsoluteValue.abs) hS

private lemma w233917 {k : ℕ} (S : Matrix (Fin k) (Fin k) ℤ) (B : ℤ) (hB : 1 ≤ B)
    (hS : ∀ i j, |S i j| ≤ B) (i j : Fin k) : |S.adjugate i j| ≤ k.factorial * B ^ k := by
  rw [Matrix.adjugate_apply]
  refine w337850 _ _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs <;> simp <;> linarith
  · exact hS a b

private lemma w696857 {K : Type} [Field K] (f g : K[X]) (m : ℕ)
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ m) (hfg : IsCoprime f g)
    (h : f.coeff m ≠ 0 ∨ g.coeff m ≠ 0) : resultant f g m m ≠ 0 := by
  rcases h with h | h
  · have hfm : f.natDegree = m := natDegree_eq_of_le_of_coeff_ne_zero hf h
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hg
    have e : resultant f g m m = f.coeff m ^ k * resultant f g m g.natDegree := by
      have := resultant_add_right_deg f g m g.natDegree k le_rfl
      rwa [← hk] at this
    rw [e]
    refine mul_ne_zero (pow_ne_zero _ h) ?_
    have := resultant_ne_zero f g hfg
    rwa [hfm] at this
  · have hgm : g.natDegree = m := natDegree_eq_of_le_of_coeff_ne_zero hg h
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hf
    have e : resultant f g m m =
        (-1) ^ (m * k) * g.coeff m ^ k * resultant f g f.natDegree m := by
      have := resultant_add_left_deg f g f.natDegree m k le_rfl
      rwa [← hk] at this
    rw [e]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ h)) ?_
    have := resultant_ne_zero f g hfg
    rwa [hgm] at this

private lemma w236424 (f g : ℤ[X]) (m : ℕ) (hf : f.natDegree ≤ m)
    (hg : g.natDegree ≤ m) (T : ℤ[X]) (hT : T ∈ degreeLT ℤ (m + m))
    (w857782 : ∀ i, |T.coeff i| ≤ 1) (B : ℤ) (hB0 : 0 ≤ B)
    (hB : ∀ i j, |(sylvester f g m m).adjugate i j| ≤ B) :
    ∃ p q : ℤ[X], p.degree < m ∧ q.degree < m ∧
      (∀ i, |p.coeff i| ≤ (m + m : ℕ) * B) ∧
      (∀ i, |q.coeff i| ≤ (m + m : ℕ) * B) ∧ f * q + g * p = C (resultant f g m m) * T := by
  set PQ := adjSylvester (m := m) (n := m) f g ⟨T, hT⟩ with hPQ
  have key := congrArg Subtype.val
    (LinearMap.congr_fun (sylveserMap_comp_adjSylvester f g hf hg) ⟨T, hT⟩)
  have w430188 := LinearMap.toMatrix_mulVec_repr (degreeLT.basis ℤ (m + m))
    (((degreeLT.basis ℤ m).prod (degreeLT.basis ℤ m)).reindex finSumFinEquiv)
    (adjSylvester (m := m) (n := m) f g) ⟨T, hT⟩
  simp only [adjSylvester, LinearMap.toMatrix_toLin] at w430188
  rw [← adjSylvester, ← hPQ] at w430188
  have hbound : ∀ k, |((sylvester f g m m).adjugate.mulVec
      ((degreeLT.basis ℤ (m + m)).repr ⟨T, hT⟩)) k| ≤ (m + m : ℕ) * B := by
    intro k
    simp only [Matrix.mulVec, dotProduct, degreeLT.basis_repr]
    calc _ ≤ ∑ j, |(sylvester f g m m).adjugate k j * T.coeff j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (m + m), B := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          have := hB k j
          have := w857782 j
          nlinarith [abs_nonneg ((sylvester f g m m).adjugate k j), abs_nonneg (T.coeff j)]
      _ = (m + m : ℕ) * B := by simp
  refine ⟨PQ.1, PQ.2, mem_degreeLT.mp PQ.1.2, mem_degreeLT.mp PQ.2.2, fun i => ?_,
    fun i => ?_, ?_⟩
  · by_cases hi : i < m
    · have := congrFun w430188 (finSumFinEquiv (Sum.inl ⟨i, hi⟩))
      simp only [Basis.repr_reindex_apply, Equiv.symm_apply_apply, Basis.prod_repr_inl,
        degreeLT.basis_repr] at this
      rw [← this]
      exact hbound _
    · rw [coeff_eq_zero_of_degree_lt
        ((mem_degreeLT.mp PQ.1.2).trans_le (by exact_mod_cast not_lt.mp hi))]
      simpa using mul_nonneg (Nat.cast_nonneg (m + m)) hB0
  · by_cases hi : i < m
    · have := congrFun w430188 (finSumFinEquiv (Sum.inr ⟨i, hi⟩))
      simp only [Basis.repr_reindex_apply, Equiv.symm_apply_apply, Basis.prod_repr_inr,
        degreeLT.basis_repr] at this
      rw [← this]
      exact hbound _
    · rw [coeff_eq_zero_of_degree_lt
        ((mem_degreeLT.mp PQ.2.2).trans_le (by exact_mod_cast not_lt.mp hi))]
      simpa using mul_nonneg (Nat.cast_nonneg (m + m)) hB0
  · simpa [← hPQ, Algebra.smul_def] using key

private lemma w056051 (n : ℕ) (φ : ℤ[X]) (i : ℕ) :
    (n • φ - X * derivative φ).coeff i = ((n : ℤ) - i) * φ.coeff i := by
  rcases i with _ | i
  · simp
  · rw [coeff_sub, coeff_smul, coeff_X_mul, coeff_derivative, nsmul_eq_mul]
    push_cast
    ring

theorem w276849 (m : ℕ) (hm : 2 ≤ m) (D : ℕ)
    (hC : 4 * m * m * (m + m).factorial * (m + 1) ^ (m + m) + (m + m) ≤ D) (φ : ℤ[X]) (H : ℕ)
    (hsq : w285537 (m + 1) (φ.map (Int.castRingHom ℚ))) (hH : ∀ i, |φ.coeff i| ≤ H) :
    ∃ R : ℤ, R ≠ 0 ∧ |R| ≤ D * H ^ D ∧ ∀ x y : ℤ,
      (IsCoprime x y → ∀ q : ℤ, q ∣ w011551 m φ.derivative x y →
        q ∣ w011551 m ((m + 1) • φ - X * φ.derivative) x y → q ∣ R) ∧
      max |x| |y| ^ m ≤ D * H ^ D *
        max |w011551 m φ.derivative x y| |w011551 m ((m + 1) • φ - X * φ.derivative) x y| := by
  set f := derivative φ with w059655
  set g := (m + 1) • φ - X * derivative φ with w697879
  set ι := Int.castRingHom ℚ
  have hdm : (φ.map ι).natDegree = φ.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) φ
  have w018247 : φ ≠ 0 := by
    rintro rfl
    exact hsq.1.ne_zero (Polynomial.map_zero ι)
  have w795580 : φ.natDegree = m + 1 ∨ φ.natDegree = m := by
    rcases hsq.2 with h | h <;> rw [hdm] at h <;> omega
  have w119855 : (1 : ℤ) ≤ H := (Int.one_le_abs (leadingCoeff_ne_zero.mpr w018247)).trans (hH _)
  have hφc : ∀ i, m + 1 < i → φ.coeff i = 0 := fun i hi =>
    coeff_eq_zero_of_natDegree_lt (by omega)
  have hfc : ∀ i, |f.coeff i| ≤ ((m : ℤ) + 1) * H := by
    intro i
    rw [w059655, coeff_derivative]
    by_cases hi : i + 1 ≤ m + 1
    · rw [abs_mul, mul_comm]
      have h1 : |((i : ℤ) + 1)| ≤ (m : ℤ) + 1 := by
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast hi
      exact mul_le_mul h1 (hH _) (abs_nonneg _) (by positivity)
    · rw [hφc _ (by omega)]
      simp only [zero_mul, abs_zero]
      positivity
  have w783857 : ∀ i, |g.coeff i| ≤ ((m : ℤ) + 1) * H := by
    intro i
    rw [w697879, w056051]
    by_cases hi : i ≤ m + 1
    · rw [abs_mul]
      have h1 : |(((m + 1 : ℕ) : ℤ) - i)| ≤ (m : ℤ) + 1 := by
        rw [abs_le]
        constructor <;> push_cast <;> omega
      exact mul_le_mul h1 (hH _) (abs_nonneg _) (by positivity)
    · rw [hφc _ (by omega)]
      simp only [mul_zero, abs_zero]
      positivity
  have hfd : f.natDegree ≤ m := (natDegree_derivative_le φ).trans (by omega)
  have hgd : g.natDegree ≤ m := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [w697879, w056051]
    by_cases h : N = m + 1
    · subst h
      simp
    · rw [hφc _ (by omega), mul_zero]
  have hS := w810856 f g m _ (by positivity) hfc w783857
  have hB1 : (1 : ℤ) ≤ ((m : ℤ) + 1) * H := by nlinarith
  have hadj := w233917 _ _ hB1 hS
  have w557112 : |resultant f g m m| ≤ (m + m).factorial * (((m : ℤ) + 1) * H) ^ (m + m) := by
    rw [resultant]
    simpa [Fintype.card_fin] using w337850 _ _ hS
  have w221876 : resultant f g m m ≠ 0 := by
    have hsep : IsCoprime (φ.map ι) (derivative (φ.map ι)) :=
      PerfectField.separable_iff_squarefree.mpr hsq.1
    have hu : IsUnit (((m + 1 : ℕ) : ℚ[X])) := by
      rw [← map_natCast C]
      exact isUnit_C.mpr (Ne.isUnit (by positivity))
    have h2 := ((isCoprime_mul_unit_left_left hu _ _).mpr hsep).add_mul_left_left (-X)
    have e1 : f.map ι = derivative (φ.map ι) := (derivative_map φ ι).symm
    have e2 : g.map ι = ((m + 1 : ℕ) : ℚ[X]) * φ.map ι + derivative (φ.map ι) * (-X) := by
      rw [w697879, nsmul_eq_mul, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul,
        Polynomial.map_natCast, map_X, ← derivative_map]
      ring
    have hcop : IsCoprime (f.map ι) (g.map ι) := by
      rw [e1, e2]
      exact h2.symm
    have w639332 : (f.map ι).coeff m ≠ 0 ∨ (g.map ι).coeff m ≠ 0 := by
      simp only [coeff_map, map_ne_zero_iff _ (RingHom.injective_int ι)]
      rcases w795580 with h | h
      · left
        rw [w059655, coeff_derivative]
        have : φ.coeff (m + 1) ≠ 0 := by
          rw [← h]
          exact leadingCoeff_ne_zero.mpr w018247
        exact mul_ne_zero this (by positivity)
      · right
        rw [w697879, w056051]
        have : φ.coeff m ≠ 0 := by
          rw [← h]
          exact leadingCoeff_ne_zero.mpr w018247
        simpa using this
    have := w696857 _ _ m (natDegree_map_le.trans hfd)
      (natDegree_map_le.trans hgd) hcop w639332
    rw [resultant_map_map] at this
    intro h
    exact this (by simp [h])
  have hB0 : (0 : ℤ) ≤ (m + m).factorial * (((m : ℤ) + 1) * H) ^ (m + m) := by positivity
  obtain ⟨p₁, q₁, hp₁, hq₁, w256571, w215846, e₁⟩ := w236424 f g m hfd hgd
    (X ^ (m + (m - 1))) (mem_degreeLT.mpr (by rw [degree_X_pow]; exact_mod_cast (by omega)))
    (fun i => by rw [coeff_X_pow]; split_ifs <;> simp) _ hB0 hadj
  obtain ⟨p₂, q₂, hp₂, hq₂, w426174, w103951, e₂⟩ := w236424 f g m hfd hgd
    1 (mem_degreeLT.mpr (by rw [degree_one]; exact_mod_cast (by omega)))
    (fun i => by rw [coeff_one]; split_ifs <;> simp) _ hB0 hadj
  have hnd : ∀ p : ℤ[X], p.degree < m → p.natDegree ≤ m - 1 := fun p hp =>
    natDegree_le_iff_coeff_eq_zero.mpr fun N hN =>
      coeff_eq_zero_of_degree_lt (hp.trans_le (by exact_mod_cast (by omega : m ≤ N)))
  have form : ∀ p q : ℤ[X], p.degree < m → q.degree < m → ∀ x y : ℤ,
      w011551 (m + (m - 1)) (f * q + g * p) x y =
        w011551 m f x y * w011551 (m - 1) q x y +
          w011551 m g x y * w011551 (m - 1) p x y := by
    intro p q hp hq x y
    rw [w482293, w964048 _ _ _ _ hfd (hnd q hq), w964048 _ _ _ _ hgd (hnd p hp)]
  set R := resultant f g m m with hR
  set e := m + (m - 1) with he
  have h₁ : ∀ x y : ℤ, w011551 m f x y * w011551 (m - 1) q₁ x y +
      w011551 m g x y * w011551 (m - 1) p₁ x y = R * x ^ e := by
    intro x y
    rw [← form _ _ hp₁ hq₁, e₁, w723840]
  have h₂ : ∀ x y : ℤ, w011551 m f x y * w011551 (m - 1) q₂ x y +
      w011551 m g x y * w011551 (m - 1) p₂ x y = R * y ^ e := by
    intro x y
    rw [← form _ _ hp₂ hq₂, e₂, w364494]
  set w912200 : ℤ := ((m + m : ℕ) : ℤ) * ((m + m).factorial * (((m : ℤ) + 1) * H) ^ (m + m))
    with w790301
  have w619423 : 2 * (m : ℤ) * w912200 ≤ (D : ℤ) * (H : ℤ) ^ D := by
    have w694113 : 2 * (m : ℤ) * w912200 =
        ((4 * m * m * (m + m).factorial * (m + 1) ^ (m + m) : ℕ) : ℤ) *
          (H : ℤ) ^ (m + m) := by
      rw [w790301]
      push_cast
      rw [mul_pow]
      ring
    rw [w694113]
    exact mul_le_mul (by exact_mod_cast (by omega)) (pow_le_pow_right₀ w119855 (by omega))
      (by positivity) (by positivity)
  refine ⟨R, w221876, ?_, fun x y => ⟨?_, ?_⟩⟩
  · refine w557112.trans (le_trans ?_ w619423)
    rw [w790301]
    push_cast
    have : (1 : ℤ) ≤ 2 * m * (m + m) := by nlinarith
    nlinarith
  · intro hxy q w094685 w423175
    have d1 : q ∣ R * x ^ e := by
      rw [← h₁]
      exact dvd_add (dvd_mul_of_dvd_left w094685 _) (dvd_mul_of_dvd_left w423175 _)
    have d2 : q ∣ R * y ^ e := by
      rw [← h₂]
      exact dvd_add (dvd_mul_of_dvd_left w094685 _) (dvd_mul_of_dvd_left w423175 _)
    obtain ⟨u, v, huv⟩ := hxy.pow (m := e) (n := e)
    have w924505 : R = u * (R * x ^ e) + v * (R * y ^ e) := by linear_combination (-R) * huv
    rw [w924505]
    exact dvd_add (dvd_mul_of_dvd_right d1 _) (dvd_mul_of_dvd_right d2 _)
  · set M := max |x| |y| with hM
    set w141995 := max |w011551 m f x y| |w011551 m g x y| with w723505
    have hP : ∀ p : ℤ[X], (∀ i, |p.coeff i| ≤ w912200) →
        |w011551 (m - 1) p x y| ≤ m * w912200 * M ^ (m - 1) := by
      intro p hp
      have := w559950 (m - 1) p w912200 hp x y
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)] at this
    have comb : ∀ P Q t : ℤ, w011551 m f x y * Q + w011551 m g x y * P = R * t →
        |P| ≤ m * w912200 * M ^ (m - 1) → |Q| ≤ m * w912200 * M ^ (m - 1) →
        |R| * |t| ≤ 2 * (m * w912200 * M ^ (m - 1)) * w141995 := by
      intro P Q t h hPb hQb
      rw [← abs_mul, ← h]
      calc _ ≤ |w011551 m f x y * Q| + |w011551 m g x y * P| := abs_add_le _ _
        _ = |w011551 m f x y| * |Q| + |w011551 m g x y| * |P| := by rw [abs_mul, abs_mul]
        _ ≤ w141995 * (m * w912200 * M ^ (m - 1)) + w141995 * (m * w912200 * M ^ (m - 1)) := by
            have w586492 : 0 ≤ w141995 := (abs_nonneg _).trans (le_max_left _ _)
            exact add_le_add (mul_le_mul (le_max_left _ _) hQb (abs_nonneg _) w586492)
              (mul_le_mul (le_max_right _ _) hPb (abs_nonneg _) w586492)
        _ = 2 * (m * w912200 * M ^ (m - 1)) * w141995 := by ring
    have hx := comb _ _ _ (h₁ x y) (hP _ w256571) (hP _ w215846)
    have hy := comb _ _ _ (h₂ x y) (hP _ w426174) (hP _ w103951)
    rw [abs_pow] at hx hy
    have w253493 : |R| * M ^ e ≤ 2 * (m * w912200 * M ^ (m - 1)) * w141995 := by
      rcases max_choice |x| |y| with h | h
      · rwa [show M ^ e = |x| ^ e by rw [hM, h]]
      · rwa [show M ^ e = |y| ^ e by rw [hM, h]]
    have w736210 : 0 ≤ w141995 := (abs_nonneg _).trans (le_max_left _ _)
    have w235826 : 0 ≤ w912200 := by positivity
    have w036682 : M ^ m ≤ 2 * m * w912200 * w141995 := by
      have w646646 : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
      rcases w646646.lt_or_eq with hMp | w229801
      · have hR1 : (1 : ℤ) ≤ |R| := Int.one_le_abs w221876
        have hpos : 0 < M ^ (m - 1) := pow_pos hMp _
        have : M ^ m * M ^ (m - 1) ≤ (2 * m * w912200 * w141995) * M ^ (m - 1) := by
          calc M ^ m * M ^ (m - 1) = M ^ e := by rw [he, pow_add]
            _ ≤ |R| * M ^ e := le_mul_of_one_le_left (by positivity) hR1
            _ ≤ 2 * (m * w912200 * M ^ (m - 1)) * w141995 := w253493
            _ = (2 * m * w912200 * w141995) * M ^ (m - 1) := by ring
        exact le_of_mul_le_mul_right this hpos
      · rw [← w229801, zero_pow (by omega)]
        positivity
    calc M ^ m ≤ 2 * m * w912200 * w141995 := w036682
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast w619423) w736210

theorem w969745 : w883624 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  exact ⟨_, fun φ H hsq hH => w276849 m (by omega) _ le_rfl φ H hsq hH⟩

end w387988.Integral
