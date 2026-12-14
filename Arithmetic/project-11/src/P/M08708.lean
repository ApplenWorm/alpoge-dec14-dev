import P.M49405
import P.M66903

noncomputable section
namespace w403962.w578840
open w439130 w439130.w845435
open NumberField Polynomial IntermediateField Module WithZero w439130.D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ}

private def w124126 (P : (𝓞 K)[X][X]) (d : ℕ) : Prop := ∀ i, (P.coeff i).natDegree ≤ d

omit [NumberField K] in
private lemma w124126.mono {P : (𝓞 K)[X][X]} {a b : ℕ} (h : w124126 P a) (hab : a ≤ b) :
    w124126 P b :=
  fun i => (h i).trans hab

omit [NumberField K] in
private lemma w124126.mul {P Q : (𝓞 K)[X][X]} {a b : ℕ} (hP : w124126 P a) (hQ : w124126 Q b) :
    w124126 (P * Q) (a + b) := fun j => by
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun x _ =>
    (natDegree_mul_le).trans (Nat.add_le_add (hP _) (hQ _))

omit [NumberField K] in
private lemma w124126.v121055 {P Q : (𝓞 K)[X][X]} {d : ℕ} (hP : w124126 P d) (hQ : w124126 Q d) :
    w124126 (P - Q) d := fun i => by
  rw [coeff_sub]
  exact (natDegree_sub_le _ _).trans (max_le (hP i) (hQ i))

omit [NumberField K] in
private lemma w124126.add {P Q : (𝓞 K)[X][X]} {d : ℕ} (hP : w124126 P d) (hQ : w124126 Q d) :
    w124126 (P + Q) d := fun i => by
  rw [coeff_add]
  exact (natDegree_add_le _ _).trans (max_le (hP i) (hQ i))

omit [NumberField K] in
private lemma w592694 {p : (𝓞 K)[X]} {d : ℕ} (h : p.natDegree ≤ d) : w124126 (C p) d :=
    fun i => by
  rw [coeff_C]
  split_ifs
  · exact h
  · simp

omit [NumberField K] in
private lemma w180701 (m : ℕ) : w124126 (m : (𝓞 K)[X][X]) 0 := by
  rw [← map_natCast C m]
  exact w592694 (natDegree_natCast m).le

omit [NumberField K] in
private lemma w098428 (P : (𝓞 K)[X][X]) (i : ℕ) : (w629126 P).coeff i =
    derivative (P.coeff i) := by
  rw [w629126, Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

omit [NumberField K] in
private lemma w498836 (P : (𝓞 K)[X][X]) : (w629126 P).natDegree ≤ P.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
    rw [w098428, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hi), derivative_zero]

omit [NumberField K] in
private lemma w124126.w629126 {P : (𝓞 K)[X][X]} {d : ℕ} (h : w124126 P d) : w124126 (w629126 P) d :=
    fun i => by
  rw [w098428]
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (h i))

omit [NumberField K] in
private lemma w124126.v367928 {P : (𝓞 K)[X][X]} {d : ℕ} (h : w124126 P d) :
    w124126 (derivative P) d := fun i => by
  rw [coeff_derivative, ← C_eq_natCast, ← C_1, ← map_add, mul_comm]
  exact (natDegree_C_mul_le _ _).trans (h _)

omit [NumberField K] in
private lemma w214393 (p : (𝓞 K)[X]) : w629126 (C p) = C (derivative p) := by
  rw [w629126, ← monomial_zero_left, sum_monomial_index _ _ (by simp)]
  simp

theorem w234003 (M : v827334 K δ Λ) (e c k n : ℕ) (A : (𝓞 K)[X][X])
    (hA : A.natDegree ≤ n)
    (hA' : ∀ j, (A.coeff j).natDegree ≤ n) :
    (w192772 M e c k A).natDegree ≤ n + 6 * δ ^ 3 ∧
      ∀ j, ((w192772 M e c k A).coeff j).natDegree ≤ n + 6 * δ ^ 3 := by
  obtain ⟨hg, hB, hΔ, hR⟩ := M.sized
  have w647932 : M.Δ.natDegree ≤ 2 * δ ^ 3 := by simpa using (hΔ.2 0).1
  have w221876 : M.R.natDegree ≤ 2 * δ ^ 3 := by simpa using (hR.2 0).1
  have hδ : δ ≤ δ ^ 3 := by
    rcases Nat.eq_zero_or_pos δ with h | h
    · simp [h]
    · exact Nat.le_self_pow (by norm_num) δ
  generalize δ ^ 3 = D at hg hB hΔ hR w647932 w221876 hδ ⊢
  refine ⟨?_, fun j => ?_⟩
  · have t1 : (C M.Δ * w629126 A).natDegree ≤ n + 6 * D :=
      (natDegree_mul_le_of_le (natDegree_C _).le ((w498836 A).trans hA)).trans
          (by omega)
    have t2 : (w629126 M.g * M.B * derivative A).natDegree ≤ n + 6 * D :=
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le
          ((w498836 M.g).trans M.degree) hB.1)
        ((natDegree_derivative_le A).trans ((Nat.sub_le _ _).trans hA))).trans (by omega)
    have w823203 : (((k + 1 : ℕ) : (𝓞 K)[X][X]) * C (derivative M.Δ) * A).natDegree ≤ n + 6 * D :=
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_natCast _).le (natDegree_C _).le)
        hA).trans (by omega)
    have w748634 : (C M.Δ * w629126 A - w629126 M.g * M.B * derivative A -
        ((k + 1 : ℕ) : (𝓞 K)[X][X]) * C (derivative M.Δ) * A).natDegree ≤ n + 6 * D :=
      (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le t1 t2)) w823203)
    unfold w192772
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_natCast _).le
          (natDegree_C _).le) w748634).trans (by omega)
    · exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_mul_le_of_le
          (natDegree_natCast _).le (natDegree_C _).le) (natDegree_C _).le) hA).trans (by omega)
  · have w872062 : w124126 A n := hA'
    have hgi : w124126 (w629126 M.g) (2 * D) := w124126.w629126 fun i => (hg.2 i).1
    have hBi : w124126 M.B (2 * D) := fun i => (hB.2 i).1
    have w384496 : w124126 (C M.R) (2 * D) := w592694 w221876
    have w778494 : w124126 (C M.Δ) (2 * D) := w592694 w647932
    have w640291 : w124126 (C (derivative M.R)) (2 * D) :=
      w592694 ((natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans w221876))
    have w159205 : w124126 (C (derivative M.Δ)) (2 * D) :=
      w592694 ((natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans w647932))
    have hX : w124126 (C M.Δ * w629126 A - w629126 M.g * M.B * derivative A -
        ((k + 1 : ℕ) : (𝓞 K)[X][X]) * C (derivative M.Δ) * A) (n + 4 * D) :=
      (((w778494.mul w872062.w629126).mono (by omega)).v121055
          (((hgi.mul hBi).mul w872062.v367928).mono (by omega))).v121055
        ((((w180701 _).mul w159205).mul w872062).mono (by omega))
    have hK : w124126 (w192772 M e c k A) (n + 6 * D) :=
      ((((w180701 e).mul w384496).mul hX).mono (by omega)).add
        (((((w180701 c).mul w640291).mul w778494).mul w872062).mono (by omega))
    exact hK j

private lemma w513789 (m : ℕ) : w154556 (m : (𝓞 K)[X][X]) ≤ m := by
  induction m with
  | zero => simp [w154556]
  | succ m ih =>
    have h1 : w154556 (1 : (𝓞 K)[X][X]) ≤ 1 := by simpa using w351759 (0 : (𝓞 K)[X][X]) 0
    push_cast
    exact (w230402 _ _).trans (add_le_add ih h1)

private lemma w233906 (P : (𝓞 K)[X][X]) : w154556 (-P) = w154556 P := by
  simp [w154556, house]

private lemma w534532 (P Q : (𝓞 K)[X][X]) : w154556 (P - Q) ≤ w154556 P + w154556 Q := by
  rw [sub_eq_add_neg, ← w233906 Q]
  exact w230402 _ _

private lemma w158161 {p : (𝓞 K)[X]} {m : ℕ} (h : v686540 (C p) m Λ) :
    w154556 (C (derivative p)) ≤ m * ((m + 1) ^ 2 * Real.exp Λ) := by
  rw [← w214393]
  exact (w939470 (C p) m fun i => (h.2 i).1).trans
    (mul_le_mul_of_nonneg_left (w427196 h) (Nat.cast_nonneg _))

theorem w187742 (M : v827334 K δ Λ) (hδ : 1 ≤ δ) (e c k n : ℕ) (he : e ≤ δ)
    (hc : c ≤ 2 * δ ^ 4)
    (hk : k ≤ 2 * δ ^ 5) (hn : n ≤ 14 * δ ^ 8) (A : (𝓞 K)[X][X]) (hA : A.natDegree ≤ n)
    (hA' : ∀ j, (A.coeff j).natDegree ≤ n) :
    w154556 (w192772 M e c k A) ≤ Real.exp (3 * Λ + 100 * δ) * w154556 A := by
  obtain ⟨hg, hB, hΔ, hR⟩ := M.sized
  have hΛ : 0 ≤ Λ := (Real.log_nonneg (le_max_left _ _)).trans ((hR.2 0).2 0)
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = δ := ⟨_, rfl⟩
  have w110546 : 1 ≤ d := by rw [hd]; exact_mod_cast hδ
  have w579870 : 0 ≤ d := zero_le_one.trans w110546
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (2 * d ^ 3 + 1) ^ 2 * Real.exp Λ := ⟨_, rfl⟩
  have w146387 : 1 ≤ Q := by
    rw [hQ]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by nlinarith [one_le_pow₀ (n := 3) w110546]))
      (Real.one_le_exp hΛ)
  have w240261 : ∀ {P : (𝓞 K)[X][X]}, v686540 P (2 * δ ^ 3) Λ → w154556 P ≤ Q := fun h => by
    have := w427196 h
    push_cast at this
    rwa [← hd, ← hQ] at this
  have w788419 : ∀ {p : (𝓞 K)[X]}, v686540 (C p) (2 * δ ^ 3) Λ → w154556 (C (derivative p)) ≤
      2 * d ^ 3 * Q :=
    fun h => by
      have := w158161 h
      push_cast at this
      rwa [← hd, ← hQ] at this
  have ha := w179942 A
  have w595790 := w240261 hR
  have w603897 := w240261 hΔ
  have w490702 := w240261 hB
  have w940341 := w788419 hR
  have w026350 := w788419 hΔ
  have w562342 : w154556 (w629126 M.g) ≤ 2 * d ^ 3 * Q := by
    have := (w939470 M.g _ fun i => (hg.2 i).1).trans
      (mul_le_mul_of_nonneg_left (w240261 hg) (Nat.cast_nonneg _))
    push_cast at this
    rwa [← hd] at this
  have w689796 : w154556 (w629126 A) ≤ n * w154556 A := w939470 A n hA'
  have w137137 : w154556 (derivative A) ≤ n * w154556 A :=
    (w812224 A).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hA) ha)
  have be : w154556 (e : (𝓞 K)[X][X]) ≤ d :=
    (w513789 e).trans (by rw [hd]; exact_mod_cast he)
  have w910061 : w154556 (c : (𝓞 K)[X][X]) ≤ 2 * d ^ 4 :=
    (w513789 c).trans (by rw [hd]; exact_mod_cast hc)
  have w601501 : w154556 ((k + 1 : ℕ) : (𝓞 K)[X][X]) ≤ 2 * d ^ 5 + 1 :=
    (w513789 _).trans (by rw [hd]; push_cast; exact_mod_cast Nat.add_le_add_right hk 1)
  have w791763 : (n : ℝ) ≤ 14 * d ^ 8 := by rw [hd]; exact_mod_cast hn
  have hs := w179942 (K := K)
  have step : w154556 (w192772 M e c k A) ≤ w154556 (e : (𝓞 K)[X][X]) * w154556 (C M.R) *
      (w154556 (C M.Δ) * w154556 (w629126 A) + w154556 (w629126 M.g) * w154556 M.B * w154556
          (derivative A) +
        w154556 ((k + 1 : ℕ) : (𝓞 K)[X][X]) * w154556 (C (derivative M.Δ)) * w154556 A) +
      w154556 (c : (𝓞 K)[X][X]) * w154556 (C (derivative M.R)) * w154556
          (C M.Δ) * w154556 A := by
    unfold w192772
    refine (w230402 _ _).trans (add_le_add ?_ ?_)
    · refine (w477822 _ _).trans (mul_le_mul (w477822 _ _) ?_ (hs _)
        (mul_nonneg (hs _) (hs _)))
      refine (w534532 _ _).trans (add_le_add ((w534532 _ _).trans (add_le_add
        (w477822 _ _) ((w477822 _ _).trans
            (mul_le_mul_of_nonneg_right (w477822 _ _)
        (hs _))))) ((w477822 _ _).trans
            (mul_le_mul_of_nonneg_right (w477822 _ _) (hs _))))
    · exact (w477822 _ _).trans (mul_le_mul_of_nonneg_right ((w477822 _ _).trans
        (mul_le_mul_of_nonneg_right (w477822 _ _) (hs _))) (hs _))
  have w651658 : w154556 (w192772 M e c k A) ≤ (d * Q * (Q * n + 2 * d ^ 3 * Q * Q * n +
      (2 * d ^ 5 + 1) * (2 * d ^ 3 * Q)) + 2 * d ^ 4 * (2 * d ^ 3 * Q) * Q) * w154556 A := by
    have w307765 : 0 ≤ Q := zero_le_one.trans w146387
    have w120792 := mul_le_mul be w595790 (hs _) w579870
    have hX1 := mul_le_mul w603897 w689796 (hs _) w307765
    have hX2 := mul_le_mul (mul_le_mul w562342 w490702 (hs _) (by positivity)) w137137 (hs _) (by positivity)
    have w555566 := mul_le_mul_of_nonneg_right (mul_le_mul w601501 w026350 (hs _) (by positivity)) ha
    have hY := mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul w910061 w940341 (hs _) (by positivity)) w603897 (hs _)
      (by positivity)) ha
    refine step.trans (le_of_le_of_eq (add_le_add
        (mul_le_mul w120792 (add_le_add (add_le_add hX1 hX2) w555566)
      (add_nonneg (add_nonneg (mul_nonneg (hs _) (hs _))
          (mul_nonneg (mul_nonneg (hs _) (hs _)) (hs _)))
        (mul_nonneg (mul_nonneg (hs _) (hs _)) ha)) (by positivity)) hY) (by ring))
  have key : d * Q * (Q * n + 2 * d ^ 3 * Q * Q * n + (2 * d ^ 5 + 1) * (2 * d ^ 3 * Q)) +
      2 * d ^ 4 * (2 * d ^ 3 * Q) * Q ≤ 52 * d ^ 12 * Q ^ 3 := by
    have w307765 : 0 ≤ Q := zero_le_one.trans w146387
    have f1 : d ^ 9 * Q ^ 2 ≤ d ^ 12 * Q ^ 3 := mul_le_mul (pow_le_pow_right₀ w110546 (by norm_num))
      (pow_le_pow_right₀ w146387 (by norm_num)) (by positivity) (by positivity)
    have f2 : d ^ 4 * Q ^ 2 ≤ d ^ 12 * Q ^ 3 := mul_le_mul (pow_le_pow_right₀ w110546 (by norm_num))
      (pow_le_pow_right₀ w146387 (by norm_num)) (by positivity) (by positivity)
    have w207706 : d ^ 7 * Q ^ 2 ≤ d ^ 12 * Q ^ 3 := mul_le_mul (pow_le_pow_right₀ w110546 (by norm_num))
      (pow_le_pow_right₀ w146387 (by norm_num)) (by positivity) (by positivity)
    have w816711 := mul_le_mul_of_nonneg_left w791763 (by positivity : (0 : ℝ) ≤ d * Q ^ 2)
    have w337210 := mul_le_mul_of_nonneg_left w791763 (by positivity : (0 : ℝ) ≤ d ^ 4 * Q ^ 3)
    nlinarith [f1, f2, w207706, w816711, w337210]
  have w362322 : 52 * d ^ 12 * Q ^ 3 ≤ Real.exp (3 * Λ + 100 * δ) := by
    have h3 : 2 * d ^ 3 + 1 ≤ 3 * d ^ 3 := by nlinarith [one_le_pow₀ (n := 3) w110546]
    have hE : Real.exp (3 * Λ + 100 * d) = Real.exp Λ ^ 3 * Real.exp d ^ 100 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
    have w354342 : d + 1 ≤ Real.exp d := by linarith [Real.add_one_le_exp d]
    have w462571 : 37908 * d ^ 30 ≤ Real.exp d ^ 100 := by
      calc 37908 * d ^ 30 ≤ 2 ^ 70 * d ^ 30 := by gcongr; norm_num
        _ ≤ (d + 1) ^ 70 * (d + 1) ^ 30 := by gcongr <;> linarith
        _ = (d + 1) ^ 100 := by ring
        _ ≤ Real.exp d ^ 100 := by gcongr
    calc 52 * d ^ 12 * Q ^ 3 = 52 * d ^ 12 * (2 * d ^ 3 + 1) ^ 6 * Real.exp Λ ^ 3 := by
          rw [hQ]; ring
      _ ≤ 52 * d ^ 12 * (3 * d ^ 3) ^ 6 * Real.exp Λ ^ 3 := by gcongr
      _ = 37908 * d ^ 30 * Real.exp Λ ^ 3 := by ring
      _ ≤ Real.exp d ^ 100 * Real.exp Λ ^ 3 := by gcongr
      _ = Real.exp (3 * Λ + 100 * δ) := by rw [← hd, hE]; ring
  exact w651658.trans (mul_le_mul_of_nonneg_right (key.trans w362322) ha)

end w403962.w578840
