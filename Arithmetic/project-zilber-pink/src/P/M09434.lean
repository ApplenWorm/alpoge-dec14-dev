import P.M04220

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959

namespace w800799

theorem w901720 {R : Type} [CommRing R] {ℓ : ℕ} (hℓ : ℓ.Prime) {a b : R} (h : w692859 ℓ a b) (n : ℕ) :
    w692859 ℓ (a ^ n) (b ^ n) := by
  obtain ⟨x, y, m, hm, hxy⟩ := h
  have mem : (m : R) ^ (2 * n) ∈ Ideal.span ({a ^ n, b ^ n} : Set R) := by
    rw [← hxy]
    refine Ideal.add_pow_mem_of_pow_mem_of_le _ (m := n) (n := n) ?_ ?_ (by omega)
    · rw [mul_pow]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · rw [mul_pow]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 mem
  exact ⟨c, d, m ^ (2 * n), fun h => hm (hℓ.dvd_of_dvd_pow h), by rw [hcd, Nat.cast_pow]⟩

theorem w920071 {R : Type} [CommRing R] {s Q : R} (h : IsCoprime s Q) (M M' : ℤ) :
    ((M - M' : ℤ) : R) ∈ Ideal.span ({s - M * Q, s - M' * Q} : Set R) := by
  obtain ⟨x, y, hxy⟩ := h
  refine Ideal.mem_span_pair.2 ⟨(M - M') * x - (y + x * M), y + x * M, ?_⟩
  push_cast
  linear_combination ((M : R) - M') * hxy

theorem v983619 {κ ι : Type} [Fintype κ] [Fintype ι] (f : κ → ι → ℝ) : ∃ c, 0 ≤ c ∧ ∀ p i, f p i ≤ c :=
  ⟨∑ p, ∑ i, |f p i|, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _, fun p i =>
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |f p i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun p => ∑ i, |f p i|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ p)))⟩

theorem w011195 {A : v166225} (w858821 : w879090 A.dg) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι A.v129527) (S : A.M.Sub ι) (hS : A.B.v968609 S) (ℓ : Nat.Primes) : A.B.w901952 ℓ t S ≠ ∞ := by
  obtain ⟨c, hc, hle⟩ := v983619 fun p i => w168457 (t p i)
  exact (w858821 t S c ∅ hS hc hle).1 ℓ

theorem w658218 (A : v166225) (ℓ : Nat.Primes) (a : A.v129527) (Z : ℕ → A.M.Sub Unit) (r : ℕ) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ r) (A.v132842 ℓ).T.o ≤ w444442 A ℓ a Z r :=
  le_sup_right

theorem w442113 (w513558 : w914001) (w855980 : w506853) (w497603 : w065974) {A : v166225} {k R H : ℕ}
    {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.w569116 k R H N z) (ℓ : Nat.Primes) (s : A.v129527) (Q e : ℕ)
    (a : Fin k → A.v129527) (U : A.M.Sub Unit) (ha : ∀ v, a v ≠ 0 ∧ w733907 ℓ (a v) (s - N v * Q))
    (w734129 : Pairwise fun v w => w692859 ℓ (a v) (a w)) :
    ∑ v, ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ (a v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (w322504.w553964 U - w322504.w553964 ((z v).step ((R : ℝ) - i))) 0) ≤
      (A.v132842 ℓ).T.rel (A.B.w199037 ℓ U) (A.B.op ℓ (w904492.w781849 (s, (Q : A.v129527)) e) (A.B.w199037 ℓ (C.E.w915440 e))) := by
  refine (Finset.sum_le_sum fun v _ => w513558 A ℓ (a v) (fun i => (z v).step ((R : ℝ) - i)) (2 * R) U (ha v).1
    fun i i' h => (z v).anti (by have : (i : ℝ) ≤ i' := Nat.cast_le.2 h; linarith)).trans ?_
  exact w855980 A ℓ k (fun v => a v ^ (2 * R)) (fun v => w444442 A ℓ (a v) (fun i => (z v).step ((R : ℝ) - i)) (2 * R))
    _ U (fun v w hvw => w901720 ℓ.2 (w734129 hvw) (2 * R))
    fun v => ⟨w658218 _ _ _ _ _, w497603 A C ℓ s (a v) Q e v (ha v).2⟩

end w800799

open w800799 in
theorem w041297 : w800799 := by
  intro w513558 w855980 w497603 w057599 w797302 w686411 A k R H N z C s Q w574942 w713276 hQ w034466
  obtain ⟨-, w858821⟩ := w574942
  set u : Fin k → A.v129527 := fun v => s - (N v : A.v129527) * (Q : A.v129527)
  have hu0 : ∀ v, u v ≠ 0 := fun v => sub_ne_zero.2 (w713276 v)
  have hX : 0 ≤ Real.log (2 * H) := by
    rcases Nat.eq_zero_or_pos H with h | h
    · simp [h]
    · exact Real.log_nonneg (by have : (1 : ℝ) ≤ H := Nat.one_le_cast.2 h; linarith)
  have pair : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ Real.log (2 * H) ∧
      (D : A.v129527) ∈ Ideal.span {u v, u w} := by
    intro v w hvw
    have hD : N v - N w ≠ 0 := sub_ne_zero.2 (C.inj.ne hvw)
    refine ⟨N v - N w, hD, ?_, w920071 w034466 _ _⟩
    have hD' : ((N v - N w : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hD
    refine Real.log_le_log (abs_pos.2 hD') ?_
    have h₁ := C.le v
    have h₂ := C.le w
    have : |N v - N w| ≤ 2 * (H : ℤ) := (abs_sub _ _).trans (by linarith)
    rw [← Int.cast_abs]
    exact_mod_cast this
  obtain ⟨𝔓, a, w157548, ha, w734129, hx⟩ := w057599 A.F k u (Real.log (2 * H)) hu0 hX pair
  refine ⟨𝔓, fun v => ∑ ℓ ∈ 𝔓, Real.log ℓ * (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ A.F),
    w157548, hx, ?_⟩
  obtain ⟨-, hint, -, w015207, -⟩ := w686411 A C s Q w713276 hQ
  set y := w029595 C s Q with hy
  have hz : ∀ v, w904492.w327685 (z v) R := fun v => by
    have := C.E.int v
    rwa [C.w501155 v, C.range v] at this
  have w463900 : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (Nat.one_le_cast.2 ℓ.2.one_lt.le)
  obtain ⟨-, hint, -, w015207, -⟩ := w686411 A C s Q w713276 hQ
  have hz : ∀ v, w904492.w327685 (z v) R := fun v => by
    have := C.E.int v
    rwa [C.w501155 v, C.range v] at this
  have w463900 : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (Nat.one_le_cast.2 ℓ.2.one_lt.le)
  have key : ∀ j ∈ Finset.range (2 * (k * R)), ∀ ℓ ∈ 𝔓,
      ∑ v, (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (w322504.w553964 ((w029595 C s Q).step ((k * R : ℕ) - (j : ℝ))) - w322504.w553964 ((z v).step ((R : ℝ) - i))) 0) ≤
      (A.B.w901952 ℓ (w904492.w781849 (s, (Q : A.v129527)) (j + 1)) (C.E.w915440 (j + 1))).toReal := by
    intro j _ ℓ _
    have hfin := w011195 w858821 (w904492.w781849 (s, (Q : A.v129527)) (j + 1)) (C.E.w915440 (j + 1))
      (C.E.w686196 (fun v => (C.E.fin v).2) (j + 1) (j + 1)).2 ℓ
    have hle := w442113 w513558 w855980 w497603 C ℓ s Q (j + 1) (a ℓ) ((w029595 C s Q).step ((k * R : ℕ) - (j : ℝ)))
      (ha ℓ) (w734129 ℓ)
    rw [← (w015207 j).2] at hle
    rw [← ENNReal.ofReal_le_iff_le_toReal hfin, ENNReal.ofReal_sum_of_nonneg fun v _ =>
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.w943592))
        (Finset.sum_nonneg fun _ _ => le_max_right _ _)]
    rw [← (w015207 j).2]
    exact hle
  have comon : ∀ v, ((k * R : ℝ) + (w029595 C s Q).v463997) * (R - (z v).v463997) - w225675 (w029595 C s Q).w219048 * w225675 (z v).w219048 ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ i ∈ Finset.range (2 * R),
        max (w322504.w553964 ((w029595 C s Q).step ((k * R : ℕ) - (j : ℝ))) - w322504.w553964 ((z v).step ((R : ℝ) - i))) 0 := fun v => by
    have := w797302 A (w029595 C s Q) (z v) (k * R) R hint (hz v)
    push_cast at this ⊢
    exact this
  have hx0 : ∀ v, 0 ≤ ∑ ℓ ∈ 𝔓, Real.log ℓ * (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ A.F : ℝ) :=
    fun v => Finset.sum_nonneg fun ℓ _ => mul_nonneg (w463900 ℓ) (by positivity)
  have last : ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓, Real.log ℓ *
      ∑ v, (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (w322504.w553964 ((w029595 C s Q).step ((k * R : ℕ) - (j : ℝ))) - w322504.w553964 ((z v).step ((R : ℝ) - i))) 0) ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓,
        Real.log ℓ * (A.B.w901952 ℓ (w904492.w781849 (s, (Q : A.v129527)) (j + 1)) (C.E.w915440 (j + 1))).toReal :=
    Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left (key j hj ℓ hℓ) (w463900 ℓ)
  beta_reduce
  refine le_trans (Finset.sum_le_sum (ι := Fin k) (N := ℝ) fun v _ => mul_le_mul_of_nonneg_left (comon v) (hx0 v))
    (le_of_eq_of_le ?_ last)
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [v166225.dim]
  ring

end w439130.w906888.w682013.v992012
