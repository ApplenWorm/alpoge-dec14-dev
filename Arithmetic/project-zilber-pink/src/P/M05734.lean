module
public import P.M81490

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w516874
open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

variable (p) in
def w282760 (m : ℕ) : ℚ_[p] := (w558271 p (fun _ => (1 : ℚ_[p])) m).coeff m

variable (p) in
def w877789 : ℕ → ℚ_[p]
  | 0 => 1
  | n + 1 => (∑ i : Fin (n + 1), w877789 i * w282760 p (n + 1 - i)) / (n + 1)
decreasing_by exact i.2

theorem w322027 : w877789 p 0 = 1 := by simp [w877789]

theorem w968936 : w282760 p 0 = 0 := by rw [w282760, w174939 hp.out.ne_zero]

theorem w414123 : w282760 p 1 = 1 := by
  rw [w282760, w558271, Finset.sum_range_one]
  simp

theorem w407087 {m J : ℕ} (h : m < p ^ J) :
    (w558271 p (fun _ => (1 : ℚ_[p])) J).coeff m = w282760 p m := by
  obtain ⟨q, hq⟩ := w965908 (N := m + 1) hp.out.ne_zero (fun _ => (1 : ℚ_[p])) h
    (Nat.lt_pow_self hp.out.one_lt)
  rw [w282760, ← sub_eq_zero, ← coeff_sub, hq, coeff_X_pow_mul']
  simp

theorem w740678 (m : ℕ) : m * w877789 p m = ∑ i ∈ Finset.range (m + 1), w877789 p i * w282760 p (m - i) := by
  rcases m with _ | n
  · simp [w968936]
  have hn : (n : ℚ_[p]) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  rw [Finset.sum_range_succ, Nat.sub_self, w968936, mul_zero, add_zero, Finset.sum_range, w877789]
  push_cast
  exact mul_div_cancel₀ _ hn

theorem w189272 : w877789 p 1 = 1 := by
  simpa [Finset.sum_range_succ, w322027, w968936, w414123] using w740678 (p := p) 1

theorem w108672 {N J : ℕ} (h : N ≤ p ^ J) : w961780 N (v036057 (w877789 p) N) (w558271 p (fun _ => 1) J) :=
  w721520 fun m hm => by
    rw [w740678, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact Finset.sum_congr rfl fun i _ => by rw [w407087 (by omega)]

theorem w323086 (N : ℕ) :
    w961780 N (v036057 (fun i => (p : ℚ_[p]) ^ i / i.factorial) N) ((p : ℚ_[p][X]) * X) := by
  refine w721520 fun m _ => ?_
  rcases m with _ | m
  · simp
  rw [Finset.sum_eq_single_of_mem (m, 1) (by simp)]
  · have hf : (m.factorial : ℚ_[p]) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    rw [coeff_natCast_mul, coeff_X_one, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · rintro ⟨i, j⟩ hij w713276
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rw [coeff_natCast_mul, coeff_X, if_neg, mul_zero, mul_zero]
    rintro rfl
    exact w713276 (by simp only [Prod.mk.injEq, and_true]; omega)

theorem w406116 (n : ℕ) :
    ∃ e : ℤ_[p], (e : ℚ_[p]) = (p : ℚ_[p]) ^ n / (n + 1).factorial := by
  have hf : ((n + 1).factorial : ℚ_[p]) ≠ 0 := by exact_mod_cast (n + 1).factorial_ne_zero
  have hp0 : (p : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero n (by exact_mod_cast hp.out.ne_zero)
  have w573381 : padicValNat p (n + 1).factorial < n + 1 :=
    padicValNat_factorial_lt_of_ne_zero p n.succ_ne_zero
  refine ⟨⟨(p : ℚ_[p]) ^ n / (n + 1).factorial, ?_⟩, rfl⟩
  rw [Padic.norm_le_one_iff_val_nonneg, div_eq_mul_inv, Padic.valuation_mul hp0 (inv_ne_zero hf),
    Padic.valuation_inv, Padic.valuation_pow, Padic.valuation_p, Padic.valuation_natCast]
  omega

theorem w455820 (N : ℕ) : ∃ E : ℤ_[p][X],
    v036057 (fun i => (p : ℚ_[p]) ^ i / i.factorial) (N + 1) =
      1 + p * E.map (algebraMap ℤ_[p] ℚ_[p]) := by
  choose e he using w406116 (p := p)
  refine ⟨∑ i ∈ Finset.range N, C (e i) * X ^ (i + 1), ?_⟩
  rw [v036057, Finset.sum_range_succ', Polynomial.map_sum, Finset.mul_sum, add_comm]
  congr 1
  · simp
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, PadicInt.algebraMap_apply, he,
    ← C_eq_natCast, ← mul_assoc, ← C_mul, ← mul_div_assoc, ← pow_succ']

theorem w184917 (N : ℕ) : X ^ (N + 1) ∣ v036057 (w877789 p) (N + 1) ^ p -
    expand ℚ_[p] p (v036057 (w877789 p) (N + 1)) * v036057 (fun i => (p : ℚ_[p]) ^ i / i.factorial) (N + 1) := by
  have h0 : N + 1 ≤ p ^ N := Nat.lt_pow_self hp.out.one_lt
  have h1 : N + 1 ≤ p ^ (N + 1) := (Nat.lt_pow_self hp.out.one_lt).le
  have hS : (p : ℚ_[p][X]) * (w558271 p (fun _ => (1 : ℚ_[p])) N).comp (C 1 * X ^ p) +
      (p : ℚ_[p][X]) * X = (p : ℚ_[p][X]) * w558271 p (fun _ => (1 : ℚ_[p])) (N + 1) := by
    simp only [w558271, Finset.sum_range_succ', sum_comp, map_one, one_mul, pow_comp, X_comp,
      ← pow_mul, ← pow_succ', pow_zero, pow_one, mul_add]
  have hR := ((w108672 h0).comp 1 hp.out.ne_zero).mul (w323086 (p := p) (N + 1))
  rw [hS, map_one, one_mul, ← expand_eq_comp_X_pow] at hR
  refine ((w108672 h1).pow p).v633342 hR ?_ ?_
  · simp only [coeff_zero_eq_eval_zero, eval_pow, eval_mul, expand_eval, zero_pow hp.out.ne_zero]
    simp [← coeff_zero_eq_eval_zero, w926873 _ (by omega : 0 < N + 1), w322027]
  · simp [w174939 hp.out.ne_zero]

theorem w051417 (B : ℤ_[p][X]) :
    ∃ D : ℤ_[p][X], B ^ p = expand ℤ_[p] p B + p * D := by
  obtain ⟨D, hD⟩ : C (p : ℤ_[p]) ∣ B ^ p - expand ℤ_[p] p B := by
    refine (C_dvd_iff_dvd_coeff _ _).2 fun i => ?_
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
      RingHom.mem_ker, ← coeff_map, Polynomial.map_sub, Polynomial.map_pow, map_expand,
      ZMod.expand_card, sub_self, coeff_zero]
  refine ⟨D, ?_⟩
  rw [← C_eq_natCast, ← hD]
  ring

theorem w904503 (n : ℕ) (b : ℕ → ℤ_[p]) (hb : ∀ i < n + 1, (b i : ℚ_[p]) = w877789 p i) :
    ∃ c : ℤ_[p], (c : ℚ_[p]) = w877789 p (n + 1) := by
  obtain ⟨E, hE⟩ := w455820 (p := p) (n + 1)
  obtain ⟨D, hD⟩ := w051417 (v036057 b (n + 1))
  set a := w877789 p (n + 1)
  set B : ℚ_[p][X] := v036057 (w877789 p) (n + 1) with hB
  have w536209 : (v036057 b (n + 1)).map (algebraMap ℤ_[p] ℚ_[p]) = B := by
    rw [w394941]
    exact Finset.sum_congr rfl fun i hi => by
      beta_reduce
      rw [PadicInt.algebraMap_apply, hb i (Finset.mem_range.1 hi)]
  have hF : B ^ p = expand ℚ_[p] p B + p * D.map (algebraMap ℤ_[p] ℚ_[p]) := by
    simpa only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_natCast, map_expand, w536209] using
      congrArg (Polynomial.map (algebraMap ℤ_[p] ℚ_[p])) hD
  have hT : X ^ (n + 2) ∣
      (B + C a * X ^ (n + 1)) ^ p - (B ^ p + (p : ℚ_[p][X]) * (C a * X ^ (n + 1))) := by
    obtain ⟨k, hk⟩ := powAddExpansion B (C a * X ^ (n + 1)) p
    obtain ⟨B', hB'⟩ : X ∣ B ^ (p - 1) - 1 := by
      rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_sub, eval_pow, ← coeff_zero_eq_eval_zero, hB,
        w926873 _ n.succ_pos, w322027]
      simp
    refine ⟨(p : ℚ_[p][X]) * C a * B' + k * C a ^ 2 * X ^ n, ?_⟩
    rw [hk]
    linear_combination ((p : ℚ_[p][X]) * C a * X ^ (n + 1)) * hB'
  have hX : X ^ (n + 2) ∣ expand ℚ_[p] p (C a * X ^ (n + 1)) := by
    rw [map_mul, expand_C, map_pow, expand_X, ← pow_mul]
    exact (pow_dvd_pow X (by nlinarith [hp.out.two_le])).mul_left _
  have hA := w184917 (p := p) (n + 1)
  rw [hE, w614867, map_add, ← hB] at hA
  have hP : X ^ (n + 2) ∣ (p : ℚ_[p][X]) * (C a * X ^ (n + 1) -
      (expand ℤ_[p] p (v036057 b (n + 1)) * E - D).map (algebraMap ℤ_[p] ℚ_[p])) := by
    convert (dvd_sub hA hT).add (hX.mul_right (1 + (p : ℚ_[p][X]) * E.map (algebraMap _ _)))
      using 1
    rw [Polynomial.map_sub, Polynomial.map_mul, map_expand, w536209, hF]
    ring
  have hc := X_pow_dvd_iff.1 hP (n + 1) (by omega)
  rw [coeff_natCast_mul, coeff_sub, coeff_map, coeff_C_mul, coeff_X_pow_self, mul_one,
    mul_eq_zero] at hc
  exact ⟨_, (sub_eq_zero.1 (hc.resolve_left (by exact_mod_cast hp.out.ne_zero))).symm⟩

theorem w151601 (n : ℕ) : ∃ c : ℤ_[p], (c : ℚ_[p]) = w877789 p n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · exact ⟨1, by rw [w322027, PadicInt.coe_one]⟩
    choose! b hb using ih
    exact w904503 n b hb

variable (p) in
theorem w832796 : ∃ b : ℕ → ℤ_[p], b 0 = 1 ∧ b 1 = 1 ∧
    ∀ J : ℕ, w961780 (p ^ J) (v036057 b (p ^ J)) (w558271 p (fun _ => 1) J) := by
  choose b hb using w151601 (p := p)
  refine ⟨b, Subtype.ext ((hb 0).trans w322027), Subtype.ext ((hb 1).trans w189272), fun J => ?_⟩
  refine w961780.v074346 (algebraMap ℤ_[p] ℚ_[p]) Subtype.val_injective ?_
  simpa only [w394941, w983251, map_one, PadicInt.algebraMap_apply, hb] using
    w108672 (le_refl (p ^ J))

end w357961.w560388.w846893.w516874
