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

theorem w322027 : w877789 p 0 = 1 := by rw [w877789]

theorem w968936 : w282760 p 0 = 0 := w174939 hp.out.ne_zero _ _

theorem w414123 : w282760 p 1 = 1 := by simp [w282760, w558271]

theorem w189272 : w877789 p 1 = 1 := by
  rw [w877789]
  simp [w322027, w414123]

theorem w407087 {m J : ℕ} (h : m < p ^ J) : (w558271 p (fun _ => (1 : ℚ_[p])) J).coeff m = w282760 p m := by
  have := X_pow_dvd_iff.1 (w965908 (N := m + 1) hp.out.ne_zero (fun _ => (1 : ℚ_[p])) h
    (Nat.lt_pow_self hp.out.one_lt)) m (Nat.lt_succ_self m)
  rwa [coeff_sub, sub_eq_zero] at this

theorem w740678 (m : ℕ) : m * w877789 p m = ∑ i ∈ Finset.range (m + 1), w877789 p i * w282760 p (m - i) := by
  rw [Finset.sum_range_succ, Nat.sub_self, w968936, mul_zero, add_zero]
  cases m with
  | zero => simp
  | succ n =>
    rw [w877789, Finset.sum_range (fun i => w877789 p i * w282760 p (n + 1 - i))]
    push_cast
    exact mul_div_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero n)

theorem w108672 {N J : ℕ} (h : N ≤ p ^ J) : w961780 N (v036057 (w877789 p) N) (w558271 p (fun _ => 1) J) := by
  refine w721520 fun m hm => ?_
  rw [w740678, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => w877789 p i * (w558271 p (fun _ => (1 : ℚ_[p])) J).coeff j)]
  exact Finset.sum_congr rfl fun i _ => by rw [w407087 (by omega)]

theorem w323086 (N : ℕ) :
    w961780 N (v036057 (fun i => (p : ℚ_[p]) ^ i / i.factorial) N) ((p : ℚ_[p][X]) * X) := by
  refine w721520 fun m _ => ?_
  cases m with
  | zero => simp
  | succ m =>
    rw [Finset.sum_eq_single (m, 1)]
    · have h1 : (m.factorial : ℚ_[p]) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
      have h2 : (m : ℚ_[p]) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      simp only [Nat.factorial_succ, coeff_natCast_mul, coeff_X_one]
      push_cast
      field_simp
      ring
    · rintro ⟨i, j⟩ hij w713276
      have h1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hij
      have h2 : 1 ≠ j := by
        rintro rfl
        exact w713276 (by simp at h1 ⊢; omega)
      simp [coeff_natCast_mul, coeff_X, h2]
    · simp

theorem w406116 (n : ℕ) :
    ∃ e : ℤ_[p], (e : ℚ_[p]) = (p : ℚ_[p]) ^ n / (n + 1).factorial := by
  refine ⟨⟨_, ?_⟩, rfl⟩
  have h1 : ((n + 1).factorial : ℚ_[p]) ≠ 0 := by exact_mod_cast (n + 1).factorial_ne_zero
  have h2 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have h3 := padicValNat_factorial_lt_of_ne_zero p (Nat.succ_ne_zero n)
  rw [Padic.norm_le_one_iff_val_nonneg, div_eq_mul_inv, Padic.valuation_mul (pow_ne_zero n h2) (inv_ne_zero h1),
    Padic.valuation_pow, Padic.valuation_inv, Padic.valuation_p, Padic.valuation_natCast]
  simp only [Nat.succ_eq_add_one] at h3
  omega

theorem w455820 (N : ℕ) : ∃ E : ℤ_[p][X],
    v036057 (fun i => (p : ℚ_[p]) ^ i / i.factorial) (N + 1) = 1 + p * E.map (algebraMap ℤ_[p] ℚ_[p]) := by
  induction N with
  | zero => exact ⟨0, by simp [v036057]⟩
  | succ N ih =>
    obtain ⟨E, hE⟩ := ih
    obtain ⟨e, he⟩ := w406116 (p := p) N
    refine ⟨E + C e * X ^ (N + 1), ?_⟩
    have h1 : (p : ℚ_[p]) ^ (N + 1) / (N + 1).factorial = p * e := by rw [he]; ring
    rw [w614867, hE, h1]
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, map_mul, map_natCast,
      PadicInt.algebraMap_apply]
    ring

theorem w184917 (N : ℕ) : X ^ (N + 1) ∣ v036057 (w877789 p) (N + 1) ^ p -
    expand ℚ_[p] p (v036057 (w877789 p) (N + 1)) * v036057 (fun i => (p : ℚ_[p]) ^ i / i.factorial) (N + 1) := by
  have hN : N + 1 ≤ p ^ N := Nat.lt_pow_self hp.out.one_lt
  have hN' : N + 1 ≤ p ^ (N + 1) := (Nat.lt_pow_self hp.out.one_lt).le
  have h1 := (w108672 hN').pow p
  have h2 := ((w108672 hN).comp 1 hp.out.ne_zero).mul (w323086 (p := p) (N + 1))
  have e : (p : ℚ_[p][X]) * (w558271 p (fun _ => (1 : ℚ_[p])) N).comp (C 1 * X ^ p) + (p : ℚ_[p][X]) * X =
      (p : ℚ_[p][X]) * w558271 p (fun _ => (1 : ℚ_[p])) (N + 1) := by
    simp only [w558271, Finset.sum_range_succ', sum_comp, map_one, one_mul, pow_comp, X_comp, ← pow_mul, ← pow_succ',
      pow_zero, pow_one, mul_add]
  rw [e, map_one, one_mul, ← expand_eq_comp_X_pow] at h2
  refine h1.v633342 h2 ?_ ?_
  · rw [← constantCoeff_apply, map_pow, constantCoeff_apply]
    simp [coeff_expand hp.out.pos, w926873, w322027]
  · rw [coeff_natCast_mul, w174939 hp.out.ne_zero, mul_zero]

theorem w051417 (B : ℤ_[p][X]) : ∃ D : ℤ_[p][X], B ^ p = expand ℤ_[p] p B + p * D := by
  have h : C (p : ℤ_[p]) ∣ B ^ p - expand ℤ_[p] p B := by
    refine (C_dvd_iff_dvd_coeff _ _).2 fun i => ?_
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker,
      ← coeff_map, Polynomial.map_sub, Polynomial.map_pow, map_expand, ZMod.expand_card, sub_self, coeff_zero]
  obtain ⟨D, hD⟩ := h
  exact ⟨D, by rw [← map_natCast C, ← hD]; ring⟩

theorem w904503 (n : ℕ) (b : ℕ → ℤ_[p]) (hb : ∀ i < n + 1, (b i : ℚ_[p]) = w877789 p i) :
    ∃ c : ℤ_[p], (c : ℚ_[p]) = w877789 p (n + 1) := by
  obtain ⟨E, hE⟩ := w455820 (p := p) (n + 1)
  obtain ⟨D, hD⟩ := w051417 (v036057 b (n + 1))
  set B : ℚ_[p][X] := v036057 (w877789 p) (n + 1) with hB
  have w428092 : (v036057 b (n + 1)).map (algebraMap ℤ_[p] ℚ_[p]) = B := by
    rw [w394941]
    exact Finset.sum_congr rfl fun i hi => by
      simp only [PadicInt.algebraMap_apply, hb i (Finset.mem_range.1 hi)]
  have hD' : B ^ p = expand ℚ_[p] p B + p * D.map (algebraMap ℤ_[p] ℚ_[p]) := by
    have := congrArg (Polynomial.map (algebraMap ℤ_[p] ℚ_[p])) hD
    simpa only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_natCast, map_expand,
      w428092] using this
  set a := w877789 p (n + 1)
  have h1 : X ^ (n + 2) ∣ (B + C a * X ^ (n + 1)) ^ p - (B ^ p + (p : ℚ_[p][X]) * (C a * X ^ (n + 1))) := by
    obtain ⟨k, hk⟩ := powAddExpansion B (C a * X ^ (n + 1)) p
    obtain ⟨B', hB'⟩ : X ∣ B ^ (p - 1) - 1 := by
      rw [X_dvd_iff, coeff_sub, ← constantCoeff_apply, map_pow, constantCoeff_apply, hB,
        w926873 _ (Nat.succ_pos n), w322027, one_pow, coeff_one_zero, sub_self]
    refine ⟨(p : ℚ_[p][X]) * B' * C a + k * C a ^ 2 * X ^ n, ?_⟩
    rw [hk]
    linear_combination ((p : ℚ_[p][X]) * C a * X ^ (n + 1)) * hB'
  have h2 : X ^ (n + 2) ∣ expand ℚ_[p] p (C a * X ^ (n + 1)) := by
    rw [map_mul, map_pow, expand_X, ← pow_mul]
    exact Dvd.dvd.mul_left (pow_dvd_pow X (by have := hp.out.two_le; nlinarith)) _
  have h3 := w184917 (p := p) (n + 1)
  rw [hE, w614867, map_add, ← hB] at h3
  have h4 : X ^ (n + 2) ∣ (p : ℚ_[p][X]) * (C a * X ^ (n + 1) -
      (expand ℤ_[p] p (v036057 b (n + 1)) * E - D).map (algebraMap ℤ_[p] ℚ_[p])) := by
    convert dvd_add (dvd_sub h3 h1)
      (h2.mul_right (1 + (p : ℚ_[p][X]) * E.map (algebraMap ℤ_[p] ℚ_[p]))) using 1
    rw [Polynomial.map_sub, Polynomial.map_mul, map_expand, w428092, hD']
    ring
  have h5 := X_pow_dvd_iff.1 h4 (n + 1) (Nat.lt_succ_self _)
  rw [coeff_natCast_mul, coeff_sub, coeff_map, coeff_C_mul, coeff_X_pow_self, mul_one, mul_eq_zero] at h5
  refine ⟨_, (sub_eq_zero.1 (h5.resolve_left ?_)).symm⟩
  exact_mod_cast hp.out.ne_zero

theorem w151601 (n : ℕ) : ∃ c : ℤ_[p], (c : ℚ_[p]) = w877789 p n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact ⟨1, by simp [w322027]⟩
    | succ n =>
      choose! b hb using ih
      exact w904503 n b hb

variable (p) in
theorem w832796 : ∃ b : ℕ → ℤ_[p], b 0 = 1 ∧ b 1 = 1 ∧
    ∀ J : ℕ, w961780 (p ^ J) (v036057 b (p ^ J)) (w558271 p (fun _ => 1) J) := by
  choose b hb using w151601 (p := p)
  refine ⟨b, Subtype.ext ((hb 0).trans w322027), Subtype.ext ((hb 1).trans w189272), fun J => ?_⟩
  refine w961780.v074346 (algebraMap ℤ_[p] ℚ_[p]) Subtype.val_injective ?_
  simpa only [w394941, w983251, map_one, PadicInt.algebraMap_apply, hb] using w108672 (le_refl (p ^ J))

end w357961.w560388.w846893.w516874
