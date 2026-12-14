import P.M46214

open MvPolynomial
open scoped BigOperators

namespace w403962.w233010.w854193
open w439130

private lemma w758172 {x y : ℕ} (h : x.Coprime y) :
    w351061.w856042 (x * y) = w351061.w856042 x * w351061.w856042 y := by
  unfold w351061.w856042
  rw [h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors]

private lemma w688113 (x : ℕ) : 0 < w351061.w856042 x :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma w154764 {x : ℕ} (hx : 0 < x) : w439130.v023688 (x : ℤ) = Real.log x := by
  have : (1 : ℝ) ≤ x := by exact_mod_cast hx
  simp [w439130.v023688, max_eq_right this]

private lemma w587362 {x c : ℕ} (hx : 0 < x) (hxc : x ≤ c) :
    0 ≤ Real.log x ∧ Real.log x ≤ Real.log c := by
  have h1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  exact ⟨Real.log_nonneg h1, Real.log_le_log (by linarith) (by exact_mod_cast hxc)⟩

private lemma w959417 {r x w : ℕ} {u : Fin r → ℕ} (hx : 0 < x)
    (h : x = w * ∏ e, u e ^ ((e : ℕ) + 1)) :
    ∑ e : Fin r, (((e : ℕ) : ℝ) + 1) * Real.log (u e) ≤ Real.log x := by
  have hw : 0 < w := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h; omega
  have hu : ∀ e, 0 < u e := fun e => Nat.pos_of_ne_zero fun h0 => by
    have : ∏ e, u e ^ ((e : ℕ) + 1) = 0 := Finset.prod_eq_zero (Finset.mem_univ e) (by simp [h0])
    rw [this, mul_zero] at h; omega
  have hx' : (x : ℝ) = w * ∏ e, (u e : ℝ) ^ ((e : ℕ) + 1) := by exact_mod_cast h
  have hu' : ∀ e, (u e : ℝ) ^ ((e : ℕ) + 1) ≠ 0 := fun e => pow_ne_zero _
      (by exact_mod_cast (hu e).ne')
  rw [hx', Real.log_mul (by exact_mod_cast hw.ne') (Finset.prod_ne_zero_iff.mpr fun e _ => hu' e),
    Real.log_prod fun e _ => hu' e]
  simp only [Real.log_pow]
  push_cast
  have : 0 ≤ Real.log w := Real.log_nonneg (by exact_mod_cast hw)
  linarith

theorem w970533 : w232470 := by
  intro hS j r m D N κ k a b c hj hr hDN w328243 hk ha hab hcop habc hc w062432
  let x : Fin 3 → ℕ := ![a, b, c]
  have hx0 : x 0 = a := rfl
  have hx1 : x 1 = b := rfl
  have hx2 : x 2 = c := rfl
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hxpos : ∀ v, 0 < x v := by
    intro v; fin_cases v <;> simp [x] <;> omega
  have hxc : ∀ v, x v ≤ c := by
    intro v; fin_cases v <;> simp [x] <;> omega
  have hac : a.Coprime c := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hbc : b.Coprime c := by rw [← habc]; exact Nat.coprime_add_self_right.mpr hcop.symm
  have w124295 : Pairwise fun v v' => (x v).Coprime (x v') := by
    intro v v' hvv'
    fin_cases v <;> fin_cases v' <;> simp [x] at hvv' ⊢ <;>
      first | exact hcop | exact hcop.symm | exact hac | exact hac.symm | exact hbc | exact hbc.symm
  choose W U hWU w787944 w120466 using fun v => hS (x v) r (hxpos v) hr
  have w953582 : ∀ v e, U v e ∣ x v := fun v e => by
    rw [hWU v]
    exact Dvd.dvd.mul_left ((dvd_pow_self (U v e) (Nat.succ_ne_zero _)).trans
      (Finset.dvd_prod_of_mem (fun e : Fin r => U v e ^ ((e : ℕ) + 1)) (Finset.mem_univ e))) _
  have w957320 : ∀ v, W v ∣ x v := fun v => by rw [hWU v]; exact dvd_mul_right _ _
  let w366591 : w937576 r → ℕ := Sum.elim ![a, b] (Sum.elim W fun p => U p.1 p.2)
  have w830813 : ∀ l, 0 < w366591 l ∧ w366591 l ≤ c := by
    rintro (i | v | ⟨v, e⟩)
    · fin_cases i
      · exact ⟨ha, show a ≤ c by omega⟩
      · exact ⟨hb, show b ≤ c by omega⟩
    · exact ⟨Nat.pos_of_dvd_of_pos (w957320 v) (hxpos v),
        (Nat.le_of_dvd (hxpos v) (w957320 v)).trans (hxc v)⟩
    · exact ⟨Nat.pos_of_dvd_of_pos (w953582 v e) (hxpos v),
        (Nat.le_of_dvd (hxpos v) (w953582 v e)).trans (hxc v)⟩
  have w159769 : ∀ l, w439130.v023688 (w366591 l : ℤ) = Real.log (w366591 l) := fun l => w154764 (w830813 l).1
  have w463900 : ∀ l, 0 ≤ Real.log (w366591 l) ∧ Real.log (w366591 l) ≤ Real.log c :=
    fun l => w587362 (w830813 l).1 (w830813 l).2
  have w313145 : ∀ v e, 0 < U v e := fun v e => (w830813 (.inr (.inr (v, e)))).1
  have w977939 : ∀ v e, 0 ≤ Real.log (U v e) ∧ Real.log (U v e) ≤ Real.log c :=
    fun v e => w463900 (.inr (.inr (v, e)))
  have w262360 : 0 < Real.log c := Real.log_pos (by exact_mod_cast (by omega : 1 < c))
  have w761660 : 0 < 4 * Real.log c := by linarith
  have w376869 : 8 ≤ (r + 2) ^ 3 * (N + 1) := calc
    8 = 2 ^ 3 := by norm_num
    _ ≤ (r + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
  have w963490 : (4 : ℝ) ≤ k := by unfold w391297 at hk; exact_mod_cast (by omega : 4 ≤ k)
  let τ : w937576 r → ℝ := Sum.elim (fun i => Real.log (w366591 (.inl i)) / (4 * Real.log c))
      fun _ => 1 / 4
  have hτ : ∀ l, 0 ≤ τ l ∧ w439130.v023688 (w366591 l : ℤ) ≤ τ l * (4 * Real.log c) ∧ τ l ≤ 1 / 4 := by
    intro l
    rw [w159769]
    rcases l with i | l
    · simp only [τ, Sum.elim_inl]
      refine ⟨div_nonneg (w463900 _).1 w761660.le, (div_mul_cancel₀ _ w761660.ne').ge, ?_⟩
      rw [div_le_iff₀ w761660]; linarith [(w463900 (.inl i)).2]
    · simp only [τ, Sum.elim_inr]
      exact ⟨by norm_num, by linarith [(w463900 (.inr l)).2], le_rfl⟩
  have w365541 : ∀ v, eval (fun l => (w366591 l : ℤ)) (v489398 r v) = x v := by
    intro v; fin_cases v <;> simp [v489398, w366591, x, ← habc]
  refine ⟨fun l => (w366591 l : ℤ), τ, rfl, rfl, hτ, ?_, ?_⟩
  · intro v
    rw [v748800, map_sub, w365541 v, hWU v]
    simp [w366591]
  intro s hs
  obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
  ·
    have hp0 : ∀ (v : Fin 3) (e : Fin r),
        eval (fun l => (w366591 l : ℤ)) (v485645 r 0 (.inl (v, e))) = (U v e : ℤ) := by
      intro v e; simp [v485645, w366591]
    have w595742 : ∀ i : Fin 2, eval (fun l => (w366591 l : ℤ)) (v485645 r 0 (.inr i)) = 1 := by
      intro i; rw [show v485645 r 0 (.inr i) = 1 from rfl]; simp
    have w796217 : ∀ i : Fin 2, v495401 r m D κ 0 (.inr i) = 0 := fun _ => rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (⟨v, e⟩ | i)
      · rw [hp0, w154764 (w313145 v e)]
        refine ⟨?_, by exact_mod_cast w313145 v e, (w977939 v e).2⟩
        show (e : ℕ) * D - 4 * (m + 1) ^ 2 * ((e : ℕ) + 1) ≤ k
        have h1 : (e : ℕ) * D ≤ r * (N + 1) := Nat.mul_le_mul e.2.le (by omega)
        have h2 : r ≤ (r + 2) ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
        have h3 := Nat.mul_le_mul_right (N + 1) h2
        unfold w391297 at hk
        omega
      · rw [w595742, w796217]
        exact ⟨Nat.zero_le _, one_pos, by simpa [w439130.v023688] using w262360.le⟩
    · rintro (⟨v, e⟩ | i) (⟨v', e'⟩ | i') hff'
      · rw [hp0, hp0, Nat.isCoprime_iff_coprime]
        by_cases w573381 : v = v'
        · subst w573381
          exact w787944 v fun h => hff' (by rw [h])
        · exact Nat.Coprime.coprime_dvd_right (w953582 v' e')
            (Nat.Coprime.coprime_dvd_left (w953582 v e) (w124295 w573381))
      · rw [w595742]; exact isCoprime_one_right
      · rw [w595742]; exact isCoprime_one_left
      · rw [w595742]; exact isCoprime_one_left
    · show 0 ≤ (τ (.inl 0) + τ (.inl 1)) * D + ((N : ℝ) - 2 * D) / 4
      have w198936 : (2 * D : ℝ) ≤ N := by exact_mod_cast hDN
      exact add_nonneg (mul_nonneg (add_nonneg (hτ _).1 (hτ _).1) (Nat.cast_nonneg _))
        (div_nonneg (by linarith) (by norm_num))
    · show (Real.log (a : ℕ) / (4 * Real.log c) + Real.log (b : ℕ) / (4 * Real.log c)) * D
          + ((N : ℝ) - 2 * D) / 4 + 1 / k ≤ _
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [w796217, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
      have w220495 : ∀ (v : Fin 3) (e : Fin r),
          (((e : ℕ) : ℝ) * D - 4 * ((m : ℝ) + 1) ^ 2 * (((e : ℕ) : ℝ) + 1)) * Real.log (U v e) /
              (4 * Real.log c)
            ≤ (v495401 r m D κ 0 (.inl (v, e)) : ℝ) *
              (w439130.v023688 (eval (fun l => (w366591 l : ℤ)) (v485645 r 0 (.inl (v, e)))) /
                  (4 * Real.log c)) := by
        intro v e
        rw [hp0, w154764 (w313145 v e)]
        have h' : (e : ℕ) * D ≤ ((e : ℕ) * D - 4 * (m + 1) ^ 2 * ((e : ℕ) + 1)) + 4 * (m + 1) ^ 2 *
            ((e : ℕ) + 1) :=
          le_tsub_add
        have h'' : ((e : ℕ) : ℝ) * D ≤ (((e : ℕ) * D - 4 * (m + 1) ^ 2 * ((e : ℕ) + 1) : ℕ) : ℝ)
            + 4 * ((m : ℝ) + 1) ^ 2 * (((e : ℕ) : ℝ) + 1) := by exact_mod_cast h'
        have hE : ((e : ℕ) : ℝ) * D - 4 * ((m : ℝ) + 1) ^ 2 * (((e : ℕ) : ℝ) + 1)
            ≤ (v495401 r m D κ 0 (.inl (v, e)) : ℝ) := by
          show _ ≤ (((e : ℕ) * D - 4 * (m + 1) ^ 2 * ((e : ℕ) + 1) : ℕ) : ℝ)
          linarith
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right hE (div_nonneg (w977939 v e).1 w761660.le)
      refine le_trans ?_ (Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun e _ => w220495 v e)
      have hident : ∑ v, ∑ e : Fin r, (((e : ℕ) : ℝ) * D - 4 * ((m : ℝ) + 1) ^ 2 *
          (((e : ℕ) : ℝ) + 1))
            * Real.log (U v e) / (4 * Real.log c)
          = (D * ∑ v, ∑ e : Fin r, ((e : ℕ) : ℝ) * Real.log (U v e)
            - 4 * ((m : ℝ) + 1) ^ 2 * ∑ v, ∑ e : Fin r, (((e : ℕ) : ℝ) + 1) * Real.log (U v e))
            / (4 * Real.log c) := by
        simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun e _ => by ring
      rw [hident, le_div_iff₀ w761660]
      have w006672 : Real.log (w351061.w856042 (a * b * c)) = Real.log (w351061.w856042 a) + Real.log
          (w351061.w856042 b)
          + Real.log (w351061.w856042 c) := by
        have h := fun y => (Nat.cast_pos.mpr (w688113 y) : (0 : ℝ) < w351061.w856042 y)
        rw [w758172 (Nat.Coprime.mul_right hac.symm hbc.symm).symm,
            w758172 hcop]
        push_cast
        rw [Real.log_mul (mul_pos (h a) (h b)).ne' (h c).ne', Real.log_mul (h a).ne' (h b).ne']
      have hS1 : (1 - 2 / (r : ℝ)) * (Real.log a + Real.log b + Real.log c) - Real.log
          (w351061.w856042 (a * b * c))
          ≤ ∑ v, ∑ e : Fin r, ((e : ℕ) : ℝ) * Real.log (U v e) := by
        have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => w120466 v
        rw [w006672]
        simp only [Fin.sum_univ_three, hx0, hx1, hx2] at this ⊢
        linarith
      have hS2 : ∑ v, ∑ e : Fin r, (((e : ℕ) : ℝ) + 1) * Real.log (U v e)
          ≤ Real.log a + Real.log b + Real.log c := by
        have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => w959417 (hxpos v) (hWU v)
        simp only [Fin.sum_univ_three, hx0, hx1, hx2] at this ⊢
        linarith
      have hla := w587362 ha (by omega : a ≤ c)
      have hlb := w587362 hb (by omega : b ≤ c)
      have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
      have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
      have w512123 : ((N : ℝ) + 12 * ((m : ℝ) + 1) ^ 2 + 1) *
          (j * r) + 6 * j * D ≤ r * D + 2 * D * (j * r) := by
        exact_mod_cast w328243
      have e1 : ((N : ℝ) + 12 * ((m : ℝ) + 1) ^ 2 + 1 + 6 * D / r) * (j * r)
          = ((N : ℝ) + 12 * ((m : ℝ) + 1) ^ 2 + 1) * (j * r) + 6 * j * D := by
        field_simp
      have e2 : ((D : ℝ) / j + 2 * D) * (j * r) = r * D + 2 * D * (j * r) := by
        field_simp
      have hG : (N : ℝ) + 12 * ((m : ℝ) + 1) ^ 2 + 1 + 6 * D / r ≤ D / j + 2 * D :=
        le_of_mul_le_mul_right (by rw [e1, e2]; exact w512123) (mul_pos hj0 hr0)
      have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
      have w143865 : (0 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by positivity
      have p1 := mul_le_mul_of_nonneg_left hS1 hD0
      have p2 := mul_le_mul_of_nonneg_left w062432 hD0
      have w042049 := mul_le_mul_of_nonneg_left hS2 w143865
      have w182631 := mul_le_mul_of_nonneg_left (add_le_add hla.2 hlb.2) w143865
      have w682313 := mul_le_mul_of_nonneg_left (add_le_add hla.2 hlb.2) (div_nonneg hD0 hr0.le)
      have w734003 := mul_le_mul_of_nonneg_left hG w262360.le
      have w868376 : 4 * (Real.log c * (k : ℝ)⁻¹) ≤ Real.log c := calc
        4 * (Real.log c * (k : ℝ)⁻¹) ≤ k * (Real.log c * (k : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right w963490 (mul_nonneg w262360.le (inv_nonneg.mpr (Nat.cast_nonneg _)))
        _ = Real.log c := by field_simp
      have eL : ((Real.log (a : ℕ) / (4 * Real.log c) + Real.log (b : ℕ) / (4 * Real.log c)) * D
          + ((N : ℝ) - 2 * D) / 4 + 1 / k) * (4 * Real.log c)
          = (Real.log a + Real.log b) * D + ((N : ℝ) - 2 * D) * Real.log c + 4 *
              (Real.log c * (k : ℝ)⁻¹) := by
        field_simp
      rw [eL]
      simp only [div_eq_mul_inv] at p1 p2 w682313 w734003
      linarith [p1, p2, w042049, w182631, w682313, w734003, w868376]
  ·
    have hp1 : ∀ i : Fin 2, eval (fun l => (w366591 l : ℤ)) (v485645 r 1 (.inr i)) = (x i.succ : ℤ) := by
      intro i; exact w365541 _
    have w630198 : ∀ p : Fin 3 × Fin r, eval (fun l => (w366591 l : ℤ)) (v485645 r 1 (.inl p)) = 1 := by
      intro p; rw [show v485645 r 1 (.inl p) = 1 from rfl]; simp
    have w400209 : ∀ p : Fin 3 × Fin r, v495401 r m D κ 1 (.inl p) = 0 := fun _ => rfl
    have w152260 : ∀ i : Fin 2, v495401 r m D κ 1 (.inr i) = 3 * κ + 2 := fun _ => rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (p | i)
      · rw [w630198, w400209]
        exact ⟨Nat.zero_le _, one_pos, by simpa [w439130.v023688] using w262360.le⟩
      · rw [hp1, w152260, w154764 (hxpos _)]
        refine ⟨?_, by exact_mod_cast hxpos _, (w587362 (hxpos _) (hxc _)).2⟩
        unfold w391297 at hk; omega
    · rintro (p | i) (p' | i') hff'
      · rw [w630198]; exact isCoprime_one_left
      · rw [w630198]; exact isCoprime_one_left
      · rw [w630198]; exact isCoprime_one_right
      · rw [hp1, hp1, Nat.isCoprime_iff_coprime]
        exact w124295 fun h => hff' (by rw [Fin.succ_injective _ h])
    · show (0 : ℝ) ≤ (2 * κ + 1) / 2
      positivity
    · show ((2 : ℝ) * κ + 1) / 2 + 1 / k ≤ _
      rw [Fintype.sum_sum_type, Fin.sum_univ_two]
      simp only [w400209, w152260, hp1, Nat.cast_zero, zero_mul, Finset.sum_const_zero, zero_add]
      rw [w154764 (hxpos _), w154764 (hxpos _)]
      simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hx1, hx2]
      have w917417 : c ≤ b * b := by nlinarith
      have w113627 : Real.log c ≤ 2 * Real.log b := by
        have : Real.log c ≤ Real.log ((b : ℝ) * b) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < c)) (by exact_mod_cast w917417)
        rw [Real.log_mul (by exact_mod_cast hb.ne') (by exact_mod_cast hb.ne')] at this
        linarith
      have w694113 : ((3 * κ + 2 : ℕ) : ℝ) * (Real.log b / (4 * Real.log c))
          + ((3 * κ + 2 : ℕ) : ℝ) * (Real.log c / (4 * Real.log c))
          = ((3 : ℝ) * κ + 2) * (Real.log b + Real.log c) / (4 * Real.log c) := by
        push_cast; ring
      rw [w694113, le_div_iff₀ w761660]
      have w087246 : 0 ≤ ((3 : ℝ) * κ + 2) * (2 * Real.log b - Real.log c) := mul_nonneg
          (by positivity) (by linarith)
      have w105579 : Real.log c * (1 / k) ≤ Real.log c * (1 / 4) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num) w963490) w262360.le
      have w358612 : 0 ≤ (κ : ℝ) * Real.log c := mul_nonneg (Nat.cast_nonneg _) w262360.le
      nlinarith [w087246, w105579, w358612]

end w403962.w233010.w854193
