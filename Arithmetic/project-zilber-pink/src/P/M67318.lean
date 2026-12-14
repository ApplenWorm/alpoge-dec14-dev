import Mathlib

set_option autoImplicit false
namespace w399838.K.w669762
open Finset
variable {σ : Type} [Fintype σ]

def w246440 (s : Finset σ) (b : σ → σ → ℤ) (c : σ → ℚ) : σ → ℚ := fun i => ∑ j ∈ s, c j * b j i
theorem w120188 (s : Finset σ) (b : σ → σ → ℤ) (c : σ → ℚ) (m : σ → ℤ) : ∑ i, m i * w246440 s b c i = ∑ j ∈ s, c j * (∑ i, m i * b j i : ℤ) := by
  simp only [w246440, Int.cast_sum, Int.cast_mul, mul_sum, mul_left_comm]
  exact sum_comm

theorem v569334 (𝓜 : Set (σ → ℤ)) {M C : ℕ} (h : ∀ m ∈ 𝓜, ∀ i, |m i| ≤ M) (hC : 2 * (Fintype.card σ * M) ≤ C) (C1 : 1 ≤ C) (k : ℕ)
    (s : Finset σ) (b : σ → σ → ℤ) (B : ℕ) (sk : s.card ≤ k) (hb : ∀ j i, |b j i| ≤ B) :
    ∃ (s' : Finset σ) (b' : σ → σ → ℤ), (∀ j i, |b' j i| ≤ ((C * B) ^ 2 ^ k : ℕ)) ∧ (∀ j ∈ s', ∀ m ∈ 𝓜, ∑ i, m i * b' j i = 0) ∧
      ∀ c, (∀ m ∈ 𝓜, ∑ i, m i * w246440 s b c i = 0) → ∃ c', w246440 s' b' c' = w246440 s b c := by
  classical
  have z : ∀ k (s : Finset σ) (b : σ → σ → ℤ) (B : ℕ), (∀ j i, |b j i| ≤ B) → ∀ j i, |b j i| ≤ ((C * B) ^ 2 ^ k : ℕ) := fun k s b B hb j i =>
    (hb j i).trans (Int.ofNat_le.2 ((Nat.le_mul_of_pos_left B C1).trans (Nat.le_self_pow (by positivity) _)))
  induction k generalizing s b B with
  | zero => exact ⟨s, b, z 0 s b B hb, fun j m => by simp [card_eq_zero.1 (Nat.le_zero.1 sk)] at m, fun c _ => ⟨c, rfl⟩⟩
  | succ k ih =>
    by_cases e : ∀ j ∈ s, ∀ m ∈ 𝓜, ∑ i, m i * b j i = 0
    · exact ⟨s, b, z _ s b B hb, e, fun c _ => ⟨c, rfl⟩⟩
    simp only [not_forall] at e
    obtain ⟨j₀, m₀, m, mm, e⟩ := e
    have mu : ∀ j j' i, |(∑ i, m i * b j i) * b j' i| ≤ Fintype.card σ * (M * B) * B := fun j j' i => by
      rw [abs_mul]
      refine mul_le_mul ((abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (M * B : ℤ) fun i _ => ?_).trans_eq (by simp)))
        (hb j' i) (abs_nonneg _) (by positivity)
      rw [abs_mul]
      exact mul_le_mul (h m mm i) (hb j i) (abs_nonneg _) (by positivity)
    obtain ⟨s', b', p, q, r⟩ := ih (s.erase j₀) (fun j i => (∑ i, m i * b j₀ i) * b j i - (∑ i, m i * b j i) * b j₀ i) (C * B * B)
      (by rw [card_erase_of_mem m₀]; omega) fun j i => (abs_sub _ _).trans ((add_le_add (mu _ _ _) (mu _ _ _)).trans (by
        have := Int.ofNat_le.2 (Nat.mul_le_mul_right (B * B) hC)
        push_cast at this ⊢
        linarith))
    refine ⟨s', b', by rwa [pow_succ', pow_mul, show (C * B) ^ 2 = C * (C * B * B) by ring], q, fun c hc => ?_⟩
    have f : w246440 (s.erase j₀) (fun j i => (∑ i, m i * b j₀ i) * b j i - (∑ i, m i * b j i) * b j₀ i)
        (fun j => c j / (∑ i, m i * b j₀ i : ℤ)) = w246440 s b c := funext fun i => by
      have := (w120188 s b c m).symm.trans (hc m mm)
      rw [w246440, w246440, sum_erase _ (by rw [sub_self, Int.cast_zero, mul_zero]), ← sub_zero (∑ j ∈ s, c j * b j i),
        ← zero_mul ((b j₀ i : ℚ) / (∑ i, m i * b j₀ i : ℤ)), ← this, sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      have := Int.cast_ne_zero (α := ℚ).2 e
      rw [Int.cast_sub, Int.cast_mul, Int.cast_mul]
      field_simp
    exact f ▸ r _ (by rwa [f])

omit [Fintype σ] in
theorem v532100 {R : ℕ} {P : MvPolynomial σ ℂ} (d : P.totalDegree ≤ R) (a b : σ → ℂ) (t : ℂ) (h : MvPolynomial.eval (t • b + a) P ≠ 0) :
    ∃ u ≤ R, MvPolynomial.eval ((u : ℂ) • b + a) P ≠ 0 := by
  have e : ∀ t : ℂ, (MvPolynomial.aeval (fun i => Polynomial.C (b i) * Polynomial.X + Polynomial.C (a i)) P).eval t =
      MvPolynomial.eval (t • b + a) P := fun t => by
    rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval, ← MvPolynomial.coe_aeval_eq_eval]
    exact congrArg (MvPolynomial.aeval · P) (funext fun i => by
      rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X, mul_comm]; rfl)
  by_contra! k
  refine h ((e t).symm.trans ?_)
  rw [Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (Nat.cast_injective.comp (Fin.val_injective (n := R + 1)))
    (fun u => (e _).trans (k u (Nat.lt_succ_iff.1 u.2))) (by
      have := MvPolynomial.aeval_natDegree_le P d _ fun i => Polynomial.natDegree_linear_le (a := b i) (b := a i)
      rw [Fintype.card_fin]; omega), Polynomial.eval_zero]

omit [Fintype σ] in
theorem w623496 {R : ℕ} {P : MvPolynomial σ ℂ} (d : P.totalDegree ≤ R) (b : σ → σ → ℂ) (c : σ → ℂ) (s : Finset σ) (a : σ → ℂ)
    (h : MvPolynomial.eval (∑ j ∈ s, c j • b j + a) P ≠ 0) :
    ∃ u : σ → ℕ, (∀ j, u j ≤ R) ∧ MvPolynomial.eval (∑ j ∈ s, (u j : ℂ) • b j + a) P ≠ 0 := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty => exact ⟨0, fun _ => R.zero_le, h⟩
  | insert j s n ih =>
    rw [sum_insert n, add_assoc] at h
    obtain ⟨t, l, h⟩ := v532100 d _ _ _ h
    rw [add_left_comm] at h
    obtain ⟨u, l', h⟩ := ih _ h
    refine ⟨Function.update u j t, fun i => by rw [Function.update_apply]; split_ifs; exacts [l, l' i], ?_⟩
    rwa [sum_insert n, Function.update_self, add_assoc, add_left_comm,
      sum_congr rfl fun i m => by rw [Function.update_of_ne (ne_of_mem_of_not_mem m n)]]

theorem w502884 (𝓜 : Set (σ → ℤ)) {M R T : ℕ} (h : ∀ m ∈ 𝓜, ∀ i, |m i| ≤ M) (w588463 : 1 ≤ R) (n : Fintype.card σ ≤ R)
    (hT : R * (R * (2 * (R * M) + 1) ^ 2 ^ R) ≤ T) (U : Set (σ → ℚ)) (hU : ∀ x, x ∈ U ↔ ∀ m ∈ 𝓜, ∑ i, m i * x i = 0) :
    (∀ x ∈ U, (∀ i, (x i).den = 1) → x ∈ AddSubgroup.closure {x ∈ U | ∀ i, (x i).den = 1 ∧ |x i| ≤ T}) ∧
    ∀ P : MvPolynomial σ ℂ, P.totalDegree ≤ R → (∃ x ∈ U, MvPolynomial.eval (fun i => (x i : ℂ)) P ≠ 0) →
      ∃ x ∈ {x ∈ U | ∀ i, (x i).den = 1 ∧ |x i| ≤ T}, MvPolynomial.eval (fun i => (x i : ℂ)) P ≠ 0 := by
  classical
  obtain ⟨s, b, p, q, r⟩ := v569334 𝓜 (C := 2 * (R * M) + 1) h (by have := Nat.mul_le_mul_right M n; omega) (by omega) R univ
    (fun j i => if j = i then 1 else 0) 1 n fun j i => by split_ifs <;> simp
  have sp : ∀ x ∈ U, ∃ c, w246440 s b c = x := fun x m => by
    have : w246440 univ (fun j i => if j = i then 1 else 0) x = x := funext fun i => by simp [w246440]
    exact this ▸ r x (by rw [this]; exact (hU x).1 m)
  rw [mul_one] at p
  generalize (2 * (R * M) + 1) ^ 2 ^ R = B at p hT
  have k : ∀ c : σ → ℚ, (∀ j, |c j| ≤ R) → (∀ i, ∃ z : ℤ, w246440 s b c i = z) → w246440 s b c ∈ {x ∈ U | ∀ i, (x i).den = 1 ∧ |x i| ≤ T} :=
    fun c l z => ⟨(hU _).2 fun m mm => (w120188 ..).trans (sum_eq_zero fun j t => by rw [q j t m mm]; simp), fun i =>
      ⟨(z i).elim fun _ e => e ▸ Rat.den_intCast _, (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (R * B : ℚ) fun j _ => by
        rw [abs_mul]; exact mul_le_mul (l j) (by exact_mod_cast p j i) (abs_nonneg _) R.cast_nonneg).trans (by
        rw [nsmul_eq_mul]; exact_mod_cast (Nat.mul_le_mul_right _ (s.card_le_univ.trans n)).trans hT))⟩⟩
  have w588463 : (1 : ℚ) ≤ R := Nat.one_le_cast.2 w588463
  refine ⟨fun x m d => ?_, fun P d ⟨x, m, e⟩ => ?_⟩ <;> obtain ⟨c, rfl⟩ := sp x m
  · have o : ∀ j ∈ s, w246440 s b (Pi.single j 1) = fun i => (b j i : ℚ) := fun j t => funext fun i => by simp [w246440, Pi.single_apply, t]
    have e : ∀ i, w246440 s b c i = w246440 s b (fun j => Int.fract (c j)) i + ∑ j ∈ s, ⌊c j⌋ * b j i := fun i => by
      simp only [w246440, Int.cast_sum, Int.cast_mul, ← sum_add_distrib, ← add_mul, Int.fract_add_floor]
    rw [show w246440 s b c = w246440 s b (fun j => Int.fract (c j)) + ∑ j ∈ s, ⌊c j⌋ • fun i => (b j i : ℚ) from funext fun i => by simp [e i]]
    refine add_mem (AddSubgroup.subset_closure (k _ (fun j => (abs_of_nonneg (Int.fract_nonneg _)).trans_le ((Int.fract_lt_one _).le.trans w588463))
      fun i => ⟨(w246440 s b c i).num - ∑ j ∈ s, ⌊c j⌋ * b j i, ?_⟩)) (sum_mem fun j t => zsmul_mem (AddSubgroup.subset_closure ?_) _)
    · rw [Int.cast_sub, Rat.coe_int_num_of_den_eq_one (d i), e, add_sub_cancel_right]
    · rw [← o j t]
      exact k _ (fun l => by rw [Pi.single_apply]; split_ifs <;> simp [w588463]) fun i => ⟨_, congrFun (o j t) i⟩
  · have f : ∀ c : σ → ℚ, (fun i => (w246440 s b c i : ℂ)) = ∑ j ∈ s, (c j : ℂ) • (fun i => (b j i : ℂ)) + 0 := fun c => funext fun i => by simp [w246440]
    rw [f] at e
    obtain ⟨u, l, e⟩ := w623496 d _ _ s 0 e
    exact ⟨_, k (fun j => u j) (fun j => (Nat.abs_cast _).trans_le (Nat.cast_le.2 (l j))) fun i => ⟨∑ j ∈ s, u j * b j i, by simp [w246440]⟩,
      by rw [f]; simpa only [Rat.cast_natCast] using e⟩

end w399838.K.w669762
