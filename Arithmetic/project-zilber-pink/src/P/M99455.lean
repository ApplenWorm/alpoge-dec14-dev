module

public import P.M14297

@[expose] public section

open Finset

namespace w357961

namespace w080086

set_option linter.unusedSectionVars false

variable {Q : Type} [Fintype Q] [DecidableEq Q] {J k : ℕ} (L : Fin 3 → (w651222 → Q) → ℚ)
  (R : Fin J → (w651222 → Q) → ℚ)

def v804236 (c : Fin 3) (o : Option (Fin J)) : (w651222 → Q) → ℚ :=
  if c = 0 then o.elim 0 R else o.elim (L c) 0

def v940478 (τ : Fin 3 → ℕ) (ν : Fin k → Option (Fin J)) (z : w651222 → Fin k → Q) : ℚ :=
  ∑ ω : Fin k → Fin 3, if ∀ c, #{i | ω i = c} = τ c then ∏ i, v804236 L R (ω i) (ν i) fun l => z l i
    else 0

def w631534 (τ : Fin 3 → ℕ) (ν : Fin k → Option (Fin J)) (z : w651222 → {i // ν i = none} → Q) : ℚ :=
  ∑ ω : Fin k → Fin 3, if (∀ c, #{i | ω i = c} = τ c) ∧ ∀ i, ω i = 0 ↔ ν i ≠ none then
    ∏ i : {i // ν i = none}, L (ω i) fun l => z l i else 0

variable {L R}

theorem w626866 (h : L 0 = ∑ j, R j) (τ : Fin 3 → ℕ) :
    w983708 L k τ = ∑ ν, v940478 L R τ ν := by
  funext z
  have hp (c w) : ∑ o, v804236 L R c o w = L c w := by
    fin_cases c <;> simp [v804236, Fintype.sum_option, h]
  simp only [w983708, v940478, Finset.sum_apply, ← hp, Fintype.prod_sum]
  rw [sum_comm]
  simp only [sum_ite_irrel, sum_const_zero]

theorem w872696 (q : ℚ) (τ : Fin 3 → ℕ) (ν : Fin k → Option (Fin J)) :
    v940478 (q • L) (q • R) τ ν = q ^ k • v940478 L R τ ν := by
  funext z
  simp only [v940478, Pi.smul_apply, smul_eq_mul, mul_sum, mul_ite, mul_zero, ← Fin.prod_const,
    ← prod_mul_distrib]
  congr! with ω _ _ i
  cases ν i <;> by_cases hc : ω i = 0 <;> simp [v804236, hc]

theorem w162357 (τ : Fin 3 → ℕ) :
    ∑ ν : Fin k → Option (Fin J), ∑ z, |(v940478 L R τ ν z : ℝ)| ≤
    (∑ o, ∑ c, ∑ z, |(v804236 L R c o z : ℝ)|) ^ k := by
  calc _ ≤ ∑ ν : Fin k → Option (Fin J), ∑ z : w651222 → Fin k → Q, ∑ ω : Fin k → Fin 3,
        ∏ i, |(v804236 L R (ω i) (ν i) (fun l => z l i) : ℝ)| := by
        gcongr with ν _ z _
        rw [v940478, Rat.cast_sum]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ω _ => ?_)
        split_ifs
        · rw [Rat.cast_prod, Finset.abs_prod]
        · simpa using prod_nonneg fun i _ => abs_nonneg _
    _ = _ := by
        rw [← Fin.prod_const]
        simp only [Fintype.prod_sum]
        refine sum_congr rfl fun ν _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun ω _ => Fintype.sum_equiv (Equiv.piComm _) _ _ fun _ => rfl

theorem w570981 (τ : Fin 3 → ℕ) (ν : Fin k → Option (Fin J)) (z : w651222 → Fin k → Q) :
    v940478 L R τ ν z = (∏ i, (ν i).elim 1 R fun l => z l i) * w631534 L τ ν fun l i => z l i := by
  simp only [v940478, w631534, mul_sum, mul_ite, mul_zero]
  refine sum_congr rfl fun ω _ => ?_
  by_cases hC : ∀ c, #{i | ω i = c} = τ c
  · by_cases hD : ∀ i, ω i = 0 ↔ ν i ≠ none
    · rw [if_pos hC, if_pos ⟨hC, hD⟩, ← prod_subtype {i | ν i = none} (by simp)
        fun i => L (ω i) fun l => z l i, prod_filter, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      have := hD i
      cases h : ν i <;> simp_all [v804236]
    · obtain ⟨i, hi⟩ := not_forall.1 hD
      rw [if_pos hC, if_neg fun h => hi (h.2 i)]
      refine prod_eq_zero (mem_univ i) ?_
      cases h : ν i <;> by_cases h0 : ω i = 0 <;> simp_all [v804236]
  · simp [hC]

theorem w270859 (h : ∀ c, Integral (L c)) (τ : Fin 3 → ℕ) (ν : Fin k → Option (Fin J)) :
    Integral (w631534 L τ ν) := by
  choose f hf using h
  exact fun z => ⟨_, by simp only [w631534, hf]; norm_cast⟩

theorem w667894 {τ : Fin 3 → ℕ} {ν : Fin k → Option (Fin J)} (h : #{i | ν i ≠ none} ≠ τ 0) :
    v940478 L R τ ν = 0 := by
  funext z
  rw [w570981, Pi.zero_apply, w631534]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun ω _ => if_neg ?_)
  rintro ⟨hC, hD⟩
  exact h (by rw [← hC 0]; congr 1; ext i; simp [hD i])

variable {u : ℕ} {p : Fin J → ℕ}

theorem w429086 (hQ : Fintype.card Q = 2 ^ u) (hL : ∀ c, Integral (L c))
    (hR : ∀ j, w962155 w575383 (R j) fun e => 2 ^ ![p j, p j, u - p j, u - p j] e) (τ : Fin 3 → ℕ)
    (ν : Fin k → Option (Fin J)) {a b n : ℕ} (ha : ∑ i, (ν i).elim 0 p = a)
    (hb : ∑ i, (ν i).elim 0 (fun j => u - p j) = b) (hn : #{i | ν i = none} = n) :
    w962155 w575383 (v940478 L R τ ν) fun e => 2 ^ (![a, a, b, b] e + u * n * ![1, 1, 2, 0] e) := by
  haveI : Nonempty Q := Fintype.card_pos_iff.1 (by rw [hQ]; positivity)
  have h1 : w962155 w575383 (w127807 fun i : Fin k => (ν i).elim 1 R) fun e =>
      ∏ i, 2 ^ ![(ν i).elim 0 p, (ν i).elim 0 p, (ν i).elim 0 (u - p ·),
        (ν i).elim 0 (u - p ·)] e := by
    refine w962155.w127807 fun i => ?_
    cases ν i
    exacts [w962155.v122109.mono fun _ => Nat.one_le_two_pow, hR _]
  have h3 : w356815 (v940478 L R τ ν) (w595371 (w127807 fun i : Fin k => (ν i).elim 1 R) (w631534 L τ ν)) :=
    w356815.sub' (fun _ x => (x, fun i => x i)) (w570981 τ ν)
  refine w962155.mono (h3.trans (h1.w595371 (w953701 (w270859 hL τ ν)))) fun e => le_of_eq ?_
  rw [prod_pow_eq_pow_sum, Fintype.card_fun, Fintype.card_subtype, hn, hQ, ← pow_mul, ← pow_mul,
    ← pow_add]
  fin_cases e <;> simp [ha, hb, mul_assoc]

theorem w143392 (hQ : Fintype.card Q = 2 ^ u) (hL : ∀ c, Integral (L c)) (hp : ∀ j, p j ≤ u)
    (hR : ∀ j, w962155 w575383 (R j) fun e => 2 ^ ![p j, p j, u - p j, u - p j] e) (τ : Fin 3 → ℕ)
    (P : ℕ) :
    w962155 w575383 (∑ ν : Fin k → Option (Fin J),
      if ∑ i, (ν i).elim 0 p = P then v940478 L R τ ν else 0) fun e =>
      ((J + 1) ^ k) ^ ![1, 1, 1, 0] e *
        2 ^ (![min P (u * τ 0), min P (u * τ 0), u * τ 0 - P, u * τ 0 - P] e +
        u * (k - τ 0) * ![1, 1, 2, 0] e) := by
  refine w962155.mono ((w356815.v078602 fun ν => ?_).trans (w962155.w595371 w495485 (w356815.v419109 (w372561 w575383
    fun e => Fin (2 ^ (![min P (u * τ 0), min P (u * τ 0), u * τ 0 - P, u * τ 0 - P] e +
      u * (k - τ 0) * ![1, 1, 2, 0] e)))))) fun e => le_of_eq ?_
  · split_ifs with hP
    · by_cases hτ : #{i | ν i ≠ none} = τ 0
      · have hk : P + ∑ i, (ν i).elim 0 (u - p ·) = u * τ 0 := by
          rw [← hP, ← hτ, ← sum_add_distrib, card_filter, mul_sum]
          refine sum_congr rfl fun i _ => ?_
          cases ν i with
          | none => simp
          | some j => simpa using Nat.add_sub_of_le (hp j)
        have := card_filter_add_card_filter_not (s := univ) (ν · = none)
        have h2 : #{i | ¬ν i = none} = τ 0 := hτ
        simp only [card_univ, Fintype.card_fin] at this
        exact w962155.mono (w429086 (b := u * τ 0 - P) (n := k - τ 0) hQ hL hR τ ν hP (by omega)
          (by omega)) fun e => le_of_eq (by rw [min_eq_left (by omega)])
      · rw [w667894 hτ]; exact w962155.v665726
    · exact w962155.v665726
  · simp only [Fintype.card_fun, Fintype.card_option, Fintype.card_fin]

theorem w959417 {m : ℕ} (w513829 : 0 < J) (hm : m ≤ k) (P : ℕ) :
    ∑ e : Fin 4, Real.log (((J + 1) ^ k) ^ ![1, 1, 1, 0] e *
      2 ^ (![min P (u * m), min P (u * m), u * m - P,
      u * m - P] e + u * (k - m) * ![1, 1, 2, 0] e) : ℕ) ≤
      (2 * u * k + 2 * u * (k - m) + 3 * k) * Real.log 2 + 3 * k * Real.log J := by
  have hJ1 : Real.log (J + 1) ≤ Real.log 2 + Real.log J := by
    rw [← Real.log_mul two_ne_zero (by positivity)]
    exact Real.log_le_log (by positivity) (by norm_cast; omega)
  have hab : (min P (u * m) : ℝ) + ((u * m - P : ℕ) : ℝ) = u * m := by
    exact_mod_cast (by omega : min P (u * m) + (u * m - P) = u * m)
  simp only [Fin.sum_univ_four]
  norm_num [Real.log_mul, Real.log_pow, Nat.cast_sub hm, (by positivity : ((J : ℝ) + 1) ^ k ≠ 0)]
  nlinarith [mul_le_mul_of_nonneg_left hJ1 (by positivity : (0 : ℝ) ≤ 3 * k), hab,
    Real.log_nonneg one_le_two]

end w080086

end w357961
