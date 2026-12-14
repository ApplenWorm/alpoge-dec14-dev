module

public import P.M50631

@[expose] public section

namespace w357961.v810778.w152346
open Finset w933934 Classical
open Fintype (card)
noncomputable section

section
variable {k k' : ℤ} {a b : ℚ} {ι : Type}

lemma w747128 (h : w160857 k a) (hk : k' ≤ k) : w160857 k' a := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨n, rfl⟩ := Int.le.dest hk
  exact ⟨2 ^ n * z, by rw [zpow_add₀ two_ne_zero, zpow_natCast]; push_cast; ring⟩

lemma w760507 : w160857 k 0 := ⟨0, by simp⟩

lemma w311466 (h : w160857 k a) (h' : w160857 k b) : w160857 k (a + b) := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨z', rfl⟩ := h'
  exact ⟨z + z', by push_cast; ring⟩

lemma w708416 (h : w160857 k a) (h' : w160857 k b) : w160857 k (a - b) := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨z', rfl⟩ := h'
  exact ⟨z - z', by push_cast; ring⟩

lemma w536505 (h : w160857 k a) (h' : w160857 k' b) : w160857 (k + k') (a * b) := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨z', rfl⟩ := h'
  exact ⟨z * z', by rw [zpow_add₀ two_ne_zero]; push_cast; ring⟩

lemma w164641 (p : Prop) : w160857 0 (v777704 p) := by
  by_cases hp : p
  exacts [⟨1, by simp [hp]⟩, ⟨0, by simp [hp]⟩]

lemma w156430 {s : Finset ι} {f : ι → ℚ} (h : ∀ j ∈ s, w160857 k (f j)) : w160857 k (∑ j ∈ s, f j) :=
  sum_induction _ _ (fun _ _ => w311466) w760507 h

lemma w242342 (s : Finset ι) {k : ι → ℤ} {f : ι → ℚ} (h : ∀ j, w160857 (k j) (f j)) :
    w160857 (∑ j ∈ s, k j) (∏ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert j s hj ih => rw [sum_insert hj, prod_insert hj]; exact w536505 (h j) ih
end

lemma w154589 (p : Prop) : ev (v777704 p) = v777704 p := by
  by_cases hp : p
  · simpa [hp] using w908509 1
  · simpa [hp] using w908509 0

lemma w336985 {ι : Type} (s : Finset ι) (f : ι → w654877) : ev (∏ j ∈ s, f j) = ∏ j ∈ s, ev (f j) := by
  induction s using Finset.induction_on with
  | empty => simpa using w908509 1
  | insert j s hj ih => rw [prod_insert hj, prod_insert hj, w254328, ih]

variable {U : Type} [Fintype U] {σ : ℕ}

lemma w010025 {K : Type} [AddCommMonoid K] (f : w599270 → K) :
    ∑ t, f t = f none + (f (some true) + f (some false)) := by
  rw [Fintype.sum_option, Fintype.sum_bool]

lemma w283562 (w : (U → Bool) → ℚ) (g : U → w599270 → ℚ) :
    ∑ st : U → w599270, w (fun u => decide (st u = some false)) * ∏ u, g u (st u) =
      ∑ S : U → Bool, w S * ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false)) := by
  have hfac : ∀ (u : U) (v : Bool), cond v (g u (some false)) (∑ t, g u t - g u (some false)) =
      ∑ t, v777704 (v = decide (t = some false)) * g u t := fun u v => by
    rw [w010025, w010025]
    cases v
    · simp [← add_assoc]
    · simp
  simp only [hfac, ← w763400, prod_mul_distrib, w781523, ← funext_iff, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun st _ => ?_
  simp only [mul_left_comm (w _), w967944]

lemma w887071 {e : ℕ} (g : U → w599270 → ℚ) (hI : ∀ u, |∑ t, g u t| ≤ 1)
    (hE : ∀ u, |g u (some false)| ≤ 1 / 2 ^ e) :
    |∑ st : U → w599270, v777704 (σ < #{u | st u = some false}) * ∏ u, g u (st u)| ≤ 2 ^ (2 * card U) / 2 ^ (e * σ) := by
  have he : (1 : ℚ) / 2 ^ e ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ one_le_two)
  have hS := w283562 (fun S => v777704 (σ < #{u | S u = true})) g
  simp only [decide_eq_true_eq] at hS
  have w220495 : ∀ S : U → Bool, |v777704 (σ < #{u | S u = true}) *
      ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false))| ≤ 2 ^ card U * (1 / 2 ^ e) ^ σ := by
    intro S
    by_cases hσ : σ < #{u | S u = true}
    swap
    · rw [w689352 hσ, zero_mul, abs_zero]; positivity
    rw [w147641 hσ, one_mul, abs_prod]
    calc _ ≤ ∏ u, 2 * (if S u = true then (1 : ℚ) / 2 ^ e else 1) := by
          refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun u _ => ?_
          have h1 := hI u
          have h2 := hE u
          have h3 := abs_nonneg (g u (some false))
          cases S u
          · simp only [Bool.cond_false, Bool.false_eq_true, ite_false]
            linarith [abs_sub (∑ t, g u t) (g u (some false))]
          · simp only [Bool.cond_true, ite_true]
            linarith
      _ = 2 ^ card U * (1 / 2 ^ e) ^ #{u | S u = true} := by
          rw [prod_mul_distrib, prod_const, card_univ, ← prod_filter, prod_const]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) he hσ.le) (by positivity)
  rw [hS]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun S _ => w220495 S).trans_eq ?_)
  have hcard : card (U → Bool) = 2 ^ card U := by simp
  rw [card_univ, hcard, nsmul_eq_mul, two_mul, pow_add, pow_mul, one_div_pow]
  push_cast
  ring

lemma w167103 {b ζ : ℕ} (g : U → w599270 → ℚ) (hI : ∀ u, w160857 0 (∑ t, g u t))
    (hE : ∀ u, w160857 (-b) (g u (some false))) (w512847 : ∀ u, w160857 ζ (g u (some true))) (st : U → w599270)
    (hσ : σ < #{u | st u = some true}) : w160857 (ζ * σ - b * card U) (∏ u, g u (st u)) := by
  have hX : ∀ u, w160857 (-b) (g u none) := fun u => by
    have := w708416 (w747128 (hI u) (by omega)) (w311466 (w747128 (w512847 u) (by omega)) (hE u))
    rwa [w010025, add_sub_cancel_right] at this
  have hfac : ∀ u, w160857 ((if st u = some true then (ζ : ℤ) else 0) - b) (g u (st u)) := fun u => by
    rcases st u with _ | _ | _
    · simpa using hX u
    · simpa using hE u
    · exact w747128 (w512847 u) (by simp)
  refine w747128 (w242342 univ hfac) ?_
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_comm _ (b : ℤ),
    mul_comm _ (ζ : ℤ)]
  gcongr

lemma w798971 (n : Bool → ℕ) :
    (1 : ℚ) = v777704 (∀ b, n b ≤ σ) + v777704 (σ < n false) + v777704 (n false ≤ σ ∧ σ < n true) := by
  rw [Bool.forall_bool]
  simp only [← not_le]
  by_cases h : n false ≤ σ <;> by_cases h' : n true ≤ σ <;> simp [h, h', -not_le]

end
end w357961.v810778.w152346
