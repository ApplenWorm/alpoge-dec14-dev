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
  · exact ⟨1, by simp [w147641 hp]⟩
  · exact ⟨0, by simp [w689352 hp]⟩

lemma w156430 {s : Finset ι} {f : ι → ℚ} (h : ∀ j ∈ s, w160857 k (f j)) : w160857 k (∑ j ∈ s, f j) :=
  sum_induction f (w160857 k) (fun _ _ => w311466) w760507 h

lemma w242342 (s : Finset ι) {k : ι → ℤ} {f : ι → ℚ} (h : ∀ j, w160857 (k j) (f j)) :
    w160857 (∑ j ∈ s, k j) (∏ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert j s hj ih => rw [prod_insert hj, sum_insert hj]; exact w536505 (h j) ih
end

private lemma w328476 : ev 1 = 1 := by exact_mod_cast w908509 1

private lemma w558381 : ev 0 = 0 := by exact_mod_cast w908509 0

lemma w154589 (p : Prop) : ev (v777704 p) = v777704 p := by
  by_cases hp : p
  · rw [w147641 hp, w147641 hp, w328476]
  · rw [w689352 hp, w689352 hp, w558381]

lemma w336985 {ι : Type} (s : Finset ι) (f : ι → w654877) : ev (∏ j ∈ s, f j) = ∏ j ∈ s, ev (f j) := by
  induction s using Finset.induction_on with
  | empty => simp [w328476]
  | insert j s hj ih => rw [prod_insert hj, prod_insert hj, w254328, ih]

variable {U : Type} [Fintype U] {σ : ℕ}

lemma w010025 {K : Type} [AddCommMonoid K] (f : w599270 → K) :
    ∑ t, f t = f none + (f (some true) + f (some false)) := by
  rw [Fintype.sum_option, Fintype.sum_bool]

lemma w283562 (w : (U → Bool) → ℚ) (g : U → w599270 → ℚ) :
    ∑ st : U → w599270, w (fun u => decide (st u = some false)) * ∏ u, g u (st u) =
      ∑ S : U → Bool, w S * ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false)) := by
  have key : ∀ S : U → Bool, ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false)) =
      ∑ st : U → w599270, v777704 (S = fun u => decide (st u = some false)) * ∏ u, g u (st u) := by
    intro S
    have hf : ∀ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false)) =
        ∑ t, v777704 (S u = decide (t = some false)) * g u t := by
      intro u
      rw [w010025, w010025 (fun t => v777704 (S u = decide (t = some false)) * g u t)]
      cases S u <;> simp; ring
    simp_rw [hf]
    rw [← w763400]
    refine sum_congr rfl fun st _ => ?_
    rw [prod_mul_distrib, w781523]
    congr 1
    exact w279204 funext_iff.symm
  symm
  simp_rw [key, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun st _ => ?_
  simp_rw [mul_left_comm (w _)]
  exact w967944 _ (fun S => w S * ∏ u, g u (st u))

lemma w887071 {e : ℕ} (g : U → w599270 → ℚ) (hI : ∀ u, |∑ t, g u t| ≤ 1)
    (hE : ∀ u, |g u (some false)| ≤ 1 / 2 ^ e) :
    |∑ st : U → w599270, v777704 (σ < #{u | st u = some false}) * ∏ u, g u (st u)| ≤ 2 ^ (2 * card U) / 2 ^ (e * σ) := by
  have hw := w283562 (fun S : U → Bool => (v777704 (σ < #{u | S u = true}) : ℚ)) g
  simp only [decide_eq_true_eq] at hw
  rw [hw]
  set ε : ℚ := 1 / 2 ^ e with hε
  have hε0 : 0 ≤ ε := by positivity
  have w316566 : ε ≤ 1 := by rw [hε]; exact div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)
  have hfac : ∀ (S : U → Bool) u,
      |cond (S u) (g u (some false)) (∑ t, g u t - g u (some false))| ≤ 2 * cond (S u) ε 1 := by
    intro S u
    cases S u
    · simp only [cond_false, mul_one]
      linarith [abs_sub (∑ t, g u t) (g u (some false)), hI u, hE u]
    · simp only [cond_true]
      linarith [hE u]
  have w220495 : ∀ S : U → Bool,
      |(v777704 (σ < #{u | S u = true}) : ℚ) * ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false))|
        ≤ 2 ^ card U * ε ^ σ := by
    intro S
    by_cases h : σ < #{u | S u = true}
    · rw [w147641 h, one_mul, abs_prod]
      calc ∏ u, |cond (S u) (g u (some false)) (∑ t, g u t - g u (some false))|
          ≤ ∏ u, 2 * cond (S u) ε 1 := by gcongr with u; exact hfac S u
        _ = 2 ^ card U * ε ^ #{u | S u = true} := by
          rw [prod_mul_distrib, prod_const, card_univ]
          congr 1
          simp [cond_eq_ite, prod_ite, prod_const]
        _ ≤ 2 ^ card U * ε ^ σ :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε0 w316566 h.le) (by positivity)
    · rw [w689352 h, zero_mul, abs_zero]
      positivity
  calc _ ≤ ∑ S : U → Bool,
        |(v777704 (σ < #{u | S u = true}) : ℚ) * ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false))| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S : U → Bool, 2 ^ card U * ε ^ σ := sum_le_sum fun S _ => w220495 S
    _ = 2 ^ (2 * card U) / 2 ^ (e * σ) := by
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, hε,
        show 2 * card U = card U + card U by ring, pow_add, pow_mul]
      push_cast
      ring

lemma w167103 {b ζ : ℕ} (g : U → w599270 → ℚ) (hI : ∀ u, w160857 0 (∑ t, g u t))
    (hE : ∀ u, w160857 (-b) (g u (some false))) (w512847 : ∀ u, w160857 ζ (g u (some true))) (st : U → w599270)
    (hσ : σ < #{u | st u = some true}) : w160857 (ζ * σ - b * card U) (∏ u, g u (st u)) := by
  have hk : ∀ u, w160857 ((if st u = some true then (ζ : ℤ) else 0) - b) (g u (st u)) := by
    intro u
    have hZ' : w160857 (-b) (g u (some true)) := w747128 (w512847 u) (by omega)
    have hI' : w160857 (-b) (∑ t, g u t) := w747128 (hI u) (by omega)
    match h : st u with
    | none =>
      rw [if_neg (by simp), zero_sub]
      have hn : g u none = ∑ t, g u t - (g u (some true) + g u (some false)) := by
        rw [w010025]; ring
      rw [hn]
      exact w708416 hI' (w311466 hZ' (hE u))
    | some false =>
      rw [if_neg (by simp), zero_sub]
      exact hE u
    | some true =>
      rw [if_pos rfl]
      exact w747128 (w512847 u) (by omega)
  refine w747128 (w242342 univ hk) ?_
  rw [sum_sub_distrib, sum_const, card_univ, ← sum_filter, sum_const]
  have : (σ : ℤ) ≤ #{u | st u = some true} := by exact_mod_cast hσ.le
  simp only [nsmul_eq_mul]
  nlinarith

lemma w798971 (n : Bool → ℕ) :
    (1 : ℚ) = v777704 (∀ b, n b ≤ σ) + v777704 (σ < n false) + v777704 (n false ≤ σ ∧ σ < n true) := by
  rw [Bool.forall_bool]
  unfold v777704
  split_ifs <;> first | (exfalso; omega) | norm_num

end
end w357961.v810778.w152346
