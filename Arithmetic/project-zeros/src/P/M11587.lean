module

public import P.M72910
public import P.M61714
import P.M77803

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w495053
set_option linter.unusedSectionVars false
variable {V A : Type} {X : V → Type} [Fintype V] [DecidableEq V] [Fintype A] [∀ v, Fintype (X v)]
  {m ν : ℕ} {Y E : (∀ v, X v) → ℚ} (r : (V → Fin m) → A → ∀ v, Fin ν → X v)
  {θ : (V → Fin m) → A → ℚ}

variable (Y E θ) in
def pattern (c : (V → Fin (m + 1)) → Fin (ν + 1)) : (∀ s : v810589 V m, Fin ν → X s.1.2) → ℚ :=
  w982834 (Ξ := fun v => Fin ν → X v) r θ fun t => w395860 Y E ν (c t)

variable (Y E θ) in
def w817902 (k : ℝ) : (∀ s : v810589 V m, Fin ν → X s.1.2) → ℚ :=
  ∑ c : (V → Fin (m + 1)) → Fin (ν + 1), if k ≤ ∑ t, ((c t : ℕ) : ℝ) then pattern Y E r θ c else 0

private theorem w105560 {ι : Type} [Fintype ι] {f : ι → ℚ} {D : ℚ} (h : ∀ i, ∃ n : ℤ, f i = D * n) :
    ∃ n : ℤ, ∑ i, f i = D * n := by
  choose n hn using h
  exact ⟨∑ i, n i, by simp [hn, mul_sum]⟩

section integers
variable (hθ : ∀ q a, θ q a = 0 ∨ θ q a = 1)
include hθ

private theorem w252089 (hY : Integral Y) {N : ℕ} (hE : ∀ x, ∃ n : ℤ, E x = N * n)
    (c : (V → Fin (m + 1)) → Fin (ν + 1)) (x : ∀ s : v810589 V m, Fin ν → X s.1.2) :
    ∃ n : ℤ, pattern Y E r θ c x = N ^ (∑ t, (ν - (c t : ℕ))) * n :=
  w477492 r hθ (fun t => w776829 hY hE ν (c t)) x

theorem w531987 (hY : Integral Y) (hE : Integral E) (k : ℝ) : Integral (w817902 Y E r θ k) := by
  intro x
  rw [w817902, Finset.sum_apply]
  refine (w105560 (D := 1) fun c => ?_).imp fun n h => h.trans (one_mul _)
  split_ifs
  · obtain ⟨n, hn⟩ := w252089 r hθ hY (E := E) (N := 1) (fun x => by simpa using hE x) c x
    exact ⟨n, by simp [hn]⟩
  · exact ⟨0, by simp⟩

theorem w992783 (hY : Integral Y) {N : ℕ} (hE : ∀ x, ∃ n : ℤ, E x = N * n) {k : ℝ} {e : ℕ}
    (he : e + k ≤ ν * (m + 1) ^ Fintype.card V) (x : ∀ s : v810589 V m, Fin ν → X s.1.2) :
    ∃ n : ℤ, w982834 (Ξ := fun v => Fin ν → X v) r θ (fun _ => w857491 ν (Y + E)) x - w817902 Y E r θ k x =
      N ^ e * n := by
  rw [w699857, w275795, w817902, Finset.sum_apply, Finset.sum_apply, ← sum_sub_distrib]
  refine w105560 fun c => ?_
  split_ifs with hc
  · exact ⟨0, by simp [pattern]⟩
  · obtain ⟨n, hn⟩ := w252089 r hθ hY hE c x
    have : (e : ℝ) ≤ ∑ t, ((ν - (c t : ℕ) : ℕ) : ℝ) := by
      simp [Nat.cast_sub, Fin.is_le, sum_sub_distrib]
      linarith [not_le.mp hc]
    refine ⟨N ^ (∑ t, (ν - (c t : ℕ)) - e) * n, ?_⟩
    rw [Pi.zero_apply, sub_zero]
    refine hn.trans ?_
    push_cast
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (by exact_mod_cast this)]

theorem w717848 {M : ℝ} (hM : ∀ x, |(Y x : ℝ)| + |(E x : ℝ)| ≤ M) (w646646 : 0 ≤ M) (k : ℝ)
    (x : ∀ s : v810589 V m, Fin ν → X s.1.2) : |(w817902 Y E r θ k x : ℝ)| ≤
      (Fintype.card A : ℝ) ^ m ^ Fintype.card V * ((2 * M) ^ (m + 1) ^ Fintype.card V) ^ ν := by
  rw [w817902, Finset.sum_apply, Rat.cast_sum, pow_right_comm (2 * M), mul_pow]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _c : (V → Fin (m + 1)) → Fin (ν + 1), ∑ _z : (V → Fin m) → A,
        (M ^ ν) ^ (m + 1) ^ Fintype.card V := by
        refine sum_le_sum fun c _ => ?_
        split_ifs
        · refine (w671881 r hθ _ x).trans (sum_le_sum fun z _ => ?_)
          refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun t _ =>
            w679834 hM ν _ _).trans_eq ?_
          rw [prod_const, card_univ, Fintype.card_fun, Fintype.card_fin]
        · simp only [Pi.zero_apply, Rat.cast_zero, abs_zero]
          positivity
    _ ≤ _ := by
        simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rw [mul_left_comm, ← mul_pow (ν + 1 : ℝ)]
        gcongr
        exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self

end integers

theorem w699605 (F : Flat) (y : V → v297605) {β η : ℝ} (hη : 0 ≤ η)
    (hY : Y ≠ 0 → F.val (w156992 Y y) ≤ β - η) (hE : E ≠ 0 → F.val (w156992 E y) ≤ β) {k : ℝ}
    (h : w817902 Y E r θ k ≠ 0) :
    F.val (w156992 (w817902 Y E r θ k) fun s => w510113 y s.1) ≤
      ν * (m + 1) ^ Fintype.card V * (β + F.g y * Real.log 2) - k * η +
        (F.g fun s : v810589 V m => w510113 y s.1) *
          ((m + 1) ^ Fintype.card V * Real.log (ν + 1)) := by
  refine (F.v812981 _ _ (s := ν * (m + 1) ^ Fintype.card V * (β + F.g y * Real.log 2) - k * η)
    (fun c hc => ?_) h).trans_eq ?_
  · split_ifs at hc ⊢ with hk
    · refine (w040804 r θ y F hc).trans ((sum_le_sum fun t _ =>
        w696714 F.tov412880 y hY hE (w113555 r θ hc t)).trans ?_)
      rw [sum_sub_distrib, sum_const, card_univ, ← sum_mul, nsmul_eq_mul, Fintype.card_fun,
        Fintype.card_fin]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hk hη]
    · exact absurd rfl hc
  · simp [Real.log_pow]

end w357961.v174784.w495053
