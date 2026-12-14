import P.M85888
import P.M11848

noncomputable section
namespace w439130.F
open NumberField Module w439130.v896959
open w357961.w560388.w574028 (ex)

section w071471
variable {F : Type} [Field F] [NumberField F]

theorem w260594 (x : 𝓞 F) : w370835 x = Real.log (Ideal.absNorm (Ideal.span {x}) : ℝ) := by
  unfold w370835
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]

theorem w758090 {ι : Type} [Fintype ι] (u : ι → 𝓞 F) (k : ι → ℕ) :
    Ideal.absNorm (Ideal.span {∏ j, u j ^ k j}) = ∏ j, Ideal.absNorm (Ideal.span {u j}) ^ k j := by
  rw [← Ideal.prod_span_singleton, map_prod]
  simp only [← Ideal.span_singleton_pow, map_pow]

theorem w212190 {ι : Type} [Fintype ι] (u : ι → 𝓞 F) (k : ι → ℕ) (hu : ∀ j, u j ≠ 0) :
    w370835 (∏ j, u j ^ k j) = ∑ j, (k j : ℝ) * w370835 (u j) := by
  have hn : ∀ j, (Ideal.absNorm (Ideal.span {u j}) : ℝ) ≠ 0 := fun j => by
    rw [Nat.cast_ne_zero, ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hu j
  rw [w260594, w758090]
  push_cast
  rw [Real.log_prod (fun j _ => pow_ne_zero _ (hn j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.log_pow, w260594]

theorem w000796 (n : ℕ) : (∑ i ∈ Finset.range n, (i + 1)) * 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, add_mul, ih]; ring

theorem w326891 {r : ℕ} (hr : 2 ≤ r) : ∑ j, ex r j ≤ r ^ 4 := by
  rw [Fin.sum_univ_succ]
  have h0 : ex r 0 = r := by simp [ex]
  have h1 : ∀ i : Fin (r ^ 2), ex r i.succ = (i : ℕ) + 1 := fun i => by
    simp [ex, Fin.succ_ne_zero]
  simp only [h0, h1]
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) (r ^ 2)]
  have h2 := w000796 (r ^ 2)
  have h3 : 4 ≤ r ^ 2 := by nlinarith
  have h4 : r ^ 4 = r ^ 2 * r ^ 2 := by ring
  have h5 : 4 * r ^ 2 ≤ r ^ 4 := by rw [h4]; exact Nat.mul_le_mul_right _ h3
  have w911673 : 2 * r ≤ r ^ 2 := by nlinarith
  nlinarith

theorem w593080 (hL : w287648) : w168457 (1 : 𝓞 F) ≤ 0 := by
  have h := ((hL F 0 0).2.2.2.2.2.2.2 1).1
  rw [Int.cast_one] at h
  rw [h]; simp [v023688]

theorem w788719 (hL : w287648) (x : 𝓞 F) (k : ℕ) : w168457 (x ^ k) ≤ k * w168457 x := by
  induction k with
  | zero => simpa using w593080 hL
  | succ k ih => rw [pow_succ]; push_cast; linarith [(hL F (x ^ k) x).1]

theorem w729565 (hL : w287648) {ι : Type} (s : Finset ι) (u : ι → 𝓞 F) (k : ι → ℕ) :
    w168457 (∏ j ∈ s, u j ^ k j) ≤ ∑ j ∈ s, (k j : ℝ) * w168457 (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w593080 hL
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [(hL F (u a ^ k a) (∏ j ∈ s, u j ^ k j)).1, w788719 hL (u a) (k a)]

end w071471

end w439130.F
