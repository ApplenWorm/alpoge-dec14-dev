import Mathlib

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w803620.w449964
open MvPowerSeries Finsupp

variable {K : Type} [Field K] {q : ℕ}

def w813283 (s : MvPowerSeries (Fin q) K) (γ : Fin q →₀ ℕ) : Prop :=
  coeff γ s ≠ 0 ∧ ∀ γ', coeff γ' s ≠ 0 → toDegLex γ ≤ toDegLex γ'

theorem w496704 {s : MvPowerSeries (Fin q) K} (h : s ≠ 0) : ∃ γ, w813283 s γ := by
  have w713276 : ({g : DegLex (Fin q →₀ ℕ) | coeff (ofDegLex g) s ≠ 0}).Nonempty := by
    by_contra hh
    refine h (MvPowerSeries.ext fun d => ?_)
    by_contra hd
    exact hh ⟨toDegLex d, by simpa using hd⟩
  obtain ⟨g, hg, hm⟩ := WellFounded.has_min (wellFounded_lt (α := DegLex (Fin q →₀ ℕ))) _ w713276
  exact ⟨ofDegLex g, hg, fun γ' h' => not_lt.1 (hm (toDegLex γ') h')⟩

theorem w242273 {a b : Fin q →₀ ℕ} (h : toDegLex a ≤ toDegLex b) : a.degree ≤ b.degree := by
  rcases DegLex.le_iff.1 h with h | h
  · exact h.le
  · exact h.1.le

theorem w813283.order {s : MvPowerSeries (Fin q) K} {γ : Fin q →₀ ℕ} (h : w813283 s γ) : s.order = γ.degree := by
  refine le_antisymm (order_le h.1) (nat_le_order fun d hd => ?_)
  by_contra hh
  exact absurd (w242273 (h.2 d hh)) (not_le.2 hd)

theorem w447103 (a b : Fin q →₀ ℕ) : toDegLex (a + b) = toDegLex a + toDegLex b := rfl

theorem w813283.mul {s s' : MvPowerSeries (Fin q) K} {γ γ' : Fin q →₀ ℕ} (h : w813283 s γ) (h' : w813283 s' γ') : w813283 (s * s') (γ + γ') := by
  constructor
  · rw [coeff_mul, Finset.sum_eq_single (γ, γ')]
    · exact mul_ne_zero h.1 h'.1
    · rintro ⟨a, b⟩ hab w713276
      by_contra hh
      have ha := h.2 a (left_ne_zero_of_mul hh)
      have hb := h'.2 b (right_ne_zero_of_mul hh)
      have e : a + b = γ + γ' := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
      have e' : toDegLex a + toDegLex b = toDegLex γ + toDegLex γ' := by rw [← w447103, ← w447103, e]
      have e1 : toDegLex γ = toDegLex a := by
        refine le_antisymm ha (not_lt.1 fun l => ?_)
        exact absurd e' (add_lt_add_of_lt_of_le l hb).ne'
      have e2 : γ = a := toDegLex.injective e1
      subst e2
      exact w713276 (by rw [add_left_cancel e])
    · intro hh
      exact (hh (by simp)).elim
  · intro d hd
    rw [coeff_mul] at hd
    obtain ⟨⟨a, b⟩, hab, hh⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    have e : a + b = d := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
    rw [← e, w447103, w447103]
    exact add_le_add (h.2 a (left_ne_zero_of_mul hh)) (h'.2 b (right_ne_zero_of_mul hh))

theorem w881717 : w813283 (1 : MvPowerSeries (Fin q) K) 0 := by
  refine ⟨by simp, fun d hd => ?_⟩
  rw [coeff_one] at hd
  split_ifs at hd with h
  · rw [h]
  · exact absurd rfl hd

theorem w813283.w107538 [CharZero K] {s s' : MvPowerSeries (Fin q) K} {γ : Fin q →₀ ℕ} {i : Fin q} (h : w813283 s (γ + single i 1))
    (e : ∀ α, coeff α s' = (α i + 1) * coeff (α + single i 1) s) : w813283 s' γ := by
  constructor
  · rw [e]
    exact mul_ne_zero (Nat.cast_add_one_ne_zero _) h.1
  · intro d hd
    rw [e] at hd
    have := h.2 _ (right_ne_zero_of_mul hd)
    rw [w447103, w447103] at this
    exact le_of_add_le_add_right this

theorem v388482 {Γ : Set (Fin q →₀ ℕ)} (h : ∀ γ i, γ + single i 1 ∈ Γ → γ ∈ Γ) : IsLowerSet Γ := by
  have key : ∀ d γ : Fin q →₀ ℕ, γ + d ∈ Γ → γ ∈ Γ := by
    intro d
    induction d using Finsupp.induction_linear with
    | zero => intro γ hγ; simpa using hγ
    | add a b ha hb => intro γ hγ; exact ha _ (hb _ (by rwa [add_assoc]))
    | single i n =>
      induction n with
      | zero => intro γ hγ; simpa using hγ
      | succ n ih => intro γ hγ; exact ih _ (h _ i (by rwa [add_assoc, ← single_add]))
  intro a b hab ha
  obtain ⟨d, rfl⟩ := exists_add_of_le hab
  exact key d b ha

theorem wt (ω : Fin q → ℕ) (γ : Fin q →₀ ℕ) : weight ω γ = ∑ i, γ i * ω i := by
  rw [weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  rfl

theorem v201174 (γ : Fin q →₀ ℕ) : γ.degree = ∑ i, γ i := by
  rw [degree_eq_weight_one, wt]
  simp

theorem w356544 (γ : Fin q →₀ ℕ) : ∃ l : Fin q → ℕ, ∀ γ', toLex γ < toLex γ' → weight l γ < weight l γ' := by
  set N := γ.degree
  refine ⟨fun i => (q * N + 1) ^ (q - i), fun γ' h => ?_⟩
  obtain ⟨i, h1, h2⟩ := Finsupp.Lex.lt_iff.1 h
  simp only [ofLex_toLex] at h1 h2
  set M := q * N + 1
  set P := M ^ (q - i - 1)
  have hP : 0 < P := pow_pos (Nat.succ_pos _) _
  have hi : M ^ (q - i) = M * P := by
    rw [← pow_succ']
    congr 1
    omega
  have key : ∀ j : Fin q, γ j * M ^ (q - j) + (if j = i then M * P else 0) ≤ γ' j * M ^ (q - j) + N * P := by
    intro j
    rcases lt_trichotomy j i with l | l | l
    · rw [if_neg l.ne, h1 j l]
      omega
    · subst l
      rw [if_pos rfl, hi]
      have := Nat.mul_le_mul_right (M * P) (Nat.succ_le_of_lt h2)
      rw [Nat.succ_mul] at this
      omega
    · rw [if_neg l.ne']
      have a : γ j ≤ N := le_degree j γ
      have b : M ^ (q - j) ≤ P := Nat.pow_le_pow_right (Nat.succ_pos _) (by have : (i : ℕ) < j := l; omega)
      have := Nat.mul_le_mul a b
      omega
  have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => key j
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at this
  rw [wt, wt]
  have e : M * P = q * (N * P) + P := by simp only [M]; ring
  omega

theorem w791935 (γ : Fin q →₀ ℕ) : ∃ ω : Fin q → ℕ, (∀ i, 0 < ω i) ∧ ∀ γ', toDegLex γ < toDegLex γ' → weight ω γ < weight ω γ' := by
  obtain ⟨l, hl⟩ := w356544 γ
  set W := weight l γ + 1
  have e : ∀ d : Fin q →₀ ℕ, weight (fun i => W + l i) d = d.degree * W + weight l d := by
    intro d
    simp only [wt, v201174, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
  refine ⟨fun i => W + l i, fun i => Nat.add_pos_left (Nat.succ_pos _) _, fun γ' h => ?_⟩
  rw [e, e]
  rcases DegLex.lt_iff.1 h with h | h
  · simp only [ofDegLex_toDegLex] at h
    have := Nat.mul_le_mul_right W (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at this
    omega
  · simp only [ofDegLex_toDegLex] at h
    have := hl γ' h.2
    rw [h.1]
    omega

theorem w984732 {Γ : Set (Fin q →₀ ℕ)} {B N : ℕ} (hB : ∀ γ ∈ Γ, γ.degree ≤ B) (hN : N * (B + 1) ^ (q - 1) < Γ.ncard) (i : Fin q) :
    ∃ γ ∈ Γ, N ≤ γ i := by
  classical
  by_contra hh
  push Not at hh
  refine absurd hN (not_lt.2 ?_)
  let T : Finset (Fin q → ℕ) := Fintype.piFinset fun j => Finset.range (if j = i then N else B + 1)
  have c : T.card = N * (B + 1) ^ (q - 1) := by
    rw [Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [Finset.card_range, ite_true]
    rw [Finset.prod_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)]
    simp
  rw [← c, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun γ => (γ : Fin q → ℕ)) (fun γ hγ => ?_) (fun a _ b _ e => DFunLike.coe_injective e) T.finite_toSet
  refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun j => Finset.mem_range.2 ?_)
  split_ifs with e
  · rw [e]; exact hh γ hγ
  · exact Nat.lt_succ_of_le ((le_degree j γ).trans (hB γ hγ))

end w803620.w449964
