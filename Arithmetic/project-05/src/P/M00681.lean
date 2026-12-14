module
public import P.M28414

@[expose] public section

noncomputable section
namespace w439130.w859866
open Polynomial

namespace w152898

open scoped Classical

theorem w238010 (f : ℤ[X]) (k Y X : ℕ) :
    ∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * w838816 f (d ^ k) X =
      ∑ m ∈ Finset.Icc 1 X, ∑ d ∈ Finset.Icc 1 Y with ((d : ℕ) : ℤ) ^ k ∣ f.eval ((m : ℕ) : ℤ),
        (ArithmeticFunction.moebius d : ℝ) := by
  simp only [w838816, Finset.card_filter, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter, Nat.cast_pow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> simp

theorem w039152 (f : ℤ[X]) (k X : ℕ) :
    (w341782 f k X : ℝ) =
      ∑ m ∈ Finset.Icc 1 X, (if w687730 k (f.eval ((m : ℕ) : ℤ)) then 1 else 0 : ℝ) := by
  rw [w341782, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun m _ => by split_ifs <;> simp

theorem w992665 (S : Finset ℕ) :
    |∑ d ∈ S, (ArithmeticFunction.moebius d : ℝ)| ≤ (S.filter Squarefree).card := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  split_ifs with hd
  · exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hd]

theorem w266969 (k Y : ℕ) (n : ℤ) :
    |∑ d ∈ Finset.Icc 1 Y with ((d : ℕ) : ℤ) ^ k ∣ n, (ArithmeticFunction.moebius d : ℝ)| ≤ Y := by
  refine (w992665 _).trans ?_
  have h : ((Finset.Icc 1 Y).filter (fun d : ℕ => ((d : ℕ) : ℤ) ^ k ∣ n)).filter Squarefree ⊆ Finset.Icc 1 Y :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have := Finset.card_le_card h
  simp only [Nat.card_Icc, add_tsub_cancel_right] at this
  exact_mod_cast this

theorem w157998 (hM : w940561) (hS : w342585) (k Y : ℕ) (hk : 1 ≤ k) (n : ℤ) :
    |(if w687730 k n then 1 else 0 : ℝ) -
        ∑ d ∈ Finset.Icc 1 Y with ((d : ℕ) : ℤ) ^ k ∣ n, (ArithmeticFunction.moebius d : ℝ)| ≤
      (if n = 0 then (Y : ℝ) else 0) +
        if n ≠ 0 ∧ ∃ d : ℕ, Y < d ∧ Squarefree d ∧ (d : ℤ) ^ k ∣ n then (2 : ℝ) ^ n.natAbs.primeFactors.card
        else 0 := by
  by_cases hn : n = 0
  · subst hn
    have hP : ¬ w687730 k 0 := fun h => h.1 rfl
    simpa [hP] using w266969 k Y 0
  set B := max Y n.natAbs with hB
  set P : ℕ → Prop := fun d => ((d : ℕ) : ℤ) ^ k ∣ n with w799076
  have w491845 := hM k n B hk hn (le_max_right _ _)
  have w938137 : (if w687730 k n then 1 else 0 : ℝ) =
      ∑ d ∈ Finset.Icc 1 B with P d, (ArithmeticFunction.moebius d : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) w491845
    simp only [Int.cast_sum] at this
    calc (if w687730 k n then 1 else 0 : ℝ) = ((if w687730 k n then 1 else 0 : ℤ) : ℝ) := by
          split_ifs <;> simp
      _ = _ := this.symm
  have hsplit := Finset.sum_filter_add_sum_filter_not ((Finset.Icc 1 B).filter P) (fun d => d ≤ Y)
    (fun d => (ArithmeticFunction.moebius d : ℝ))
  have w800715 : ((Finset.Icc 1 B).filter P).filter (fun d => d ≤ Y) = (Finset.Icc 1 Y).filter P := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨h1, -⟩, hp⟩, hY⟩
      exact ⟨⟨h1, hY⟩, hp⟩
    · rintro ⟨⟨h1, hY⟩, hp⟩
      exact ⟨⟨⟨h1, hY.trans (le_max_left _ _)⟩, hp⟩, hY⟩
  rw [w800715] at hsplit
  set T := ((Finset.Icc 1 B).filter P).filter (fun d => ¬ d ≤ Y) with hT
  have hdiff : (if w687730 k n then 1 else 0 : ℝ) -
      ∑ d ∈ Finset.Icc 1 Y with P d, (ArithmeticFunction.moebius d : ℝ) =
      ∑ d ∈ T, (ArithmeticFunction.moebius d : ℝ) := by
    rw [w938137, ← hsplit]
    ring
  simp only [w799076] at hdiff
  rw [hdiff]
  simp only [hn, ite_false, zero_add, ne_eq, not_false_eq_true, true_and]
  have w467158 : ∀ d ∈ T, Y < d ∧ ((d : ℕ) : ℤ) ^ k ∣ n ∧ d ∈ Finset.Icc 1 B := by
    intro d hd
    simp only [hT, Finset.mem_filter, not_le] at hd
    exact ⟨hd.2, hd.1.2, hd.1.1⟩
  by_cases hex : ∃ d : ℕ, Y < d ∧ Squarefree d ∧ (d : ℤ) ^ k ∣ n
  · simp only [hex, ite_true]
    refine (w992665 T).trans ?_
    have hsub : T.filter Squarefree ⊆
        {d ∈ Finset.Icc 1 B | Squarefree d ∧ ((d : ℕ) : ℤ) ^ k ∣ n} := by
      intro d hd
      rw [Finset.mem_filter] at hd ⊢
      obtain ⟨-, w157548, hmem⟩ := w467158 d hd.1
      exact ⟨hmem, hd.2, w157548⟩
    have h1 := (Finset.card_le_card hsub).trans (hS k n B hk hn)
    exact_mod_cast h1
  · simp only [hex, ite_false]
    have w579418 : ∑ d ∈ T, (ArithmeticFunction.moebius d : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      obtain ⟨hY, w157548, -⟩ := w467158 d hd
      have hsq : ¬ Squarefree d := fun hsq => hex ⟨d, hY, hsq, w157548⟩
      simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    simp [w579418]

theorem w529061 (f : ℤ[X]) (hf : f ≠ 0) (X : ℕ) :
    ({m ∈ Finset.Icc 1 X | f.eval ((m : ℕ) : ℤ) = 0}.card) ≤ f.natDegree := by
  refine le_trans ?_ ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' f))
  refine Finset.card_le_card_of_injOn (fun m : ℕ => (m : ℤ)) ?_ ?_
  · intro m hm
    obtain ⟨-, hm⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hm)
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    exact (Polynomial.mem_roots hf).2 hm
  · intro a _ b _ h
    exact Nat.cast_injective h

end w152898

open w152898 in
theorem w872768 (hM : w940561) (hS : w342585) : w152898 := by
  classical
  intro f k Y X hk hf
  rw [w039152, w238010, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun m _ => w157998 hM hS k Y hk (f.eval ((m : ℕ) : ℤ))).trans ?_
  rw [Finset.sum_add_distrib]
  gcongr
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    gcongr
    exact_mod_cast w529061 f hf X
  · rw [Finset.sum_filter]

end w439130.w859866
