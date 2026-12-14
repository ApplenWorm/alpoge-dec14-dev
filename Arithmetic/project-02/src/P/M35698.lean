import Mathlib.NumberTheory.Height.Basic
import Mathlib.NumberTheory.Height.MvPolynomial
import Mathlib.RingTheory.MvPolynomial.Basic

namespace w439130.w733592.w753478

open Height

variable {F : Type*} [Field F] [AdmissibleAbsValues F]

theorem w243799 {ι : Type*} [Fintype ι] (y : ι → F) :
    logHeight y ≤ ∑ i, logHeight₁ (y i) := by
  classical
  have hx : ∀ a, (![y a, 1] : Fin 2 → F) ≠ 0 := fun a h => by simpa using congrFun h 1
  have key := logHeight_fun_prod_eq (x := fun a : ι => (![y a, 1] : Fin 2 → F)) hx
  have hcomp : (fun I : ι → Fin 2 => ∏ a, (![y a, 1] : Fin 2 → F) (I a)) ∘
      (fun j a => if a = j then (0 : Fin 2) else 1) = y := by
    funext j
    simp only [Function.comp]
    rw [Finset.prod_eq_single j]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  have hle := logHeight_comp_le (fun j a => if a = j then (0 : Fin 2) else 1)
    (fun I : ι → Fin 2 => ∏ a, (![y a, 1] : Fin 2 → F) (I a))
  rw [hcomp, key] at hle
  simpa [logHeight₁_eq_logHeight] using hle

theorem w556068 (n : ℕ) : logHeight₁ (n : F) ≤ totalWeight F * Real.log n := by
  simpa using logHeight₁_sum_le (K := F) (Finset.range n) (fun _ => (1 : F))

theorem w160270 (n : ℤ) : logHeight₁ (n : F) ≤ totalWeight F * Real.log n.natAbs := by
  cases n with
  | ofNat m => simpa using w556068 (F := F) m
  | negSucc m =>
    rw [Int.cast_negSucc, logHeight₁_neg]
    simpa using w556068 (F := F) (m + 1)

theorem w191579 (q : ℚ) :
    logHeight₁ (q : F) ≤ totalWeight F * (Real.log q.num.natAbs + Real.log q.den) := by
  rw [Rat.cast_def, div_eq_mul_inv]
  calc logHeight₁ ((q.num : F) * (q.den : F)⁻¹) ≤ logHeight₁ (q.num : F) + logHeight₁ ((q.den : F)⁻¹) :=
        logHeight₁_mul_le _ _
    _ = logHeight₁ (q.num : F) + logHeight₁ (q.den : F) := by rw [logHeight₁_inv]
    _ ≤ totalWeight F * Real.log q.num.natAbs + totalWeight F * Real.log q.den :=
        add_le_add (w160270 _) (w556068 _)
    _ = _ := by ring


theorem w229297 (x : F) (E : ℕ) :
    logHeight (fun j : Fin (E + 1) => x ^ (j : ℕ)) ≤ E * logHeight₁ x := by
  induction E with
  | zero => simp [logHeight_eq_zero_of_subsingleton]
  | succ E ih =>
    have h1 : (fun j : Fin (E + 1) => x ^ (j : ℕ)) ≠ 0 := fun h => by simpa using congrFun h 0
    have h2 : (![1, x] : Fin 2 → F) ≠ 0 := fun h => by simpa using congrFun h 0
    have key := logHeight_fun_mul_eq h1 h2
    let f : Fin (E + 1 + 1) → Fin (E + 1) × Fin 2 := fun j =>
      if h : (j : ℕ) ≤ E then (⟨j, by omega⟩, 0) else (Fin.last E, 1)
    have hcomp : (fun a : Fin (E + 1) × Fin 2 => x ^ (a.1 : ℕ) * (![1, x] : Fin 2 → F) a.2) ∘ f =
        fun j : Fin (E + 1 + 1) => x ^ (j : ℕ) := by
      funext j
      simp only [Function.comp, f]
      split_ifs with h
      · simp
      · have : (j : ℕ) = E + 1 := by omega
        simp [this, pow_succ]
    have hle := logHeight_comp_le f (fun a : Fin (E + 1) × Fin 2 => x ^ (a.1 : ℕ) * (![1, x] : Fin 2 → F) a.2)
    rw [hcomp, key, logHeight_swap, ← logHeight₁_eq_logHeight] at hle
    push_cast
    linarith

theorem w043190 {N : ℕ} (c : Fin (N + 2) → F) (x : F) (hc : c (Fin.last _) ≠ 0)
    (hx : ∑ j, c j * x ^ (j : ℕ) = 0) :
    logHeight₁ x ≤ totalWeight F * Real.log (N + 1) + logHeight c := by
  classical
  let u : Fin (N + 1) → F := fun j => x ^ (j : ℕ)
  let idx : Fin (N + 2) × Fin (N + 1) → Fin (N + 2) ⊕ Unit := fun a =>
    if a.1 = Fin.last _ then Sum.inl a.2.castSucc else if (a.1 : ℕ) = a.2 then Sum.inl (Fin.last _) else Sum.inr ()
  let A : Fin (N + 2) × Fin (N + 1) → F := Sum.elim c (0 : Unit → F) ∘ idx
  let w : Fin (N + 2) → F := fun k => if k = Fin.last _ then -x ^ (N + 1) else x ^ (k : ℕ)
  have hsum : (fun k => ∑ j, A (k, j) * u j) = c (Fin.last _) • w := by
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, w, A, idx, Function.comp, u]
    by_cases hk : k = Fin.last _
    · subst hk
      simp only [ite_true]
      rw [Fin.sum_univ_castSucc] at hx
      simp only [Fin.val_castSucc, Fin.val_last] at hx
      simp only [Sum.elim_inl]
      rw [mul_neg, eq_neg_iff_add_eq_zero]
      simpa using hx
    · simp only [hk, ite_false]
      have hk' : (k : ℕ) < N + 1 := by
        have := k.isLt
        have : (k : ℕ) ≠ N + 1 := fun h => hk (Fin.ext (by simpa using h))
        omega
      rw [Finset.sum_eq_single ⟨k, hk'⟩]
      · simp
      · intro b _ hb
        have : (k : ℕ) ≠ b := fun h => hb (Fin.ext (by simpa using h.symm))
        simp [this]
      · simp
  have w745081 := logHeight_linearMap_apply_le A u
  rw [hsum, logHeight_smul_eq_logHeight _ hc] at w745081
  have hA : logHeight A ≤ logHeight c := by
    have := logHeight_comp_le idx (Sum.elim c (0 : Unit → F))
    rwa [logHeight_sumElim_zero_eq] at this
  have hu : logHeight u ≤ N * logHeight₁ x := w229297 x N
  have hw : logHeight₁ (x ^ (N + 1)) ≤ logHeight w := by
    have h0 : (0 : Fin (N + 2)) ≠ Fin.last _ := by
      intro h
      have := congrArg Fin.val h
      simp at this
    have hcomp : w ∘ ![Fin.last _, 0] = ![-x ^ (N + 1), 1] := by
      funext i
      fin_cases i
      · simp [w]
      · simp [w, h0]
    have := logHeight_comp_le ![Fin.last (N + 1), 0] w
    rw [hcomp, ← logHeight₁_eq_logHeight, logHeight₁_neg] at this
    exact this
  rw [logHeight₁_pow] at hw
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at w745081
  push_cast at hw w745081
  nlinarith [zero_le_logHeight₁ x]

theorem w902832 {σ : Type} [Fintype σ] (R : MvPolynomial σ ℚ) :
    ∃ A E : ℝ, 0 ≤ E ∧ ∀ (F : Type) [Field F] [CharZero F] [AdmissibleAbsValues F] (y : σ → F),
      logHeight₁ (MvPolynomial.aeval y R) ≤ totalWeight F * A + E * ∑ i, logHeight₁ (y i) := by
  refine ⟨Real.log R.support.card + ∑ s ∈ R.support, (Real.log (R.coeff s).num.natAbs + Real.log (R.coeff s).den),
    ∑ s ∈ R.support, ∑ i, (s i : ℝ),
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _, fun F _ _ _ y => ?_⟩
  set S := ∑ i, logHeight₁ (y i)
  have hS : ∀ i, logHeight₁ (y i) ≤ S := fun i =>
    Finset.single_le_sum (f := fun i => logHeight₁ (y i)) (fun j _ => zero_le_logHeight₁ _) (Finset.mem_univ i)
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine (logHeight₁_sum_le _ _).trans ?_
  have w220495 : ∀ s ∈ R.support, logHeight₁ (algebraMap ℚ F (R.coeff s) * ∏ i, y i ^ s i) ≤
      totalWeight F * (Real.log (R.coeff s).num.natAbs + Real.log (R.coeff s).den) + (∑ i, (s i : ℝ)) * S := by
    intro s _
    refine (logHeight₁_mul_le _ _).trans (add_le_add ?_ ?_)
    · rw [eq_ratCast]
      exact w191579 _
    · refine (logHeight₁_prod_le _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [logHeight₁_pow]
      exact mul_le_mul_of_nonneg_left (hS i) (by positivity)
  refine (add_le_add le_rfl (Finset.sum_le_sum w220495)).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

end w439130.w733592.w753478
