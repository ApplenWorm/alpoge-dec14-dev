module
public import P.M64584

@[expose] public section

namespace w387988.w875162.w683573

open Polynomial

private lemma w821506 {F : (Fin 2 → ℂ) → ℂ} {x : Fin 2 → ℂ}
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt F p x) (k : ℕ)
    (v : Fin 2 → ℂ) :
    iteratedDeriv k (fun t : ℂ => F (x + t • v)) 0 = k.factorial * p k (fun _ => v) := by
  set u : ℂ →L[ℂ] (Fin 2 → ℂ) := (1 : ℂ →L[ℂ] ℂ).smulRight v with hu
  have h0 : HasFPowerSeriesAt (fun y => F (x + y)) p (u 0) := by
    have h := hp.comp_sub (-x)
    simp only [sub_neg_eq_add, add_neg_cancel] at h
    have e : (fun y => F (x + y)) = fun z => F (z + x) := funext fun y => by rw [add_comm]
    rw [map_zero, e]
    exact h
  obtain ⟨r, hr⟩ := h0.compContinuousLinearMap
  have w990265 : ((fun y => F (x + y)) ∘ u) = fun t : ℂ => F (x + t • v) := by
    funext t
    simp [hu]
  have h1 := hr.factorial_smul 1 k
  rw [w990265] at h1
  rw [iteratedDeriv_eq_iteratedFDeriv, ← h1, FormalMultilinearSeries.compContinuousLinearMap_apply]
  simp only [hu, nsmul_eq_mul, mul_eq_mul_left_iff, Nat.cast_eq_zero]
  left
  congr 1
  funext i
  simp

private lemma w313552 {k : ℕ}
    (f : ContinuousMultilinearMap ℂ (fun _ : Fin k => Fin 2 → ℂ) ℂ) (u w : Fin 2 → ℂ) :
    ∃ P : ℂ[X], P.natDegree ≤ k ∧ ∀ z : ℂ, P.eval z = f (fun _ => u + z • w) := by
  refine ⟨∑ s : Finset (Fin k), C (f (s.piecewise (fun _ => u) (fun _ => w))) * X ^ sᶜ.card, ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun s _ => ?_
    refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    simpa using Finset.card_le_univ sᶜ
  · intro z
    have hsum : (fun _ : Fin k => u + z • w) = (fun _ => u) + (fun _ => z • w) := rfl
    rw [hsum, f.map_add_univ, eval_finsetSum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have w683248 : s.piecewise (fun _ : Fin k => u) (fun _ => z • w) =
        sᶜ.piecewise (fun i => z • s.piecewise (fun _ : Fin k => u) (fun _ => w) i)
          (s.piecewise (fun _ => u) (fun _ => w)) := by
      funext i
      by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi]
    rw [w683248, f.map_piecewise_smul, eval_mul, eval_C, eval_pow, eval_X, Finset.prod_const, smul_eq_mul,
      mul_comm]

theorem w327170 : w716615 := by
  intro F x k hF hdir v
  obtain ⟨p, hp⟩ := hF
  have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have w619250 : ∀ z : ℂ, (![1, 0] : Fin 2 → ℂ) + z • ![0, 1] = ![1, z] := by
    intro z
    ext i
    fin_cases i <;> simp
  have hA : ∀ z : ℂ, p k (fun _ => ![1, z]) = 0 := by
    obtain ⟨P, w795580, w000881⟩ := w313552 (p k) ![1, 0] ![0, 1]
    have hP : P = 0 := by
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
        (f := fun i : Fin (k + 1) => ((i : ℕ) : ℂ)) ?_ ?_ ?_
      · intro i j h
        have h' : ((i : ℕ) : ℂ) = ((j : ℕ) : ℂ) := h
        exact Fin.ext (by exact_mod_cast h')
      · intro i
        have h := hdir i (Nat.lt_succ_iff.mp i.2)
        rw [w821506 hp] at h
        rw [w000881, w619250]
        exact (mul_eq_zero.mp h).resolve_left hk
      · simpa using Nat.lt_succ_of_le w795580
    intro z
    rw [← w619250, ← w000881, hP, eval_zero]
  obtain ⟨Q, -, hQ⟩ := w313552 (p k) v ![1, 0]
  have w307765 : Q = 0 := by
    apply eq_zero_of_infinite_isRoot
    refine (Set.finite_singleton (-(v 0))).infinite_compl.mono fun z hz => ?_
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz
    have w713276 : v 0 + z ≠ 0 := fun h => hz (by linear_combination h)
    have w573381 : v + z • (![1, 0] : Fin 2 → ℂ) = (v 0 + z) • ![1, v 1 / (v 0 + z)] := by
      ext i
      fin_cases i
      · simp
      · simp
        field_simp
    show IsRoot Q z
    rw [IsRoot, hQ, w573381]
    rw [show (fun _ : Fin k => (v 0 + z) • (![1, v 1 / (v 0 + z)] : Fin 2 → ℂ)) =
        fun i => (fun _ => v 0 + z) i • (fun _ => (![1, v 1 / (v 0 + z)] : Fin 2 → ℂ)) i from rfl,
      ContinuousMultilinearMap.map_smul_univ, hA, smul_zero]
  have h := hQ 0
  simp only [zero_smul, add_zero] at h
  rw [w821506 hp, ← h, w307765, eval_zero, mul_zero]

end w387988.w875162.w683573
