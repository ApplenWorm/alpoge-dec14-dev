module
public import P.M48537

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

variable {F : Type} [Field F]

theorem w080180 (f : F → ℝ) (β : F) :
    ⨆ i : Fin (1 + 1), f ((Fin.cons 1 ![β] : Fin (1 + 1) → F) i) = max (f 1) (f β) := by
  have hb : BddAbove (Set.range fun i : Fin (1 + 1) => f ((Fin.cons 1 ![β] : Fin (1 + 1) → F) i)) :=
    (Set.finite_range _).bddAbove
  apply le_antisymm
  · refine ciSup_le fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      simp
  · refine max_le ?_ ?_
    · simpa using le_ciSup hb 0
    · simpa using le_ciSup hb 1

theorem w279331 {a : ℝ} (ha : 0 ≤ a) {m : ℕ} (hm : m ≠ 0) :
    a ^ m ≤ max 1 a ^ m * a := by
  rcases le_total a 1 with h | h
  · rw [max_eq_left h, one_pow, one_mul]
    exact pow_le_of_le_one ha h hm
  · rw [max_eq_right h]
    exact le_mul_of_one_le_right (pow_nonneg ha m) h

theorem w777965 : w658551 := by
  classical
  intro F _ _ σ β hβ
  set x : Fin (1 + 1) → F := Fin.cons 1 ![β]
  set w₀ : InfinitePlace F := InfinitePlace.mk σ
  have ha : w₀ β = ‖σ β‖ := InfinitePlace.apply σ β
  have w926984 : ∀ w : InfinitePlace F, w467041 w x = max 1 (w β) := fun w => by
    have h := w080180 (fun y => w y) β
    rw [show w 1 = 1 by simp] at h
    exact h
  have w674138 : ∀ v : FinitePlace F, w369295 v x = max 1 (v β) := fun v => by
    have h := w080180 (fun y => v y) β
    rw [show v 1 = 1 by simp] at h
    exact h
  have hfin : ∏ᶠ v : FinitePlace F, v β ≤ ∏ᶠ v : FinitePlace F, w369295 v x := by
    simp_rw [w674138]
    refine finprod_le_finprod₀ (FinitePlace.hasFiniteMulSupport hβ) (fun v => by positivity) ?_
      (fun v => le_max_right _ _)
    refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport hβ) fun v w573381 => ?_
    simp only [Function.mem_mulSupport] at w573381 ⊢
    intro h
    exact w573381 (by rw [h, max_self])
  have hinf : ∏ w : InfinitePlace F, w β ^ w.mult ≤
      (∏ w : InfinitePlace F, w467041 w x ^ w.mult) * ‖σ β‖ := by
    simp_rw [w926984]
    rw [← Finset.mul_prod_erase Finset.univ (fun w : InfinitePlace F => w β ^ w.mult)
        (Finset.mem_univ w₀),
      ← Finset.mul_prod_erase Finset.univ (fun w : InfinitePlace F => max 1 (w β) ^ w.mult)
        (Finset.mem_univ w₀)]
    have h1 : w₀ β ^ w₀.mult ≤ max 1 (w₀ β) ^ w₀.mult * ‖σ β‖ := by
      rw [← ha]
      exact w279331 (by positivity) InfinitePlace.mult_ne_zero
    have h2 : ∏ w ∈ Finset.univ.erase w₀, w β ^ w.mult ≤
        ∏ w ∈ Finset.univ.erase w₀, max 1 (w β) ^ w.mult :=
      Finset.prod_le_prod₀ (fun w _ => by positivity)
        (fun w _ => pow_le_pow_left₀ (by positivity) (le_max_right _ _) _)
    calc w₀ β ^ w₀.mult * ∏ w ∈ Finset.univ.erase w₀, w β ^ w.mult
        ≤ (max 1 (w₀ β) ^ w₀.mult * ‖σ β‖) * ∏ w ∈ Finset.univ.erase w₀, max 1 (w β) ^ w.mult :=
          mul_le_mul h1 h2 (Finset.prod_nonneg fun w _ => by positivity) (by positivity)
      _ = max 1 (w₀ β) ^ w₀.mult * (∏ w ∈ Finset.univ.erase w₀, max 1 (w β) ^ w.mult) *
            ‖σ β‖ := by ring
  have key : 1 ≤ w126728 x * ‖σ β‖ := by
    rw [← prod_abs_eq_one hβ]
    have hB : 0 ≤ ∏ᶠ v : FinitePlace F, v β := finprod_nonneg fun v => by positivity
    have hA' : 0 ≤ (∏ w : InfinitePlace F, w467041 w x ^ w.mult) * ‖σ β‖ := by
      simp_rw [w926984]; positivity
    calc (∏ w : InfinitePlace F, w β ^ w.mult) * ∏ᶠ v : FinitePlace F, v β
        ≤ ((∏ w : InfinitePlace F, w467041 w x ^ w.mult) * ‖σ β‖) * ∏ᶠ v : FinitePlace F, w369295 v x :=
          mul_le_mul hinf hfin hB hA'
      _ = w126728 x * ‖σ β‖ := by rw [w126728]; ring
  have hR : 0 < w126728 x := by
    by_contra h
    push_neg at h
    nlinarith [norm_nonneg (σ β)]
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hh : (Module.finrank ℚ F : ℝ) * w819823 ![β] = Real.log (w126728 x) := by
    rw [w819823, v818239]
    field_simp
    rfl
  rw [hh, Real.exp_neg, Real.exp_log hR]
  exact (inv_le_iff_one_le_mul₀' hR).mpr key

end w439130.v447140.v804606
