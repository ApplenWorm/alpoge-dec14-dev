import P.M96061

noncomputable section

open NumberField Module

namespace w439130.w733592.w726078

variable {F : Type} [Field F] [NumberField F]

private lemma w876016 {ι : Type} [Finite ι] {x : ι → F}
    (hx : x ≠ 0) : (fun w : FinitePlace F ↦ ⨆ i, w (x i)).HasFiniteMulSupport := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have : Nonempty {j // x j ≠ 0} := ⟨⟨i₀, hi₀⟩⟩
  have key : (fun w : FinitePlace F ↦ ⨆ i, w (x i)) =
      fun w ↦ ⨆ j : {j // x j ≠ 0}, w (x j) := by
    funext w
    have : Nonempty ι := ⟨i₀⟩
    refine le_antisymm (ciSup_le fun j ↦ ?_)
      (ciSup_le fun j ↦ Finite.le_ciSup_of_le j.1 le_rfl)
    rcases eq_or_ne (x j) 0 with h | h
    · rw [h, map_zero]
      exact (FinitePlace.pos_iff.mpr hi₀).le.trans (Finite.le_ciSup_of_le ⟨i₀, hi₀⟩ le_rfl)
    · exact Finite.le_ciSup_of_le ⟨j, h⟩ le_rfl
  rw [key]
  exact Function.HasFiniteMulSupport.iSup fun j ↦ FinitePlace.hasFiniteMulSupport j.2

theorem w961442 {ι : Type} [Finite ι] {x : ι → F} (hx : x ≠ 0) (A : InfinitePlace F → ℝ)
    (B : FinitePlace F → ℝ) (hB : B.support.Finite) (hA : ∀ v, Real.log (⨆ i, v (x i)) ≤ A v)
    (hB' : ∀ w, Real.log (⨆ i, w (x i)) ≤ B w) :
    Height.logHeight x ≤ ∑ v, v.mult * A v + ∑ᶠ w, B w := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hinf : ∀ v : InfinitePlace F, 0 < ⨆ i, v (x i) := fun v ↦
    (InfinitePlace.pos_iff.mpr hi₀).trans_le (Finite.le_ciSup_of_le i₀ le_rfl)
  have hfin : ∀ w : FinitePlace F, 0 < ⨆ i, w (x i) := fun w ↦
    (FinitePlace.pos_iff.mpr hi₀).trans_le (Finite.le_ciSup_of_le i₀ le_rfl)
  have hM := Height.mulHeight_pos x
  rw [mulHeight_eq hx] at hM
  have hsupp : (fun w : FinitePlace F ↦ Real.log (⨆ i, w (x i))).HasFiniteSupport := by
    refine (w876016 hx).subset fun w hw h ↦ hw ?_
    simp [h]
  rw [Height.logHeight_eq_log_mulHeight, mulHeight_eq hx,
    Real.log_mul (left_ne_zero_of_mul hM.ne') (right_ne_zero_of_mul hM.ne'),
    Real.log_prod fun v _ ↦ (pow_pos (hinf v) _).ne', Real.log_finprod hfin]
  refine add_le_add (Finset.sum_le_sum fun v _ ↦ ?_) (finsum_le_finsum hsupp hB hB')
  rw [Real.log_pow]
  exact mul_le_mul_of_nonneg_left (hA v) (Nat.cast_nonneg _)

end w439130.w733592.w726078
