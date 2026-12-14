module

public import P.M87576
public import P.M43692
public import P.M11702

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w415458.w907917
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : w541013 L}

theorem w954945 (x : (L ≃ₐ[ℚ] L) × ℕ) : E.w889942 (E.w889942 x) = E.w889942 x := by
  have hm : 0 < E.m₁ := E.w132638
  have hq : (E.w646443 - 1 - (E.w889942 x).2) / E.m₁ = 0 := by
    show (E.w646443 - 1 - (x.2 + (E.w646443 - 1 - x.2) / E.m₁ * E.m₁)) / E.m₁ = 0
    rw [← Nat.sub_sub]
    generalize E.w646443 - 1 - x.2 = a
    apply Nat.div_eq_of_lt
    have h1 := Nat.div_add_mod a E.m₁
    have h2 := Nat.mod_lt a hm
    rw [mul_comm] at h1
    generalize a / E.m₁ * E.m₁ = t at h1 ⊢
    omega
  rw [show E.w889942 (E.w889942 x) = (E.w196953⁻¹ ^ ((E.w646443 - 1 - (E.w889942 x).2) / E.m₁) * (E.w889942 x).1,
    (E.w889942 x).2 + (E.w646443 - 1 - (E.w889942 x).2) / E.m₁ * E.m₁) from rfl, hq]
  simp

theorem w451006 (F : E.w958371) : F.i < F.V.2 := by
  have hm : 0 < E.m₁ := E.w132638
  have hq : 0 < (E.w646443 - 1 - F.i) / E.m₁ := Nat.div_pos (by have := F.w431157; omega) hm
  show F.i < F.i + (E.w646443 - 1 - F.i) / E.m₁ * E.m₁
  have h := Nat.mul_pos hq hm
  generalize (E.w646443 - 1 - F.i) / E.m₁ * E.m₁ = t at h ⊢
  omega

theorem w733527 (F : E.w958371) : F.v116123 = F.w456816 + F.c := by
  funext τ k μ
  simp only [w958371.v116123, w958371.w456816, w958371.c, w541013.w740982, Pi.add_apply,
    ← Finset.sum_add_distrib, ← add_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  congr 1
  by_cases h : (τ, j) = F.V
  · have hj' := Finset.mem_range.mp hj
    have hV : E.w889942 (τ, j) = (τ, j) := by
      rw [h]
      exact w954945 (F.τ, F.i)
    rw [if_pos h, add_zero, w777362.w528179.w332230]
    simp only [w541013.w807316]
    by_cases hk : k < F.r
    · rw [if_pos ⟨hj', hV, hk⟩, if_pos ⟨h, hk⟩]
    · rw [if_neg (fun hc => hk hc.2.2), if_neg (fun hc => hk hc.2)]
  · have h0 : E.w807316 F.σ F.r F.V τ j k = 0 := by
      simp only [w541013.w807316]
      rw [if_neg (fun hc => h hc.1)]
    rw [if_neg h, h0, zero_add]

theorem w183203 (F : E.w958371) : w354910.w662836 E.g F.m F.w456816 := by
  unfold w958371.w456816
  refine w777362.w528179.w958108 E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · simp only [w541013.w807316]
    split_ifs
    · exact (Real.toNNReal_le_toNNReal (div_le_one_of_le₀ (F.w364546 k) E.A.coe_nonneg)).trans_eq
        Real.toNNReal_one
    · exact zero_le_one
  · simp only [w541013.w807316]
    by_cases hc : (τ, j) = F.V ∧ k + 1 < F.r
    · rw [if_pos hc, if_pos ⟨hc.1, by have := hc.2; omega⟩]
      exact Real.toNNReal_le_toNNReal
        (div_le_div_of_nonneg_right (F.w208730 (Nat.le_succ k)) E.A.coe_nonneg)
    · rw [if_neg hc]
      exact zero_le
  · simp only [w541013.w807316]
    rw [if_neg]
    rintro ⟨_, h⟩
    have := F.r_le
    omega

theorem w355349 (F : E.w958371) : w354910.w662836 E.g F.m F.c := by
  unfold w958371.c
  refine w777362.w528179.w958108 E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · split_ifs
    · exact zero_le_one
    · exact w777362.w528179.w282824 E F.r (fun _ _ k => F.w364546 k) τ j k
  · split_ifs
    · exact le_rfl
    · exact w777362.w528179.w221432 E F.r (fun _ _ => F.w208730) τ j k
  · split_ifs
    · rfl
    · exact w777362.w528179.w153292 E _ (F.r_le.trans hk) τ j

theorem w165576 (F : E.w958371) : w354910.w662836 E.g F.m F.y := by
  refine w481474.w680212 E (fun τ j => ?_)
  simp only [w637528]
  split_ifs
  · exact F.w079639.trans F.r_le
  · exact Nat.zero_le _

theorem w993398 (F : E.w958371) : w354910.w662836 E.g F.m F.s := by
  refine w481474.w680212 E (fun τ j => ?_)
  have hV := w451006 F
  have hf := F.w079639
  have hr := F.r_le
  simp only [Pi.add_apply, w637528]
  split_ifs with h1 h2 <;> omega

end w920300.w541013.w415458.w907917

end
