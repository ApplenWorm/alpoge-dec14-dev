import P.M88220

section

namespace w403962.w179356
open w439130 w439130.V w439130.V.w704960
namespace w018697
open w439130.V.w704960.w018697
namespace w670042
open Polynomial

theorem w648807 {F : Type} [Field F] {d : ℕ} (z : Fin d → F)
    (b : Fin d) (c : F) :
    degree (C c * ∏ a ∈ Finset.univ.erase b, (X - C (z a))) < d := by
  have h₁ : (C c * ∏ a ∈ Finset.univ.erase b, (X - C (z a))).natDegree ≤ d - 1 := by
    refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
    simp [Finset.card_erase_of_mem]
  have h₂ : d - 1 < d := Nat.sub_lt b.pos one_pos
  exact degree_le_natDegree.trans_lt (by exact_mod_cast h₁.trans_lt h₂)

theorem w460930 {F : Type} [Field F] {d : ℕ} (z : Fin d → F) (R : F[X]) :
    (∏ a, (X - C (z a))) ∣
      (∑ b, C (R.eval (z b)) * ∏ a ∈ Finset.univ.erase b, (X - C (z a))) - R * derivative
          (∏ a, (X - C (z a))) := by
  classical
  rw [derivative_prod_finset, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun b _ => ?_
  obtain ⟨k, hk⟩ := X_sub_C_dvd_sub_C_eval (a := z b) (p := R)
  refine ⟨-k, ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun a => X - C (z a)) (Finset.mem_univ b)]
  simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]
  linear_combination (-(∏ a ∈ Finset.univ.erase b, (X - C (z a)))) * hk

end w403962.w179356.w018697.w670042

namespace w403962.w179356
open w439130 w439130.V w439130.V.w704960
namespace w018697
open w439130.V.w704960.w018697
open Polynomial

theorem w050904 : w018697.w670042 := by
  intro d P v hP
  obtain ⟨a, b, hab⟩ := hP
  let V : ℚ[X] := ∑ i : Fin d, C (v i) * X ^ (i : ℕ)
  refine ⟨-(V * b), ?_⟩
  intro F _ _ z hz
  let w915289 : F[X] := ∑ i : Fin d, C ((v i : F)) * X ^ (i : ℕ)
  have hV : V.map (algebraMap ℚ F) = w915289 := by
    simp [V, w915289, Polynomial.map_sum]
  have hab' : a.map (algebraMap ℚ F) * P.map (algebraMap ℚ F) + b.map (algebraMap ℚ F) * derivative
      (P.map (algebraMap ℚ F)) = 1 := by
    rw [derivative_map]
    simpa using congrArg (Polynomial.map (algebraMap ℚ F)) hab
  set Q : F[X] := ∏ a, (X - C (z a)) with hQ
  let S : F[X] := ∑ c, C ((-(V * b)).map (algebraMap ℚ F) |>.eval (z c)) * ∏ a ∈ Finset.univ.erase
      c, (X - C (z a))
  have hβ : (fun c => aeval (z c) (-(V * b))) = fun c
      => ((-(V * b)).map (algebraMap ℚ F)).eval (z c) := by
    funext c; rw [eval_map_algebraMap]
  have hdvd : Q ∣ S + w915289 := by
    have h₁ := w670042.w460930 z ((-(V * b)).map (algebraMap ℚ F))
    have h₂ : S + w915289 = (S - ((-(V * b)).map (algebraMap ℚ F)) * derivative Q) + w915289 * a.map
        (algebraMap ℚ F) * Q := by
      rw [← hz]
      have : (-(V * b)).map (algebraMap ℚ F) = -(w915289 * b.map (algebraMap ℚ F)) := by
        simp [Polynomial.map_neg, Polynomial.map_mul, hV]
      rw [this]
      linear_combination (-w915289) * hab'
    rw [h₂]
    exact dvd_add h₁ (dvd_mul_left _ _)
  have w795580 : degree (S + w915289) < degree Q := by
    have w308868 : degree Q = d := by simp [hQ, degree_prod]
    rw [w308868, ← mem_degreeLT]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun c _ => ?_) ?_
    · exact mem_degreeLT.mpr (w670042.w648807 z c _)
    · exact mem_degreeLT.mpr (degree_sum_fin_lt _)
  have hS : -S = w915289 := by
    have := eq_zero_of_dvd_of_degree_lt hdvd w795580
    linear_combination -this
  funext i
  rw [hβ]
  change (-S).coeff i = (v i : F)
  rw [hS]
  simp [w915289, Fin.val_inj]

end w403962.w179356.w018697
