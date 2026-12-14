module
public import P.M40234

@[expose] public section

noncomputable section
namespace w439130.w000119.v692232
open w357961 w357961.w560388.w846893 MvPolynomial

namespace w490031

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

theorem w715593 {θ : WittVector p K} {e : ℕ} {g : ℝ} {P : v129527 K (w158898 2 (m + 1))}
    (h : P ∈ w579027 p K m θ e g) (I : v174850 (w158898 2 (m + 1))) :
    D p K I P ∈ w579027 p K m θ e (g - (e + m + 1) * v957260 p 1 I) := by
  simp only [w579027, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp, Function.comp_apply,
    AlgHom.toLinearMap_apply] at h ⊢
  intro J
  rw [← Module.End.mul_apply, w934202, LinearMap.sum_apply, map_sum]
  refine Submodule.sum_mem _ fun L hL => ?_
  rw [LinearMap.smul_apply, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have w795580 : v957260 p 1 L = v957260 p 1 J + v957260 p 1 I := by
    have w895881 : w731930 p L = w731930 p J + w731930 p I := by simpa using hL
    simp only [w723958, w895881, Pi.add_apply, Nat.cast_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hL' := h L
  rw [w755000, mem_restrictSupport_iff] at hL' ⊢
  intro a ha
  refine le_trans (le_of_eq ?_) (Set.mem_ofPred_eq ▸ hL' ha)
  rw [w795580]; ring

end w490031

open w490031 in
theorem w961674 : w490031 := by
  intro p _ K _ m q θ r l T s P I hP hI
  have hI0 : 0 ≤ v957260 p 1 I := w073840 (fun _ => zero_le_one) I
  have hT : 0 ≤ T := le_trans (by positivity) hI
  simp only [w922033, Submodule.mem_inf, Submodule.mem_iInf] at hP ⊢
  obtain ⟨hd, w573381⟩ := hP
  refine ⟨?_, fun v e he w270717 => ?_⟩
  · have h := w780248 I hd
    rw [w606670] at h ⊢
    intro a ha
    refine (h a ha).trans ?_
    nlinarith
  · have h := w715593 (w573381 v e he w270717) I
    simp only [w579027, Submodule.mem_iInf, Submodule.mem_comap] at h ⊢
    intro J
    have w513829 := h J
    rw [w755000, mem_restrictSupport_iff] at w513829 ⊢
    intro a ha
    refine le_trans ?_ (Set.mem_ofPred_eq ▸ w513829 ha)
    have w681963 : (1 : ℝ) ≤ e := by exact_mod_cast he
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (e : ℝ) + m + 1 ≤ 2 * (m + 1) * e := by nlinarith
    have h2 : ((e : ℝ) + m + 1) * v957260 p 1 I ≤ 2 * (m + 1) * e * v957260 p 1 I := mul_le_mul_of_nonneg_right h1 hI0
    have h3 : 2 * (m + 1) * v957260 p 1 I * e ≤ T * e := mul_le_mul_of_nonneg_right hI (by linarith)
    nlinarith

end w439130.w000119.v692232
