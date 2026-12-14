import Mathlib
import P.M06423
set_option autoImplicit false

noncomputable section
namespace w581521.w926680
open Matrix Complex
open Metric Filter Topology
open scoped ComplexOrder

theorem w810066 {r : ℕ} {G : Type} [Fintype G] (w : G → w295602 r ℂ) (hw : ∀ g, w g ≠ 0) :
    ∃ b : w295602 r ℂ, ∏ g, b ⬝ᵥ w g ≠ 0 := by
  classical
  let Q : MvPolynomial (Fin r) ℂ := ∏ g, ∑ i, MvPolynomial.X i * MvPolynomial.C (w g i)
  have key : ∀ (g : G) (b : w295602 r ℂ),
      MvPolynomial.eval b (∑ i, MvPolynomial.X i * MvPolynomial.C (w g i)) = b ⬝ᵥ w g := by
    intro g b
    simp [dotProduct]
  have hQe : ∀ b, MvPolynomial.eval b Q = ∏ g, b ⬝ᵥ w g := by
    intro b
    simp only [Q, map_prod, key]
  have hQ : Q ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro g _ h
    have := congrArg (MvPolynomial.eval (star (w g))) h
    rw [key, map_zero] at this
    exact hw g (dotProduct_star_self_eq_zero.mp this)
  by_contra hcon
  push_neg at hcon
  apply hQ
  apply MvPolynomial.funext
  intro b
  rw [hQe, hcon b, map_zero]

theorem w080347 : w450513 := by
  intro r G _ A hA
  classical
  by_cases hG : Fintype.card G = 0
  · refine ⟨{0}, 1, fun x => ?_⟩
    haveI : IsEmpty G := Fintype.card_eq_zero_iff.mp hG
    simp [hG]
  set P : w295602 r ℂ → w295602 r ℂ → ℂ := fun b x => ∏ g, b ⬝ᵥ A g *ᵥ x with hP
  have hPc : ∀ b, Continuous (P b) := by
    intro b
    simp only [hP]
    fun_prop
  have w671896 : ∀ x : w295602 r ℂ, x ≠ 0 → ∃ b, P b x ≠ 0 := by
    intro x hx
    exact w810066 (fun g => A g *ᵥ x) (fun g h => hx (Matrix.eq_zero_of_mulVec_eq_zero (hA g) h))
  have hSc : IsCompact (sphere (0 : w295602 r ℂ) 1) := isCompact_sphere 0 1
  have hcov : sphere (0 : w295602 r ℂ) 1 ⊆ ⋃ b, {x | P b x ≠ 0} := by
    intro x hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    obtain ⟨b, hb⟩ := w671896 x hx0
    exact Set.mem_iUnion.mpr ⟨b, hb⟩
  obtain ⟨t, ht⟩ := hSc.elim_finite_subcover (fun b => {x | P b x ≠ 0})
    (fun b => isOpen_ne_fun (hPc b) continuous_const) hcov
  set f : w295602 r ℂ → ℝ := fun x => ∑ b ∈ t, ‖P b x‖ with hf
  have hfc : Continuous f := by
    simp only [hf]
    exact continuous_finset_sum _ fun b _ => (hPc b).norm
  have w617967 : ∀ u ∈ sphere (0 : w295602 r ℂ) 1, 0 < f u := by
    intro u hu
    have := ht hu
    simp only [Set.mem_iUnion, Set.mem_setOf_eq] at this
    obtain ⟨b, hbt, hb⟩ := this
    calc (0 : ℝ) < ‖P b u‖ := norm_pos_iff.mpr hb
      _ ≤ f u := Finset.single_le_sum (f := fun b => ‖P b u‖) (fun _ _ => norm_nonneg _) hbt
  obtain ⟨m, hm, hmf⟩ : ∃ m : ℝ, 0 < m ∧ ∀ u ∈ sphere (0 : w295602 r ℂ) 1, m ≤ f u := by
    rcases (sphere (0 : w295602 r ℂ) 1).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨u₀, w407711, w159613⟩ := hSc.exists_isMinOn h hfc.continuousOn
      exact ⟨f u₀, w617967 u₀ w407711, fun u hu => w159613 hu⟩
  refine ⟨t, 1 / m, fun x => ?_⟩
  show ‖x‖ ^ Fintype.card G ≤ 1 / m * f x
  by_cases hx : x = 0
  · subst hx
    rw [norm_zero, zero_pow hG]
    exact mul_nonneg (one_div_nonneg.mpr hm.le) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set c : ℂ := (‖x‖ : ℂ) with w839225
  have hc : c ≠ 0 := by
    rw [w839225]; exact_mod_cast hxn.ne'
  have w621878 : ‖c‖ = ‖x‖ := by
    rw [w839225, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hxn]
  set u := c⁻¹ • x with w657862
  have hu : u ∈ sphere (0 : w295602 r ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, w657862, norm_smul, norm_inv, w621878, inv_mul_cancel₀ hxn.ne']
  have hxu : x = c • u := by
    rw [w657862, smul_inv_smul₀ hc]
  have w627885 : ∀ b, P b x = c ^ Fintype.card G * P b u := by
    intro b
    rw [hxu]
    simp only [hP, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ]
  have hfx : f x = ‖x‖ ^ Fintype.card G * f u := by
    simp only [hf, w627885, norm_mul, norm_pow, w621878, Finset.mul_sum]
  rw [hfx]
  have h1 := hmf u hu
  have hk : 0 < ‖x‖ ^ Fintype.card G := pow_pos hxn _
  calc ‖x‖ ^ Fintype.card G = 1 / m * (‖x‖ ^ Fintype.card G * m) := by field_simp
    _ ≤ 1 / m * (‖x‖ ^ Fintype.card G * f u) := by gcongr

end w581521.w926680
