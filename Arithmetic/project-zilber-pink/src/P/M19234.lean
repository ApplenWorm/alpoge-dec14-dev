module
public import P.M10891
import P.M25786
import P.M93060
import P.M96062
import P.M18843
import P.M58991
import P.M64608
import P.M71103
import P.M88122
import P.M07387
import P.M65838
import P.M26432

@[expose] public section

noncomputable section
namespace w883580.Field.v640539
open w357961 w903466
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : v640539 𝔽 O M P 𝔓} {ι : O →+* w637941 P} {R : w322504.{0} (w637941 P)}

theorem w629262 (Z : w507421 B ι R) {y z : M.F} (hy : (Set.range y.step).Finite)
    (hz : (Set.range z.step).Finite) (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) :
    B.v485645.b y (B.v485645.v885041 z) ≤ w530770 (Z.w420401 y) (Z.w420401 z).w219048 := by
  have w143865 : B.v485645.w907786 (B.v485645.v885041 z) = 0 := (B.v485645.w453492 z z).2.1
  rw [B.v485645.w832949 y hy _ w143865]
  obtain ⟨w669257, w221876⟩ := w560912.w508773 hy
  have hR : (0 : ℝ) ≤ w669257 := w669257.2
  have w877478 : Z.red (⊥ : M.Sub Unit) = ⊥ := Z.w350110
  have w800715 : (Z.w420401 y).step (-(w669257 : ℝ)) = ⊤ := by
    rw [Z.w345391, w221876.low _ le_rfl, Z.w771813]
  have w539582 : ∀ a > (w669257 : ℝ), (Z.w420401 y).step a = ⊥ := fun a ha => by
    rw [Z.w345391, w221876.high a ha, w877478]
  have w670618 : v296260 (R.Sub Unit) = 1 := Z.w955167
  rw [w560912.w727992 hR w800715 w539582, w560912.w432460 w670618, mul_zero, zero_add]
  have hbot : B.v485645.T.w605439 (B.v485645.w199037 (⊥ : M.Sub Unit)) (B.v485645.v885041 z).pt.1 = 0 := by
    rw [B.v485645.w422231]; exact v556251.w753899 (B.v485645.v885041 z).pt.2
  have htop : B.v485645.T.w605439 (B.v485645.w199037 (⊤ : M.Sub Unit)) (B.v485645.v885041 z).pt.1 = 0 := by
    rw [B.v485645.w557385, v556251.w286355.w389573 (B.v485645.v885041 z).pt.2]; exact w143865
  have w579418 : ∀ a ∉ Set.Ioc (-(w669257 : ℝ)) w669257,
      B.v485645.T.w605439 (B.v485645.w199037 (y.step a)) (B.v485645.v885041 z).pt.1 = 0 := by
    intro a ha
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ha
    rcases ha with ha | ha
    · rw [w221876.low a ha]; exact htop
    · rw [w221876.high a ha]; exact hbot
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero w579418,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hfi : MeasureTheory.Integrable fun a => B.v485645.T.w605439 (B.v485645.w199037 (y.step a)) (B.v485645.v885041 z).pt.1 :=
    w560912.w517048 hy (fun S => B.v485645.T.w605439 (B.v485645.w199037 S) (B.v485645.v885041 z).pt.1) hbot htop
  refine intervalIntegral.integral_mono_on (by linarith) hfi.intervalIntegrable
    (w560912.w864124 (Z.w420401 y) _ _ _) (fun a _ => ?_)
  rw [Z.w345391]
  exact w967459 Z _ hz hzi

theorem w974764 (Z : w507421 B ι R) (y : M.F) {z : M.F} (hz : (Set.range z.step).Finite)
    (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) :
    B.v485645.b y (B.v485645.v885041 z) ≤ w530770 (Z.w420401 y).w219048 (Z.w420401 z).w219048 := by
  have w143865 : B.v485645.w907786 (B.v485645.v885041 z) = 0 := (B.v485645.w453492 z z).2.1
  have hm : v296260 (M.Sub Unit) = 1 := B.w136977
  have w670618 : v296260 (R.Sub Unit) = 1 := Z.w955167
  have hf : Continuous fun y : M.F => B.v485645.b y (B.v485645.v885041 z) := by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (dist (B.v485645.v885041 z) v887503.o))
      fun y y' => ?_).continuous
    have h4 := (B.v485645.w453492 y y').2.2.2.2 _ v887503.o w143865 B.v485645.w464316
    rw [B.v485645.w206923, B.v485645.w206923, sub_zero, sub_zero] at h4
    rw [Real.dist_eq, Real.coe_toNNReal _ dist_nonneg, mul_comm]
    exact h4.trans (mul_le_mul_of_nonneg_right (w560912.w473092 hm y y') dist_nonneg)
  have hg : Continuous fun y : M.F => w530770 (Z.w420401 y).w219048 (Z.w420401 z).w219048 := by
    have hc : Continuous fun y : M.F => (Z.w420401 y).w219048 :=
      (LipschitzWith.of_dist_le_mul (K := 1) fun y y' => by
        rw [NNReal.coe_one, one_mul]
        exact (w560912.w473092 w670618 _ _).trans (Z.w429674 y y')).continuous
    unfold w903466.w530770 w903466.w225675
    fun_prop
  have w005232 : IsClosed {y : M.F | B.v485645.b y (B.v485645.v885041 z) ≤ w530770 (Z.w420401 y).w219048 (Z.w420401 z).w219048} :=
    isClosed_le hf hg
  have hsub : {y : M.F | (Set.range y.step).Finite} ⊆
      {y : M.F | B.v485645.b y (B.v485645.v885041 z) ≤ w530770 (Z.w420401 y).w219048 (Z.w420401 z).w219048} := by
    intro y hy
    have e : w530770 (Z.w420401 y).w219048 (Z.w420401 z).w219048 = w530770 (Z.w420401 y) (Z.w420401 z).w219048 := by
      rw [w560912.w401340 w670618]
      have := w560912.w744319 (Z.w420401 y) (Z.w420401 z) (-(Z.w420401 z).v463997)
      change _ = w530770 (Z.w420401 y) ((Z.w420401 z).v933416 (-(Z.w420401 z).v463997))
      rw [this]; ring
    simp only [Set.mem_ofPred_eq, e]
    exact w629262 Z hy hz hzi
  have hd : closure {y : M.F | (Set.range y.step).Finite} = Set.univ := w560912.w524577.closure_eq
  exact w005232.closure_subset_iff.2 hsub (hd ▸ Set.mem_univ y)

end w883580.Field.v640539
