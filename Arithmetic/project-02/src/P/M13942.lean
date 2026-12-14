import P.M11548
import P.M51342

noncomputable section

namespace w439130.w893729.v024315.v819083

open Module w902588
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [w030724 Ω F] {t : Ω}

theorem w738958 (hK : w032377) (hB : v696127 L t) (X : Frame Ω F) (b : w267866 L t) {S : w753444 L}
    {M : w289150 Ω F S} (hM : w690427 b.1 M) {q : F} (hq : q ∈ X.R 2 0) {β : S.w931005} {x : w877358 Ω F}
    (hx : M.Over x β) : x.v494659 0 (q * M.gen X β ^ 2) := by
  by_cases w190203 : q = 0
  · subst w190203
    rw [zero_mul]
    exact Or.inl rfl
  have h := (hK.form.w702814 L Ω F t hB X b S M hM β 2 q).2.2.1 w190203 x hx
  have hL := (hK.w482450.w335429 Ω F _ q).mp hq x
  refine Or.inr ?_
  rw [show M.gen X β ^ 2 = M.gen X β ^ (2 : ℤ) by norm_num, h]
  rcases hL with h0 | h1
  · exact absurd h0 w190203
  · simp at h1
    omega

theorem w744876 {k K : Type} [Field k] [Field K] [Algebra k K] [w030724 k K] (s : Finset (w877358 k K)) :
    (∑ P ∈ s, Finsupp.single P (1 : ℤ) : v211053 k K).v957260 = s.card := by
  induction s using Finset.induction_on with
  | empty => simp [v211053.v957260]
  | insert P s hP ih =>
    rw [Finset.sum_insert hP, v211053.w763942, ih, Finset.card_insert_of_notMem hP]
    simp [v211053.v957260, Finsupp.sum_single_index]
    ring

theorem w522136 (hK : w032377) (hB : v696127 L t) (hg : 2 ≤ w236986 Ω F) (X : Frame Ω F) (b : w267866 L t)
    {S : w753444 L} {M : w289150 Ω F S} (hM : w887255 X b.1 M) (T : ∀ i, Finset (w877358 L (S.K i)))
    (hT : ∀ i, ∀ P ∈ T i, (⟨i, P⟩ : S.w931005) ∉ S.v259673) (hcard : ∀ i, 2 * S.d i < (T i).card)
    (y : S.w931005 → w877358 Ω F) (hy : ∀ β ∈ Finset.univ.sigma T, M.sp (y β) = β) {q : F} (hq : q ∈ X.R 2 0) :
    w460837 X 2 b.1 q ≤ (Finset.univ.sigma T).sup fun β => b.1 ((y β).val (q * M.gen X β ^ 2)) := by
  have hC := hK.w482450
  have hpre := hM.pre
  have := S.pos
  set m := (Finset.univ.sigma T).sup fun β => b.1 ((y β).val (q * M.gen X β ^ 2)) with hm
  have w621878 := (hK.form.w460837 L Ω F t hB X b S M hpre 2 (by norm_num) q hq).2
  by_contra hlt
  rw [not_le, w621878] at hlt
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => M.w393737 X 2 i q
  rw [hi] at hlt
  obtain ⟨c, hc⟩ := hM.group i (q / X.D (M.z i) ^ (2 : ℤ))
  have w731994 : M.w393737 X 2 i q = b.1 c := hc
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [w731994, map_zero] at hlt
    exact absurd hlt (not_lt.mpr zero_le)
  have hbc : b.1 c ≠ 0 := (Valuation.ne_zero_iff _).mpr hc0
  set q' := c⁻¹ • q with w067381
  have hq' : q' ∈ X.R 2 0 := Submodule.smul_mem _ _ hq
  have hvf : ∀ j, M.w393737 X 2 j q' = (b.1 c)⁻¹ * M.w393737 X 2 j q := by
    intro j
    simp only [w289150.w393737, w067381, smul_div_assoc]
    rw [hM.tow398337.w098248, map_inv₀]
  have hle : ∀ j, M.w393737 X 2 j q' ≤ 1 := by
    intro j
    rw [hvf]
    have hj := Finset.le_sup (f := fun i => M.w393737 X 2 i q) (Finset.mem_univ j)
    rw [hi, w731994] at hj
    calc (b.1 c)⁻¹ * M.w393737 X 2 j q ≤ (b.1 c)⁻¹ * b.1 c := mul_le_mul' le_rfl hj
      _ = 1 := inv_mul_cancel₀ hbc
  have w313712 : M.w393737 X 2 i q' = 1 := by rw [hvf, w731994, inv_mul_cancel₀ hbc]
  have w114966 := ((hK.form.w382262 L Ω F t hB hg X b S M hM).2.2.2.2 2 0
    (fun x hx => (hx (Finsupp.zero_apply)).elim)).1 q' hq' hle
  have hsk := hK.model.skel L S
  have hmem := ((hsk.2.2.2.2.2.1 2 (M.push 0) (M.w785338 X 2 q')
    (fun β _ => by rw [M.w234658]; rfl)).mp w114966).1 i
  rw [M.w234658, add_zero] at hmem
  have w029106 : M.w785338 X 2 q' i ≠ 0 := (hM.tow398337.w978195 (hle i)).mp w313712
  have w579418 : ∀ P ∈ T i, 1 - 2 * (S.X i).K P ≤ P.v121985 (M.w785338 X 2 q' i) := by
    intro P hP
    have w850534 : (⟨i, P⟩ : S.w931005) ∈ Finset.univ.sigma T := Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hP⟩
    have w526626 := hT i P hP
    have w339905 : S.w224517 ⟨i, P⟩ = ⟨i, P⟩ := S.w104225.mp w526626
    have hx : M.Over (y ⟨i, P⟩) ⟨i, P⟩ := Or.inl (hy _ w850534)
    obtain ⟨hv1, -, -, u, hu0, hu, -, w418967⟩ := hK.form.w702814 L Ω F t hB X b S M hpre ⟨i, P⟩ 2 q'
    have w158765 : q' * M.gen X ⟨i, P⟩ ^ 2 = q' * M.gen X ⟨i, P⟩ ^ (2 : ℤ) := by norm_num
    have w278159 : q' * M.gen X ⟨i, P⟩ ^ 2 ∈ M.v129527 ⟨i, P⟩ := by
      refine ⟨fun x' hx' => w738958 hK hB X b hpre hq' hx', ?_, ?_⟩
      · rw [w158765, hv1]
        exact hle _
      · rw [w339905, w158765, hv1]
        exact hle _
    obtain ⟨w112245, w752278⟩ := hM.value ⟨i, P⟩ _ w278159
    have w740289 : b.1 ((y ⟨i, P⟩).val (q' * M.gen X ⟨i, P⟩ ^ 2)) < 1 := by
      have hreg := w738958 hK hB X b hpre hq hx
      rw [w067381, smul_mul_assoc, (y ⟨i, P⟩).v210575 hC _ hreg, map_mul, map_inv₀]
      have hxm : b.1 ((y ⟨i, P⟩).val (q * M.gen X ⟨i, P⟩ ^ 2)) ≤ m :=
        Finset.le_sup (f := fun β => b.1 ((y β).val (q * M.gen X β ^ 2))) w850534
      rw [w731994] at hlt
      calc (b.1 c)⁻¹ * b.1 ((y ⟨i, P⟩).val (q * M.gen X ⟨i, P⟩ ^ 2)) ≤ (b.1 c)⁻¹ * m :=
            mul_le_mul' le_rfl hxm
        _ < (b.1 c)⁻¹ * b.1 c := mul_lt_mul_of_pos_left hlt (inv_pos.mpr (pos_iff_ne_zero.mpr hbc))
        _ = 1 := inv_mul_cancel₀ hbc
    have w135205 : P.val (M.red i (q' * M.gen X ⟨i, P⟩ ^ 2)) = 0 := by
      by_contra w713276
      have h1 := w752278 _ hx
      have h2 : b.1 (algebraMap L Ω (P.val (M.red i (q' * M.gen X ⟨i, P⟩ ^ 2)))) = 1 := b.v328374 w713276
      have h3 := Valuation.map_sub b.1 ((y ⟨i, P⟩).val (q' * M.gen X ⟨i, P⟩ ^ 2))
        ((y ⟨i, P⟩).val (q' * M.gen X ⟨i, P⟩ ^ 2) -
          algebraMap L Ω (P.val (M.red i (q' * M.gen X ⟨i, P⟩ ^ 2))))
      rw [sub_sub_cancel, h2] at h3
      exact lt_irrefl _ (lt_of_le_of_lt h3 (max_lt w740289 h1))
    have w532387 := w418967 (hle i)
    rw [← w158765] at w532387
    change M.red i (q' * M.gen X ⟨i, P⟩ ^ 2) = M.w785338 X 2 q' i * S.gen ⟨i, P⟩ ^ (2 : ℤ) * u at w532387
    rw [w532387] at w135205 w112245
    have hgen := (hsk.2.2.1 ⟨i, P⟩)
    have hcusp : S.w426872 i P = 0 := by simp [hsk.2.1 i P, w526626]
    have hg0 : M.w785338 X 2 q' i * S.gen ⟨i, P⟩ ^ (2 : ℤ) * u ≠ 0 :=
      mul_ne_zero (mul_ne_zero w029106 (zpow_ne_zero _ hgen.1)) hu0
    have h1 := (P.v089108 hC w112245).mp w135205
    rw [P.w428718 hg0] at h1
    have hM' := hC.w633397 L (S.K i)
    rw [hM' P _ _ (mul_ne_zero w029106 (zpow_ne_zero _ hgen.1)) hu0, hM' P _ _ w029106 (zpow_ne_zero _ hgen.1),
      P.w674486 hC.w633397 hgen.1] at h1
    change P.v121985 u = 0 at hu
    have w258076 : P.v121985 (S.gen ⟨i, P⟩) = (S.X i).K P + S.w426872 i P := hgen.2
    rw [w258076, hcusp, hu] at h1
    omega
  have w257914 : M.w785338 X 2 q' i ∈ w169090 L ((2 : ℤ) • (S.X i).K + (2 : ℤ) • S.w426872 i - ∑ P ∈ T i, Finsupp.single P 1) := by
    rw [hC.w335429 L (S.K i)]
    intro P
    have hP0 := (hC.w335429 L (S.K i) _ _).mp hmem P
    refine Or.inr ?_
    have hs : (∑ P' ∈ T i, Finsupp.single P' (1 : ℤ)) P = if P ∈ T i then 1 else 0 := by
      rw [Finsupp.finsetSum_apply]
      simp [Finsupp.single_apply]
    simp only [Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hs]
    split_ifs with hP
    · have h := w579418 P hP
      have hcusp : S.w426872 i P = 0 := by simp [hsk.2.1 i P, hT i P hP]
      omega
    · rcases hP0 with h | h
      · exact absurd h w029106
      · simp at h
        omega
  have w795580 : ((2 : ℤ) • (S.X i).K + (2 : ℤ) • S.w426872 i - ∑ P ∈ T i, Finsupp.single P 1).v957260 < 0 := by
    rw [v211053.w670036, v211053.w763942, v211053.w276862, v211053.w276862, w744876]
    have hd : S.d i = ((S.X i).K + S.w426872 i).v957260 := rfl
    rw [v211053.w763942] at hd
    have := hcard i
    omega
  rw [hC.w171880 L (S.K i) _ w795580] at w257914
  exact w029106 ((Submodule.mem_bot L).mp w257914)

end w439130.w893729.v024315.v819083
