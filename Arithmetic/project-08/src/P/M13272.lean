import P.M31420

noncomputable section

namespace w387988

open ModularForm ModularFormClass EisensteinSeries PowerSeries UpperHalfPlane ArithmeticFunction
open scoped MatrixGroups ArithmeticFunction.sigma

private lemma w353165 (n : ℕ) : (12 : ℤ) ∣ 5 * (σ 3 n : ℤ) + 7 * (σ 5 n : ℤ) := by
  simp only [sigma_apply, Nat.cast_sum, Nat.cast_pow, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.dvd_sum fun d _ => ?_
  have hres : ∀ x : ZMod 12, 5 * x ^ 3 + 7 * x ^ 5 = 0 := by decide
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp (by push_cast; exact hres d)

private def w160522 (k : ℕ) : PowerSeries ℤ := PowerSeries.mk fun n => (σ k n : ℤ)

private def w336182 : PowerSeries ℤ :=
  PowerSeries.mk fun n => (5 * (σ 3 n : ℤ) + 7 * (σ 5 n : ℤ)) / 12

private def w583102 : PowerSeries ℤ :=
  w336182 + 100 * w160522 3 ^ 2 + 8000 * w160522 3 ^ 3 - 147 * w160522 5 ^ 2

private lemma w045601 :
    12 * w336182 = 5 * w160522 3 + 7 * w160522 5 := by
  ext n
  simp only [PowerSeries.coeff_ofNat_mul, map_add, w336182, w160522, PowerSeries.coeff_mk]
  exact Int.mul_ediv_cancel' (w353165 n)

private lemma w798009 :
    (1 + 240 * w160522 3) ^ 3 - (1 - 504 * w160522 5) ^ 2 = 1728 * w583102 := by
  unfold w583102
  linear_combination -144 * w045601

private lemma w062752 :
    qExpansion 1 E₄ = PowerSeries.map (Int.castRingHom ℂ) (1 + 240 * w160522 3) := by
  ext n
  rw [E_qExpansion_coeff _ ⟨2, rfl⟩]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [w160522, map_ofNat, -PowerSeries.coeff_zero_eq_constantCoeff]
  · have hb : bernoulli 4 = -1 / 30 := by decide +kernel
    simp [w160522, hn.ne', hb, map_ofNat]
    norm_num

private lemma w623285 :
    qExpansion 1 E₆ = PowerSeries.map (Int.castRingHom ℂ) (1 - 504 * w160522 5) := by
  ext n
  rw [E_qExpansion_coeff _ ⟨3, rfl⟩]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [w160522, map_ofNat, -PowerSeries.coeff_zero_eq_constantCoeff]
  · have hb : bernoulli 6 = 1 / 42 := by decide +kernel
    simp [w160522, hn.ne', hb, map_ofNat]
    norm_num

private def w406230 : ModularForm 𝒮ℒ 12 :=
  ModularForm.mcast (by decide) (E₄.pow 3) - ModularForm.mcast (by decide) (E₆.pow 2)

private lemma w026427 :
    qExpansion 1 ModularForm.discriminant =
      PowerSeries.map (Int.castRingHom ℂ) w583102 := by
  have w990265 : (ModularForm.discriminant : ℍ → ℂ) = (1 / 1728 : ℂ) • ⇑w406230 := by
    ext z
    rw [Pi.smul_apply, smul_eq_mul, discriminant_eq_E₄_cube_sub_E₆_sq]
    simp only [w406230, sub_apply, coe_mcast, ModularForm.coe_pow, Pi.pow_apply]
    ring
  have w570746 : qExpansion 1 w406230 = qExpansion 1 E₄ ^ 3 - qExpansion 1 E₆ ^ 2 := by
    simp only [w406230, FunLike.coe_sub, coe_mcast,
      ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  have hint := congrArg (PowerSeries.map (Int.castRingHom ℂ)) w798009
  simp only [map_sub, map_pow, map_mul, map_ofNat] at hint
  rw [w990265, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, w570746, w062752,
    w623285]
  simp only [map_sub, map_mul, map_ofNat, map_add, map_one] at hint ⊢
  rw [hint, PowerSeries.smul_eq_C_mul, ← mul_assoc, ← map_ofNat (PowerSeries.C (R := ℂ)) 1728,
    ← map_mul]
  norm_num

private def w571448 (A : Subring ℂ) : Subring (PowerSeries ℂ) :=
  (PowerSeries.map A.subtype).range

private lemma w888219 {A : Subring ℂ} {p : PowerSeries ℂ} :
    p ∈ w571448 A ↔ ∀ i, p.coeff i ∈ A := by
  constructor
  · rintro ⟨q, rfl⟩ i
    simp
  · intro hp
    refine ⟨PowerSeries.mk fun i => ⟨p.coeff i, hp i⟩, ?_⟩
    ext i
    simp

private lemma w444166 (A : Subring ℂ) (s : PowerSeries ℤ) :
    PowerSeries.map (Int.castRingHom ℂ) s ∈ w571448 A :=
  w888219.2 fun i => by simp [intCast_mem]

private def w912574 : PowerSeries ℂ :=
  PowerSeries.mk fun n => (qExpansion 1 ModularForm.discriminant).coeff (n + 1)

private lemma w242345 :
    PowerSeries.X * w912574 = qExpansion 1 ModularForm.discriminant := by
  ext n
  rcases n with _ | n
  · simpa [w912574] using (PowerSeries.coeff_of_lt_order 0
      (by rw [discriminant_qExpansion_order]; exact zero_lt_one)).symm
  · simp [w912574, PowerSeries.coeff_succ_X_mul]

private lemma w551767 (A : Subring ℂ) :
    ∃ V ∈ w571448 A, V * w912574 = 1 := by
  have hmem : w912574 ∈ w571448 A := by
    refine w888219.2 fun i => ?_
    rw [w912574, PowerSeries.coeff_mk]
    exact w888219.1 (w026427 ▸ w444166 A _) (i + 1)
  obtain ⟨U, hU⟩ := hmem
  have hconst : PowerSeries.constantCoeff U = ((1 : Aˣ) : A) := by
    apply Subtype.ext
    have := congrArg (PowerSeries.coeff 0) hU
    simp only [PowerSeries.coeff_map, w912574, PowerSeries.coeff_mk, zero_add,
      discriminant_qExpansion_coeff_one] at this
    simpa using this
  refine ⟨PowerSeries.map A.subtype (PowerSeries.invOfUnit U 1), ⟨_, rfl⟩, ?_⟩
  rw [← hU, ← map_mul, mul_comm, PowerSeries.mul_invOfUnit U 1 hconst, map_one]

private lemma w370635 {V S : PowerSeries ℂ} {a : ℕ} (hV : PowerSeries.constantCoeff V = 1)
    (hS : ∀ j < a, S.coeff j = 0) :
    (∀ j < a, (V * S).coeff j = 0) ∧ (V * S).coeff a = S.coeff a := by
  obtain ⟨T, rfl⟩ := (PowerSeries.X_pow_dvd_iff (n := a)).2 hS
  rw [mul_left_comm]
  refine ⟨fun j hj => ?_, ?_⟩
  · simp [PowerSeries.coeff_X_pow_mul', show ¬ a ≤ j by omega]
  · simp [PowerSeries.coeff_X_pow_mul', hV]

private lemma w086746 {A : Subring ℂ} {k : ℕ}
    (g : ModularForm 𝒮ℒ ((12 * k : ℕ) : ℤ)) (hg : qExpansion 1 g ∈ w571448 A) :
    ∃ h : ModularForm 𝒮ℒ (((12 * k : ℕ) : ℤ) - 12), qExpansion 1 h ∈ w571448 A ∧
      qExpansion 1 g - (qExpansion 1 g).coeff 0 • qExpansion 1 E₄ ^ (3 * k) =
        PowerSeries.X * (w912574 * qExpansion 1 h) ∧
      ∀ τ, g τ = (qExpansion 1 g).coeff 0 * E₄ τ ^ (3 * k) +
        ModularForm.discriminant τ * h τ := by
  set c := (qExpansion 1 g).coeff 0 with hc
  set E : ModularForm 𝒮ℒ ((12 * k : ℕ) : ℤ) := ModularForm.mcast (by push_cast; ring) (E₄.pow (3 * k))
  set f : ModularForm 𝒮ℒ ((12 * k : ℕ) : ℤ) := g - c • E with hf
  have hfq : qExpansion 1 f = qExpansion 1 g - c • qExpansion 1 E₄ ^ (3 * k) := by
    rw [hf, FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL]
    simp only [E, coe_mcast, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  have w076856 : (qExpansion 1 E₄).coeff 0 = 1 := E_qExpansion_coeff_zero _ ⟨2, rfl⟩
  have w029106 : (qExpansion 1 f).coeff 0 = 0 := by
    rw [hfq, map_sub, PowerSeries.coeff_smul, PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
      ← PowerSeries.coeff_zero_eq_constantCoeff, w076856, one_pow, smul_eq_mul, mul_one, hc, sub_self]
  set h := CuspForm.discriminantEquiv (toCuspForm f w029106)
  have w771418 : qExpansion 1 f = PowerSeries.X * (w912574 * qExpansion 1 h) := by
    rw [qExpansion_eq_qExpansion_discriminant_mul f w029106, ← mul_assoc, w242345]
  have hfA : qExpansion 1 f ∈ w571448 A := by
    refine w888219.2 fun i => ?_
    rw [hfq, map_sub, PowerSeries.coeff_smul, smul_eq_mul]
    refine sub_mem (w888219.1 hg i) (mul_mem (w888219.1 hg 0) ?_)
    exact w888219.1 (pow_mem (w062752 ▸ w444166 A _) _) i
  have hSA : w912574 * qExpansion 1 h ∈ w571448 A := by
    refine w888219.2 fun i => ?_
    have := w888219.1 hfA (i + 1)
    rwa [w771418, PowerSeries.coeff_succ_X_mul] at this
  obtain ⟨V, w320070, hV⟩ := w551767 A
  refine ⟨h, ?_, hfq ▸ w771418, fun τ => ?_⟩
  · have hh : qExpansion 1 h = V * (w912574 * qExpansion 1 h) := by
      rw [← mul_assoc, hV, one_mul]
    rw [hh]
    exact mul_mem w320070 hSA
  · have hτ : ModularForm.discriminant τ * h τ = f τ :=
      discriminant_mul_discriminantEquiv_apply (toCuspForm f w029106) τ
    have hfτ : f τ = g τ - c * E₄ τ ^ (3 * k) := by
      simp only [hf, E, sub_apply, _root_.smul_apply, coe_mcast, ModularForm.coe_pow,
        Pi.pow_apply, smul_eq_mul]
    linear_combination -hfτ - hτ

private lemma w657069 :
    PowerSeries.constantCoeff w912574 = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, w912574, PowerSeries.coeff_mk,
    zero_add, discriminant_qExpansion_coeff_one]

private lemma w236424 (A : Subring ℂ) (m : ℕ) :
    ∀ (g : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ)) (a : ℕ), qExpansion 1 g ∈ w571448 A →
      (∀ i < a, (qExpansion 1 g).coeff i = 0) → ∃ c : ℕ → ℂ, (∀ i, c i ∈ A) ∧
        (∀ i < a, c i = 0) ∧ c a = (qExpansion 1 g).coeff a ∧ (∀ i, m < i → c i = 0) ∧
        ∀ τ, g τ = ∑ i ∈ Finset.range (m + 1),
          c i * ModularForm.discriminant τ ^ i * E₄ τ ^ (3 * (m - i)) := by
  induction m with
  | zero =>
    intro g a hg ha
    obtain ⟨h, -, hq, hτ⟩ := w086746 g hg
    have w579418 : ⇑h = 0 := levelOne_neg_weight_eq_zero (by norm_num) h
    have w751579 : ∀ i, i ≠ 0 → (qExpansion 1 g).coeff i = 0 := by
      intro i hi
      have := congrArg (PowerSeries.coeff i) hq
      simpa [w579418, qExpansion_zero, PowerSeries.coeff_one, hi] using this
    refine ⟨fun i => if i = 0 then (qExpansion 1 g).coeff 0 else 0, fun i => ?_, fun i hi => ?_, ?_,
      fun i hi => ?_, fun τ => ?_⟩
    · dsimp only
      split_ifs
      exacts [w888219.1 hg 0, zero_mem _]
    · dsimp only
      split_ifs with h0
      · subst h0
        exact ha 0 hi
      · rfl
    · dsimp only
      split_ifs with h0
      · rw [h0]
      · exact (w751579 a h0).symm
    · simp [show i ≠ 0 by omega]
    · simp [hτ, w579418]
  | succ m ih =>
    intro g a hg ha
    obtain ⟨h, w147219, hq, hτ⟩ := w086746 g hg
    have hlead : (∀ i < a - 1, (qExpansion 1 h).coeff i = 0) ∧
        (0 < a → (qExpansion 1 h).coeff (a - 1) = (qExpansion 1 g).coeff a) := by
      rcases Nat.eq_zero_or_pos a with rfl | ha0
      · exact ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun h0 => absurd h0 (lt_irrefl 0)⟩
      obtain ⟨V, -, hV⟩ := w551767 A
      have hV0 : PowerSeries.constantCoeff V = 1 := by
        have := congrArg PowerSeries.constantCoeff hV
        rwa [map_mul, w657069, mul_one, map_one] at this
      have hshift : ∀ j, (w912574 * qExpansion 1 h).coeff j =
          (qExpansion 1 g).coeff (j + 1) := by
        intro j
        have := congrArg (PowerSeries.coeff (j + 1)) hq
        rw [PowerSeries.coeff_succ_X_mul, map_sub, PowerSeries.coeff_smul, ha 0 ha0, zero_smul,
          sub_zero] at this
        exact this.symm
      have w137697 := w370635 hV0 (a := a - 1) fun j hj => by
        rw [hshift]
        exact ha (j + 1) (by omega)
      rw [← mul_assoc, hV, one_mul] at w137697
      refine ⟨w137697.1, fun _ => ?_⟩
      rw [w137697.2, hshift, Nat.sub_add_cancel ha0]
    obtain ⟨c', w970366, hc0, hca, w672386, w520223⟩ :=
      ih (ModularForm.mcast (by push_cast; ring) h) (a - 1) w147219 hlead.1
    obtain ⟨c, hc⟩ : ∃ c : ℕ → ℂ, c = fun i => if i = 0 then (qExpansion 1 g).coeff 0 else c' (i - 1) :=
      ⟨_, rfl⟩
    have w707544 : c 0 = (qExpansion 1 g).coeff 0 := by simp [hc]
    have w452743 : ∀ i, c (i + 1) = c' i := by simp [hc]
    refine ⟨c, fun i => ?_, fun i hi => ?_, ?_, fun i hi => ?_, fun τ => ?_⟩
    · rcases i with _ | i
      · rw [w707544]
        exact w888219.1 hg 0
      · rw [w452743]
        exact w970366 i
    · rcases i with _ | i
      · rw [w707544]
        exact ha 0 hi
      · rw [w452743]
        exact hc0 i (by omega)
    · rcases a with _ | a
      · exact w707544
      · have hlast := hlead.2 (Nat.succ_pos a)
        simp only [Nat.add_sub_cancel] at hca hlast
        rw [w452743, hca]
        exact hlast
    · obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [w452743]
      exact w672386 i (by omega)
    · have hh : h τ = _ := w520223 τ
      rw [hτ, hh, Finset.mul_sum,
        Finset.sum_range_succ' (fun i => c i * ModularForm.discriminant τ ^ i * E₄ τ ^ (3 * (m + 1 - i)))]
      simp only [w452743, w707544, Nat.add_sub_add_right, Nat.sub_zero, pow_zero, mul_one]
      rw [add_comm]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring

theorem w715944 : w984305 := fun A m a g hA ha =>
  w236424 A m g a (w888219.2 hA) ha

end w387988
