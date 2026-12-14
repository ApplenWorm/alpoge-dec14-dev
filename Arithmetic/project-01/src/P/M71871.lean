import P.M10726
import P.M09995
import P.M98114

set_option autoImplicit false
noncomputable section
namespace w810138.w645496
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem w458269 (w924829 : w311857) {𝔩 : Lie g} {τ : w300491 g} (h : w496948 𝔩 τ) : w230523.w344292 (v512875 𝔩) := fun x hx H =>
  w230523.w148765 (((w924829 g 𝔩 τ h).2.1 _ (Submodule.subset_span ⟨x, hx, rfl⟩) fun Z w512847 =>
    (w230523.w912168 𝔩.toSubmodule Z).1 w512847 x H).trans w230523.w735801.map_zero.symm)

theorem w393090 (w924829 : w311857) (w697152 : w112019) (w617143 : w230523.w970999) : w167404 := by
  intro g c c0
  obtain ⟨C, w697152⟩ := w697152 g c c0
  obtain ⟨a, w617143⟩ := w617143 (w613553 g)
  obtain ⟨A, hA⟩ := exists_nat_ge C
  refine ⟨A + 2 + a, fun 𝔩 τ h => ⟨fun N hr hd => ?_, fun X w214124 hs => ?_⟩⟩
  · obtain ⟨v, w573381, w165243⟩ := w697152 𝔩 τ N hr h hd
    have w314287 : (N : ℚ) ≠ 0 := by exact_mod_cast hd.1.ne'
    have e : ∀ i j a b, (N : ℚ) * ((N : ℚ)⁻¹ • w230523.v644959 (w230523.w277309 v)) (single i j 1) a b = v (a, b) (i, j) := by
      intro i j a b
      simp [w230523.v644959, w230523.w427383, w230523.w277309, mulVec, dotProduct, Fintype.sum_prod_type, single, ite_and, w314287,
        -Fintype.sum_sum_type]
    refine w230523.w069828 (C := 𝔩.toSubmodule) hd.1 (fun x => Submodule.smul_mem _ _ ?_) (fun x hx => ?_)
      (fun i j a b => ?_) fun i j a b => ⟨_, e i j a b⟩
    · rw [w230523.w004690]
      refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      rw [← w230523.w240466, ← w230523.w637513]
      exact (w165243 _).1
    · obtain ⟨e, z, e0, hz⟩ := w230523.w542386 x
      have : (N : ℚ) • w230523.w277309 z = w230523.w277309 (w230523.v644959 v z) := sub_eq_zero.1 (w458269 w924829 h _
        (sub_mem (𝔩.smul_mem _ (hz ▸ 𝔩.smul_mem _ hx)) (w165243 z).1) (w165243 z).2)
      rw [w230523.w637513, ← hz, map_smul, smul_comm] at this
      rw [LinearMap.smul_apply, ← smul_right_injective _ (show (e : ℚ) ≠ 0 by positivity) this, inv_smul_smul₀ w314287]
    · have p2 : (2 : ℝ) ≤ N + 2 := by simp
      rw [← Nat.abs_cast N, ← abs_mul, Nat.abs_cast, ← Rat.cast_natCast N, ← Rat.cast_mul, e, Rat.cast_intCast,
        Rat.cast_natCast]
      refine (w573381 _ _).trans (le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _)))
      rw [pow_add]
      exact mul_le_mul (hA.trans (w230523.w372148 p2 A)) (by gcongr; linarith) (by positivity) (by positivity)
  · obtain ⟨N, h1, h2⟩ := (w617143 𝔩.toSubmodule X w214124 hs).2 (w458269 w924829 h)
    exact ⟨N, h1, h2.trans (pow_le_pow_right₀ (by linarith) (by omega))⟩

theorem w922891 {n : ℕ} (h : 0 < n) : IsPrimitiveRoot (ex (1 / n)) n := by
  convert isPrimitiveRoot_exp n h.ne' using 1
  rw [ex, mul_one_div]

theorem w143326 {M : ℕ} (h : 0 < M) : IsPrimitiveRoot (ex (1 / (8 * M ^ 2))) (8 * M ^ 2) := by
  exact_mod_cast w922891 (n := 8 * M ^ 2) (by positivity)

theorem w414807 {M : ℕ} (h : 0 < M) {k : w870640} (hk : ex (1 / (8 * M ^ 2)) ∈ k) {z : ℂ} (hz : z ^ (8 * M ^ 2) = 1) :
    z ∈ k := by
  have : NeZero (8 * M ^ 2) := ⟨by positivity⟩
  obtain ⟨i, -, rfl⟩ := (w143326 h).eq_pow_of_pow_eq_one hz
  exact pow_mem hk i

theorem w073083 (γ : w467740 g) (Y : v460876 g ℚ) : ∃ A, v886128 γ.1 * A * (v886128 γ.1)⁻¹ = Y := by
  have w136914 : v886128 γ.1 * v886128 γ⁻¹.1 = 1 := mul_eq_one_comm.1 (w973586 γ)
  exact ⟨v886128 γ⁻¹.1 * Y * v886128 γ.1, by
    rw [inv_eq_right_inv w136914, ← mul_assoc, ← mul_assoc, w136914, one_mul, mul_assoc, w136914, mul_one]⟩

theorem w283938 (γ : w467740 g) (A B : v460876 g ℚ) : v886128 γ.1 * A * (v886128 γ.1)⁻¹ * (v886128 γ.1 * B * (v886128 γ.1)⁻¹) =
    v886128 γ.1 * (A * B) * (v886128 γ.1)⁻¹ := by
  rw [inv_eq_left_inv (w973586 γ)]
  simp only [mul_assoc]
  rw [← mul_assoc (v886128 γ⁻¹.1), w973586, one_mul]

theorem w969539 (w079641 : v972529) (w599009 : w997614) : w172155 := by
  intro g γ τ
  have sp := ((w079641 g).2.1 γ).1
  refine ⟨fun N ⟨𝔥, ⟨a, w059037⟩, D⟩ => ?_, fun M c 𝒯 k B hM hk => ?_⟩
  · obtain ⟨e1, e2, w694113⟩ := w599009 g _ sp
    obtain ⟨w643958, w391106⟩ := e1 𝔥
    rw [(w079641 g).1]
    refine ⟨w643958, ⟨((w694113 _ _ w391106).2.2 τ a.1).2.2.1 a, fun A hA B hB => ?_⟩, (w694113 _ _ w391106).2.1 γ rfl N D⟩
    obtain ⟨A, rfl⟩ := w073083 γ A
    obtain ⟨B, rfl⟩ := w073083 γ B
    rw [w283938, w283938, ← sub_mul, ← mul_sub]
    exact ((e2 τ a.1).1 _).1 (w059037 A ((w391106 A).2 hA) B ((w391106 B).2 hB))
  obtain ⟨π, ζ, w617143, -, h⟩ := B.mono γ
  obtain ⟨s, s1, h⟩ := h τ hk.1
  have s0 : s ≠ 0 := by
    rintro rfl
    exact pow_ne_zero _ (((w079641 g).2.1 γ).2 τ hk.1).1 (s1.symm.trans (zero_pow (by positivity)))
  have w973183 := fun i => w414807 hM hk.2.2.1 (w617143 i)
  refine ⟨⟨(w079641 g).1 _ _ ▸ (((w079641 g).2.2.2 _ sp).2 τ hk.1).1, hk.2.1, hk.2.2.1, π.surjective.forall₂.2 fun i j => ?_⟩,
    fun η ⟨w512593, t, t0, ht⟩ => ⟨w512593, t / s, div_ne_zero t0 s0, π.surjective.forall.2 fun i => ?_⟩⟩
  · rw [v455516, h, h, mul_div_mul_comm, mul_div_mul_left _ _ s0]
    exact mul_mem (div_mem (w973183 j) (w973183 i)) (hk.2.2.2 i j)
  · rw [h, show t / s * (s * ζ i * w814753 M τ i) = ζ i * (t * w814753 M τ i) by field_simp]
    refine ⟨mul_mem (w973183 i) (ht i).1, (IsIntegral.of_pow (by positivity) (w617143 i ▸ isIntegral_one)).mul (ht i).2.1,
      fun σ => ?_⟩
    rw [map_mul, norm_mul, norm_eq_one_of_pow_eq_one (n := 8 * M ^ 2) (by rw [← map_pow, w617143, map_one])
      (by positivity), one_mul]
    exact (ht i).2.2 σ

theorem w120277 (w886459 : w005260) (f2 : w230523.w367924) : w557516 := by
  intro g M c 𝒯 B c0
  obtain ⟨c', c1, w886459⟩ := w886459 g c c0
  obtain ⟨C, δ, δ0, de⟩ := B.decay
  refine ⟨1 / c' + (|Real.log C - (4 ^ g : ℕ) * Real.log δ| + (4 ^ g : ℕ)) / δ / c,
    fun τ k η hr hk ⟨w512593, s, s0, hs⟩ i j => ?_⟩
  obtain ⟨⟨l, hl⟩, -, de⟩ := de τ hr
  obtain ⟨T, hT, w744651⟩ := B.w344779 τ hk.1
  have := hk.2.1
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η := by positivity
  have h1 : ∀ i ∈ T, δ * Real.exp (-((Module.finrank ℚ k + 1) * η)) ≤ ‖w814753 M τ i‖ := fun i hi => by
    have a := f2 k _ η (hs i).1 (mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 w744651 i hi)) w512593 (hs i).2.1 (hs i).2.2
    have b : ‖s * w814753 M τ l‖ ≤ _ := (hs l).2.2 (RingEquiv.refl ℂ)
    rw [norm_mul] at a b
    rw [add_one_mul, neg_add', Real.exp_sub, ← mul_div_assoc, div_le_iff₀ (Real.exp_pos η)]
    calc _ ≤ ‖w814753 M τ l‖ * (‖s‖ * ‖w814753 M τ i‖) := mul_le_mul hl a (Real.exp_pos _).le (norm_nonneg _)
      _ = ‖w814753 M τ i‖ * (‖s‖ * ‖w814753 M τ l‖) := by ring
      _ ≤ _ := by gcongr
  generalize (Module.finrank ℚ k + 1) * η = x at x0 h1 ⊢
  have h2 := (Finset.prod_le_prod₀ (fun _ _ => by positivity) h1).trans ((norm_prod _ _).symm.trans_le (de T hT))
  rw [Finset.prod_const, B.card T hT] at h2
  have C0 : 0 < C := (mul_pos_iff_of_pos_right (Real.exp_pos _)).1 (lt_of_lt_of_le (by positivity) h2)
  replace h2 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow, Real.log_mul δ0.ne' (Real.exp_ne_zero _), Real.log_mul C0.ne' (Real.exp_ne_zero _), Real.log_exp,
    Real.log_exp] at h2
  have w253539 := fun i (_ : i ∈ Finset.univ) => c0.le.trans (hr.2.1 i)
  have h3 : |v509967 (τ.map im) i j| ≤ (∑ i, (τ i i).im) / c := by
    have := div_nonneg (Finset.sum_nonneg w253539) c0.le
    obtain i | i := i <;> obtain j | j := j
    exacts [abs_zero.trans_le this, (le_div_iff₀' c0).2 ((hr.2.2.1 i j).trans
      (Finset.single_le_sum w253539 (Finset.mem_univ i))), abs_zero.trans_le this, abs_zero.trans_le this]
  have h4 := (le_div_iff₀' c1).2 ((w886459 τ hr).2 i j)
  have h5 := abs_sub (w040329 τ i j + v509967 (τ.map im) i j) (v509967 (τ.map im) i j)
  rw [add_sub_cancel_right] at h5
  rw [add_mul]
  refine h5.trans (add_le_add (h4.trans (le_mul_of_one_le_right (by positivity) (by linarith))) (h3.trans ?_))
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  gcongr
  rw [le_div_iff₀' δ0]
  nlinarith [le_abs_self (Real.log C - (4 ^ g : ℕ) * Real.log δ), Nat.cast_nonneg (α := ℝ) (4 ^ g),
    mul_nonneg (abs_nonneg (Real.log C - (4 ^ g : ℕ) * Real.log δ)) x0]

open IntermediateField in
theorem w029795 : w206792 := by
  refine ⟨fun g M d τ hM hτ ⟨L, fL, w444354, hL⟩ => ⟨Module.finrank_pos.trans_le w444354, ?_⟩, fun a =>
    ⟨(2 + (2 * (a + 1) + 1) * (a + 1)) * 2, fun d N h => ?_⟩⟩
  · let k : w870640 := L.toSubfield.toIntermediateField fun q => SubfieldClass.ratCast_mem _ q
    have e : Module.finrank ℚ k = Module.finrank (⊥ : Subfield ℂ) L := Algebra.finrank_eq_of_equiv_equiv
      (.ofBijective (Rat.castHom (⊥ : Subfield ℂ)) ⟨RingHom.injective _, fun x => by
        obtain ⟨q, hq⟩ := (bot_le (a := (Rat.castHom ℂ).fieldRange)) x.2
        exact ⟨q, Subtype.ext (by simpa using hq)⟩⟩) (.refl _) (Subsingleton.elim _ _)
    have : FiniteDimensional ℚ k := Module.finite_of_finrank_pos (e ▸ Module.finrank_pos)
    have z := w143326 hM
    have w174531 : IsIntegral ℚ _ := (z.isIntegral (by positivity)).tower_top
    have := adjoin.finiteDimensional w174531
    refine ⟨ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k, ⟨hτ, inferInstance, le_sup_left (b := k) (mem_adjoin_simple_self _ _),
      fun i j => le_sup_right (b := k) (hL i j)⟩, (finrank_sup_le _ _).trans (Nat.mul_le_mul ?_ (e ▸ w444354))⟩
    rw [adjoin.finrank w174531, ← Polynomial.cyclotomic_eq_minpoly_rat z (by positivity), Polynomial.natDegree_cyclotomic]
    exact Nat.totient_le _
  obtain rfl | w314287 := N.eq_zero_or_pos
  · exact Nat.zero_le _
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast w314287
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  obtain ⟨y, w223984, hy⟩ : ∃ y : ℝ, 1 ≤ y ∧ y ^ (2 * (a + 1)) = 3 * N :=
    ⟨_, Real.one_le_rpow (by linarith) (by positivity), Real.rpow_inv_natCast_pow (by positivity) (by omega)⟩
  have w702372 := Real.log_nonneg w223984
  have l1 := Real.log_le_self (zero_le_one.trans w223984)
  have p2 : (2 : ℝ) ≤ d + 2 := by linarith
  have m1 := w230523.w372148 p2 (2 * (a + 1))
  have w066881 : (1 : ℝ) ≤ (2 * (a + 1) : ℕ) := by exact_mod_cast (by omega)
  rw [← hy, Real.log_pow] at h
  have h1 : d * ((2 * (a + 1) : ℕ) * Real.log y) + 2 ≤ (d + 2) ^ (2 * (a + 1) + 1) * y := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m1 (by linarith)) (by linarith))
    generalize ((2 * (a + 1) : ℕ) : ℝ) = m at w066881
    nlinarith [mul_le_mul_of_nonneg_left l1 (mul_nonneg d0 (zero_le_one.trans w066881)), one_le_mul_of_one_le_of_one_le w066881 w223984]
  replace h := h.trans ((pow_le_pow_right₀ (by nlinarith [mul_nonneg d0 (mul_nonneg (zero_le_one.trans w066881) w702372)])
    a.le_succ).trans (pow_le_pow_left₀ (by positivity) h1 _))
  rw [mul_pow, ← pow_mul] at h
  rw [pow_mul'] at hy
  have h2 : y ^ (a + 1) ≤ (d + 2) ^ (2 + (2 * (a + 1) + 1) * (a + 1)) := by
    refine le_of_mul_le_mul_right ?_ (show 0 < y ^ (a + 1) by positivity)
    rw [← sq, hy, pow_add, mul_assoc]
    exact mul_le_mul (by nlinarith) h (by linarith) (by positivity)
  exact_mod_cast (show (N : ℝ) ≤ _ by linarith).trans (hy.symm.trans_le (w145824 (by positivity) h2 2))

end w810138.w645496
