import P.M19929
import P.M57956
import P.M49751
import P.M17474

set_option autoImplicit false
noncomputable section
namespace w810138.w645496
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra


theorem w023656 (w924829 : w311857) (w697152 : w299695.w568835) : w434455 := by
  intro g c c0 R₀ hR hκ hcR
  obtain ⟨C, A, w747348, hA, w697152⟩ : ∃ (C : ℝ) (A : ℕ), A ≤ w299695.E 12 R₀ ∧ C ≤ A ∧ w299695.w509102 g c C :=
    ⟨_, _, le_rfl, le_rfl, w697152 g c R₀ hR hκ c0 hcR⟩
  obtain ⟨a, w583709, w617143⟩ := w230523.Z.w267543 (w613553 g) _ (hR.E 1) (w299695.w079476 hR hκ)
  rw [w299695.w579519] at w583709
  refine ⟨A + 2 + a, w299695.v791119 (k := 12) hR (by have := w299695.up (k := 12) w583709; repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | exact w299695.w090616.v261820 (by with_reducible assumption) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775), fun 𝔩 τ h => ⟨fun N hr hd => ?_, fun X w214124 hs => ?_⟩⟩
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

theorem w398122 (f2 : w230523.w367924) {g M R₀ : ℕ} (G : w299695.w767388 g M R₀) : ∃ C : ℝ, C ≤ w299695.E 3 R₀ ∧ ∀ (τ : w300491 g) k η,
    v354052 (1 / N.v040221 g) τ → w231743 M k τ → v489348 M k τ η → ∀ i j, |w040329 τ i j| ≤ C * ((Module.finrank ℚ k + 1) * η + 1) := by
  obtain ⟨hR, hκ⟩ := w299695.w389216 G
  obtain ⟨c, C, δ, w382967, c0, hcR, B, -, C0, δ0, w747348, w583709, w462446, w810668, de⟩ := w299695.w222199 G
  rw [← w382967]
  obtain ⟨c', w623347, c1, w886459⟩ := w614009 g c c0 R₀ hR hκ hcR
  refine ⟨1 / c' + (|Real.log C - (4 ^ g : ℕ) * Real.log δ| + (4 ^ g : ℕ)) / δ / c, w299695.w117147 (k := 2) hR (by
    have := w299695.w003310 2 w747348; have := w299695.w003310 2 w583709; have := w299695.w003310 2 w462446; have := w299695.w003310 2 w810668
    have := w299695.w003310 2 hcR; have := w299695.w718892 2 hκ; repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | exact w299695.w090616.v261820 (by with_reducible assumption) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775),
    fun τ k η hr hk ⟨w512593, s, s0, hs⟩ i j => ?_⟩
  clear w747348 w583709 w462446 w810668 w623347 hcR hκ hR w382967 G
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

theorem w757744 (f2 : w230523.w367924) : w299695.w329725 := fun _ _ _ G τ k η h1 h2 h3 i j =>
  let ⟨_, b, H⟩ := w398122 f2 G
  (H τ k η h1 h2 h3 i j).trans (mul_le_mul_of_nonneg_right (w299695.w956890 b) (by have := h3.1; positivity))

theorem w449691 (a d N : ℕ) (h : (N : ℝ) ≤ (d * Real.log (3 * N) + 2) ^ a) :
    N ≤ (d + 2) ^ ((2 + (2 * (a + 1) + 1) * (a + 1)) * 2) := by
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

open w230523 in
theorem w908668 (w560602 : w347176) (d : w514288) (c2 : w230523.w817818) {g M : ℕ} {c' : ℝ} {𝒯 : Finset (Finset (w529675 g M))} (hM : 0 < M) (w258653 : 4 ∣ M)
    (B : Base g M c' 𝒯) (a1 : w818897 g M) (τ : w300491 g) (k : w870640) (σ : ℂ ≃+* ℂ) (hk : w231743 M k τ) (hσ : v050344 k σ) :
    ∃ u, w180751 σ τ τ u ∧ (w810138.w217070 4 (u 4) 1 ∨ w810138.w217070 4 (u 4) (-1)) := by
  obtain ⟨τ', u, mk, l, hu, hl⟩ := a1 σ τ hk.1
  have z : IsPrimitiveRoot (ex (1 / (2 * M ^ 2))) (2 * M ^ 2) := by
    exact_mod_cast w922891 (n := 2 * M ^ 2) (by positivity)
  rw [hσ _ (w414807 hM hk.2.2.1 ((z.pow_eq_one_iff_dvd _).2 ⟨4, by ring⟩)), w416358] at hl
  have dl := (z.zpow_eq_one_iff_dvd (l - 1)).1 (by
    rw [zpow_sub_one₀ (z.ne_zero (by positivity)), ← hl, mul_inv_cancel₀ (z.ne_zero (by positivity))])
  have u1 : w810138.w217070 (2 * M ^ 2) (u (2 * M ^ 2)) 1 := by
    rw [hu, ← fromBlocks_one]
    rintro (i | i) (j | j)
    · exact (dl.mul_right ((1 : Matrix _ _ ℤ) i j)).trans (dvd_of_eq (sub_one_mul _ _))
    all_goals simp [-fromBlocks_one]
  obtain ⟨κ, w269957, h⟩ := mk.val
  replace h : ∀ c, σ (w814753 M τ c) = κ * w814753 M τ' c := fun c => by
    have p := (c2 _ _ _ _ ((d g).2 τ' mk.tgt).1).1 M hM 0
    rw [w540329] at p
    rw [w991726 d hk.1, w991726 d mk.tgt, ← w698239 d hk.1, h M _ (by positivity) dvd_rfl, w698239 d mk.tgt, ← p, ← p]
    obtain ⟨m, hm⟩ := w343131.1 u1
    congr 2
    ext i
    rw [hm, add_mulVec, smul_mulVec, one_mulVec, v040221, v040221, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
      Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
  obtain ⟨T, hT, w744651⟩ := B.w344779 τ hk.1
  obtain ⟨c₀, hc⟩ := Finset.card_pos.1 (B.card T hT ▸ (by positivity) : 0 < T.card)
  have n0 := Finset.prod_ne_zero_iff.1 w744651 c₀ hc
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, rfl⟩ := B.sep τ' mk.tgt τ hk.1 ⟨κ * w814753 M τ c₀ / σ (w814753 M τ c₀), div_ne_zero (mul_ne_zero w269957 n0) n1, funext fun c => by
    have := hσ _ (hk.2.2.2 c₀ c)
    rw [v455516, map_div₀, h c, div_eq_div_iff n1 n0] at this
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  have w545248 := (B.w602365 γ hγ).imp (w628060 (w258653.mul_left 2)) (w628060 (w258653.mul_left 2))
  have w485701 : 4 ∣ 2 * M ^ 2 := (w258653.pow two_ne_zero).mul_left 2
  have u4 := (w205267.1 (mk.w555095 4 _ (by positivity) w485701)).trans (w205267.1 (w628060 w485701 u1))
  refine ⟨_, (w560602 g).1 σ _ _ _ _ _ _ mk ((w560602 g).2 γ τ' mk.tgt w545248), ?_⟩
  simpa only [w205267, map_mul, u4, map_one, mul_one] using w545248

end w810138.w645496
