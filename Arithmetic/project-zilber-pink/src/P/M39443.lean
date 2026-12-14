import P.M82845
import P.M34702
set_option autoImplicit false
noncomputable section
namespace w228282.w642562.w641763
open Matrix Complex w810138 Filter Topology Metric
open w810138.w468798 (w541248 sym w624951 w177209 w990159 w154094 w919917)
open w810138.w527224 (w488775 w901829 w175802 v393366 w889322 v968609 Eqv w419497)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open w810138.w527224.G

theorem w546767 (c₀ p : ℕ) : ∃ m c : ℕ, ∀ Y Z R : ℝ, 2 ≤ Y → Y ≤ Z → Real.exp (-Y) ≤ R → ∃ Q J : ℕ, 0 < Q ∧ J ≤ Q ∧
    (∀ j < J, (j : ℝ) / Q ≤ R / 18) ∧ (Y + Real.log Q) ^ c₀ ≤ Z ^ c ∧ (Y + Real.log Q) ^ c₀ ≤ Real.exp Z ^ (m + 1) ∧
    (Real.exp Z ^ (m + 1)) ^ p * Real.exp Z ≤ J := by
  obtain ⟨k, hk⟩ := w527224.w180132 (c₀ * p) (c₀ * p + p + 7)
  obtain ⟨D, hD⟩ : ∃ D, D = ((k + 1) * c₀ + 1) * p + 1 := ⟨_, rfl⟩
  have w866059 : (D + 6 : ℝ) ≤ 2 ^ k := by
    have : D + 6 ≤ 2 ^ k := le_trans (le_of_eq (by rw [hD]; ring)) hk
    exact_mod_cast this
  obtain ⟨c, hc⟩ := w021302 ((D + 6) ^ c₀) c₀
  refine ⟨(k + 1) * c₀, c, fun Y Z R hY w079372 w462446 => ?_⟩
  have hR : 0 < R := (Real.exp_pos _).trans_le w462446
  set E := Real.exp Z with w745764
  have w459613 : Z + 1 ≤ E := Real.add_one_le_exp Z
  have w400209 : 1 ≤ E := by linarith
  have hYE : Real.exp Y ≤ E := Real.exp_le_exp.2 w079372
  set q := ⌈18 * E⌉₊ with hq
  set J := ⌈E ^ D⌉₊ with w513829
  have w087246 : 18 * E ≤ q := Nat.le_ceil _
  have q0 : 0 < q := Nat.ceil_pos.2 (by positivity)
  have w847787 : 0 < J := Nat.ceil_pos.2 (by positivity)
  have w307765 : (0 : ℝ) < (q * J : ℕ) := by exact_mod_cast mul_pos q0 w847787
  have hQ : Real.log (q * J : ℕ) ≤ (D + 5) * Z := by
    have w105579 : (q : ℝ) ≤ E ^ 4 := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ 18 * E by positivity)).le
      have h4 : (3 : ℝ) ^ 3 ≤ E ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      rw [pow_succ]
      nlinarith
    have w153466 : (J : ℝ) ≤ E ^ (D + 1) := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ E ^ D by positivity)).le
      have h4 : 1 ≤ E ^ D := one_le_pow₀ w400209
      rw [pow_succ]
      nlinarith
    rw [Real.log_le_iff_le_exp w307765, show (D + 5 : ℝ) = (4 + (D + 1) : ℕ) by push_cast; ring, Real.exp_nat_mul,
      pow_add, Nat.cast_mul]
    exact mul_le_mul w105579 w153466 (Nat.cast_nonneg _) (by positivity)
  have w560602 : (Y + Real.log (q * J : ℕ)) ^ c₀ ≤ ((D + 6) * Z) ^ c₀ :=
    pow_le_pow_left₀ (add_nonneg (by linarith) (Real.log_natCast_nonneg _)) (by linarith) _
  refine ⟨q * J, J, mul_pos q0 w847787, Nat.le_mul_of_pos_left J q0, fun j hj => ?_, w560602.trans ?_, w560602.trans ?_, ?_⟩
  · have h4 : 1 ≤ R * E := by
      have : Real.exp (-Y) * Real.exp Y = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      exact this.ge.trans (mul_le_mul w462446 hYE (Real.exp_pos _).le hR.le)
    have h5 : (j : ℝ) ≤ J := by exact_mod_cast hj.le
    rw [div_le_iff₀ w307765, Nat.cast_mul, ← mul_assoc]
    refine h5.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) ?_)
    nlinarith
  · rw [mul_pow]
    exact hc Z (by linarith)
  · refine le_trans ?_ (pow_le_pow_right₀ w400209 (Nat.le_succ _))
    rw [pow_mul]
    refine pow_le_pow_left₀ (mul_nonneg (by positivity) (by linarith)) ?_ _
    rw [pow_succ]
    exact mul_le_mul (w866059.trans (pow_le_pow_left₀ zero_le_two (by linarith) k)) (by linarith) (by linarith)
      (by positivity)
  · rw [← pow_mul, ← pow_succ, ← hD]
    exact Nat.le_ceil _

theorem w799569 {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {N N' : ℕ} (h : w591806 U N) (hN : N ≤ N') : w591806 U N' :=
  h.trans (Submodule.span_mono fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (by exact_mod_cast hN), c⟩)
theorem w420888.mono {N N' q v₀ s₀ 𝔥 B L} {𝔮 : Lie (g + r)} (h : w420888 N q v₀ s₀ 𝔥 B L 𝔮) (hN : N ≤ N') :
    w420888 N' q v₀ s₀ 𝔥 B L 𝔮 := by
  obtain ⟨a1, a2, a3, w560602, w531508, w142267, a7, w955566, w595379, w506672⟩ := h
  exact ⟨a1, a2.trans hN, a3, fun i j => (w560602 i j).trans (by exact_mod_cast hN),
    fun i j => (w531508 i j).trans (by exact_mod_cast hN), w142267, a7, w799569 w955566 hN, w799569 w595379 hN, w799569 w506672 hN⟩
theorem w147106 (w367541 : w468798.w153466) (w030712 : w468798.w710860) {G : ℕ} {a : w901829 G} (h : a.v014755) (γ : w467740 G) : (a.map (w177209 γ)).v014755 :=
  ⟨h.1, ((w030712 G).2.2 γ).1.comp h.2.1 h.2.2, fun _ ht => ((w367541 G).2.2.2 γ _ (h.2.2 ht)).2.1⟩

theorem w897569 (w066881 : w867821) (w399601 : w573018) (w605206 : w537219) (ms : w414082) (g r : ℕ) (c : ℝ) (hc : 0 < c) : ∃ e : ℕ,
    ∀ (𝔩 : Lie (g + r)) T N, w869835 c T → w228282.w496948 𝔩 T → w228282.w668408 𝔩 T → w117227 𝔩 N →
      ∃ q v₀ s₀ 𝔥 U L, w420888 ((N + 2) ^ e) q v₀ s₀ 𝔥 U L 𝔩 := by
  obtain ⟨e, he⟩ := ms g r c hc
  refine ⟨e, fun 𝔩 T N h1 h2 h3 h4 => ?_⟩
  obtain ⟨q, v₀, s₀, w431854, a1, a2, a3, w560602, w531508, w142267, a7, w955566, w595379, w506672, w970436⟩ := he 𝔩 T N h1 h2 h4
  have hα : v879467 (v453658 1 (w733864 q v₀) (w733864 q s₀)) := (((w066881 g r).1 ℚ).1 _).2 ⟨1, one_mem _, _, _, (a3.map _).smul _, rfl⟩
  have hu : IsUnit (v453658 1 (w733864 q v₀) (w733864 q s₀)).det := SymplecticGroup.symplectic_det hα.1
  have w606059 : w810138.w773707 (v453658 1 (w733864 q v₀) (w733864 q s₀)) w431854 𝔩 := w142267
  have w747348 := (((w399601 g r _ (w399601 g r _ hα).1).2.2.2 𝔩 w431854 fun A => by
    rw [w606059, nonsing_inv_nonsing_inv _ hu, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hu,
      Matrix.one_mul, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]).2.2 T h1.1).2.1 h3
  obtain ⟨w583709, -, w462446, -⟩ := (w605206 g r T h1.1).2.2.1 w431854 w747348.2.1 a7
  exact ⟨q, v₀, s₀, _, _, _, a1, a2, a3, fun i j => by exact_mod_cast w560602 i j, fun i j => by exact_mod_cast w531508 i j, w583709,
    w462446 (w955566 h3) ▸ w606059, w595379, w506672, w970436⟩

theorem w646523 (red : w883958) (w367541 : w468798.w153466) (w030712 : w468798.w710860) (w158765 : w527224.w758923) (w180622 : w527224.w231960) (w066881 : w867821) (w894543 : w907858) (w743280 : w008834)
    (w399601 : w573018) (w605206 : w537219) (ms : w414082) (w194719 : w583561) (w375114 : w675701) (w744003 : w506671) (w798515 : w568173) (w361913 : w008321) : w445497 := by
  classical
  intro g r c₀
  obtain ⟨c, hc, w418967⟩ := red g
  obtain ⟨_, -, hE⟩ := w180622 (g + r)
  obtain ⟨w010438, hB⟩ := w375114 g r
  obtain ⟨w316332, hR⟩ := w744003 g r c hc
  obtain ⟨w717726, hM⟩ := w897569 w066881 w399601 w605206 ms g r c hc
  obtain ⟨e, s1, s2⟩ := w798515 g r
  obtain ⟨w164545, hC⟩ := w361913 (w613553 (g + r)) (w613553 (g + r))
  obtain ⟨a1, w350689⟩ : ∃ a, a = 2 * (w010438 + 1) * w316332 + 2 * w717726 := ⟨_, rfl⟩
  obtain ⟨a3, w773225⟩ : ∃ a, a = ((a1 + 1 + 2) * (e + 1) + 2) * (e + 1) := ⟨_, rfl⟩
  obtain ⟨m, c1, hp⟩ := w546767 c₀ ((a3 + 2) * w164545)
  obtain ⟨c2, h2⟩ := w021302 (((m + 1) * a3 : ℕ) : ℝ) 1
  refine ⟨c1 + c2, fun Γ _ ρ π 𝒯 A a lam Y Z δ D hδ hb w079372 => ?_⟩
  obtain ⟨w747348, w583709, w462446⟩ := D.base
  have hY := D.two
  have w081952 : 1 ≤ Z := by linarith
  obtain ⟨Q, J, q0, w087246, ht, w105579, w358612, w862949⟩ := hp Y Z a.R hY w079372 w462446
  have w459613 := Real.add_one_le_exp Z
  have x1 : Real.exp Z ≤ Real.exp Z ^ (m + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have w838305 : (Real.exp Z ^ (m + 1)) ^ a3 ≤ Real.exp (Z ^ (c1 + c2)) := by
    rw [← pow_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
    have := h2 Z (by linarith)
    rw [pow_one] at this
    exact this.trans (pow_le_pow_right₀ w081952 (by omega))
  generalize Real.exp Z ^ (m + 1) = X at w358612 w862949 x1 w838305
  have hX : 2 ≤ X := by linarith
  have hYX : Real.exp Y ≤ X := (Real.exp_le_exp.2 w079372).trans x1
  have st : ∀ (N k l : ℕ), (N : ℝ) ≤ X ^ k → (((N + 2) ^ l : ℕ) : ℝ) ≤ X ^ ((k + 2) * l) := fun N k l h => by
    have h1 : 1 ≤ X ^ k := one_le_pow₀ (by linarith)
    have h2 := w824374 hX k
    have h3 := w824374 hX (k + 1)
    push_cast
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith) l
  have w872992 : ∀ N : ℕ, N ≤ (N + 2) ^ (e + 1) ∧ (N + 2) ^ e ≤ (N + 2) ^ (e + 1) := fun N =>
    ⟨(Nat.le_add_right N 2).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _), Nat.pow_le_pow_right (by omega) (by omega)⟩
  obtain ⟨w966260, n1, w570428⟩ : ∃ N : ℕ, X ^ a1 ≤ N ∧ (N : ℝ) ≤ X ^ (a1 + 1) :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans
      (le_trans (by linarith [one_le_pow₀ (n := a1) (show (1 : ℝ) ≤ X by linarith)]) (w824374 hX a1))⟩
  have w074350 := st _ _ (e + 1) (st w966260 _ (e + 1) w570428)
  rw [← w773225] at w074350
  have w809400 := (w872992 w966260).1
  have w888237 := (w872992 ((w966260 + 2) ^ (e + 1))).1
  have hnm : ∀ j : ℕ, ‖(j : ℂ) / Q - a.c‖ = (j : ℝ) / Q := fun j => by
    rw [w583709, sub_zero, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have key : ∀ j < J, w905812 lam (a.β (j / Q)) ∈ 𝒯 ∧
      w591806 (w902915 ⊥ (v089970 δ.1 (w905812 lam (a.β (j / Q))))).toSubmodule (((w966260 + 2) ^ (e + 1) + 2) ^ (e + 1)) ∧
      ∃ (N : ℕ) (γ : w467740 (g + r)), (N : ℝ) ≤ Z ^ (c1 + c2) ∧ w117227 (w902915 ⊥ (w905812 lam (a.β (j / Q)))) N ∧ w419489 γ ∧ w488775 w966260 γ.1 ∧
        w488775 w966260 γ⁻¹.1 ∧ ∃ q v₀ s₀ 𝔥 U L, w420888 w966260 q v₀ s₀ 𝔥 U L (w902915 ⊥ (v089970 γ.1 (v089970 δ.1 (w905812 lam (a.β (j / Q)))))) := by
    intro j hj
    have t1 := ht j hj
    have t0 : 0 ≤ (j : ℝ) / Q := by positivity
    have w221876 := w747348.1
    obtain ⟨m1, N, w934913, w491136⟩ := D.w596958 j Q q0 (hj.le.trans w087246) (by linarith)
    have hball : (j : ℂ) / Q ∈ ball a.c a.R := by rw [mem_ball, dist_eq_norm, hnm]; linarith
    have ok := w147106 w367541 w030712 w747348 δ
    have e1 : Eqv ((a.R + ‖(j : ℂ) / Q - a.c‖) / (a.R - ‖(j : ℂ) / Q - a.c‖)) (sym (w177209 δ (a.β a.c)))
      (sym (w177209 δ (a.β (j / Q)))) := w158765 _ _ ok _ hball
    have w579066 : sym (w177209 δ (a.β a.c)) ∈ w499241 _ := ok.2.2 (mem_ball_self w221876)
    have w247127 : w177209 δ (a.β (j / Q)) ∈ w624951 _ := ok.2.2 hball
    rw [hnm] at e1
    have e2 := ((hE _ w579066).2.2.2 _ w247127).2
    have w694113 := (e2 2 one_le_two ((e2 _ (by rw [le_div_iff₀ (by linarith)]; linarith) e1).2.1 2 (by
      rw [div_le_iff₀ (by linarith)]; linarith))).2.2.2.2.1 _ (w583709 ▸ hb)
    have hX2 : 2 * X ≤ X ^ 2 := by nlinarith
    obtain ⟨u1, -, w780697⟩ := hB lam _ w247127
    have w991243 := (w780697 (X ^ 2) (by linarith) (by linarith [D.sz]) (w006661 w694113 (by linarith))).2
    rw [(hB lam _ (w747348.2.2 hball)).2.1 δ hδ] at u1 w991243
    obtain ⟨γ, hγ, hr⟩ := (w894543 g r).2.2.2.2.2.2 c w418967 _ u1
    have up : (X ^ 2) ^ w010438 ≤ (X ^ 2) ^ (w010438 + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
    obtain ⟨g1, g2⟩ := hR _ u1 γ ((X ^ 2) ^ (w010438 + 1))
      (le_trans (by linarith) (le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)))
      ⟨w006661 w991243.1 up, w006661 w991243.2.1 up, w006661 w991243.2.2 up⟩ hγ hr
    have w285731 : ((X ^ 2) ^ (w010438 + 1)) ^ w316332 ≤ w966260 := by
      rw [← pow_mul, ← pow_mul, ← mul_assoc]
      exact (pow_le_pow_right₀ (by linarith) (by omega)).trans n1
    have w630743 := (w194719 g r _ (D.mem m1)).2.2.2 δ hδ
    have w082772 := (w194719 g r _ u1).2.2.2 γ hγ
    have w617143 := ((w399601 g r _ ((w066881 g r).2.2.1 γ hγ).1).2.2.2 _ _ w082772).1 γ rfl N
      (((w399601 g r _ ((w066881 g r).2.2.1 δ hδ).1).2.2.2 _ _ w630743).1 δ rfl N w934913)
    have ad := (w194719 g r _ hr.1).1
    obtain ⟨q, v₀, s₀, 𝔥, U, L, hG⟩ := hM _ _ N hr (((w743280 g r).2.2 _ hr.1).2.2.1 _ ad).1 ad w617143
    have hG' := hG.mono (show (N + 2) ^ w717726 ≤ w966260 by
      have : ((N : ℝ) + 2) ^ w717726 ≤ w966260 := by
        refine le_trans ?_ ((pow_le_pow_right₀ (by linarith) (show 2 * w717726 ≤ a1 by omega)).trans n1)
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      exact_mod_cast this)
    have w905775 : (w966260 : ℝ) ≤ ((w966260 + 2) ^ (e + 1) : ℕ) := Nat.cast_le.2 w809400
    exact ⟨m1, w799569 (s2 _ γ _ _ (w006661 g1 (w285731.trans w905775)) (w006661 g2 (w285731.trans w905775)) w082772
      (w799569 (s1 _ _ _ _ _ _ _ _ hG') (w872992 w966260).2)) (w872992 _).2, N, γ,
      (w491136.trans w105579).trans (pow_le_pow_right₀ w081952 (by omega)), w934913, hγ, w006661 g1 w285731, w006661 g2 w285731, _, _, _, _, _, _, hG'⟩
  obtain ⟨𝒰, u1, w780697⟩ := (hC (((w966260 + 2) ^ (e + 1) + 2) ^ (e + 1))).1
  obtain ⟨W, -, hW⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to (s := Finset.range J)
    (f := fun j : ℕ => (w902915 ⊥ (v089970 δ.1 (w905812 lam (a.β (j / Q))))).toSubmodule) (t := 𝒰) (b := Real.exp Z)
    (fun j hj => w780697 _ (key j (Finset.mem_range.1 hj)).2.1) ⟨⊥, w780697 _ bot_le⟩ (by
      rw [Finset.card_range, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right ((Nat.cast_le.2 u1).trans (st _ _ w164545 w074350)) (Real.exp_pos _).le).trans w862949)
  obtain ⟨w271445, hj0⟩ := Finset.card_pos.1 (Nat.cast_pos.1 ((Real.exp_pos Z).trans_le hW))
  refine ⟨w902915 ⊥ (v089970 δ.1 (w905812 lam (a.β (w271445 / Q)))), Finset.map ⟨fun j : ℕ => (j : ℂ) / Q, fun i j h => by
    exact_mod_cast (div_left_inj' (Nat.cast_ne_zero.2 q0.ne')).1 h⟩ _, by rw [Finset.card_map]; exact hW, fun t h => ?_⟩
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 h
  obtain ⟨f1, f2⟩ := Finset.mem_filter.1 hj
  obtain ⟨w207706, w816711⟩ := Finset.mem_filter.1 hj0
  obtain ⟨w456038, -, N, γ, w475049, w303567, w824431, w353047, w629055, q, v₀, s₀, 𝔥, U, L, w839076⟩ := key j (Finset.mem_range.1 f1)
  have w383179 : (w966260 : ℝ) ≤ (((w966260 + 2) ^ (e + 1) + 2) ^ (e + 1) : ℕ) := Nat.cast_le.2 (w809400.trans w888237)
  exact ⟨by rw [mem_closedBall, dist_eq_norm]; exact (hnm j).trans_le (ht j (Finset.mem_range.1 f1)), w456038,
    LieSubalgebra.toSubmodule_injective (f2.trans w816711.symm), N, _, γ, w475049, w074350.trans w838305, w303567,
    (key w271445 (Finset.mem_range.1 w207706)).2.1, w824431, w006661 w353047 w383179, w006661 w629055 w383179, _, _, _, _, _, _, w839076.mono (w809400.trans w888237)⟩

end w228282.w642562.w641763
