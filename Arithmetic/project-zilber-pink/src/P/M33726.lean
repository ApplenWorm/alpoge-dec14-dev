import P.M39443
import P.M08433
import P.M21942
import P.M32906
set_option autoImplicit false
noncomputable section
namespace w228282.w642562.w641763
open Matrix Complex w810138 Filter Topology Metric
open w810138.w468798 (w541248 sym w624951 w177209 w990159 w154094 w919917)
open w810138.w527224 (w488775 w901829 w175802 v393366 w889322 v968609 Eqv w419497)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open w810138.w527224.G

def v747052 (γ : w467740 (g + r)) (γ₀ : w467740 g) : Prop := w419489 γ ∧ γ₀.1 = w769232 γ.1
section
variable (w079641 : v972529) (w066881 : w867821) {γ δ : w467740 (g + r)} {γ₀ δ₀ : w467740 g}
include w066881
theorem v747052.v989340 (h : v747052 γ γ₀) : ∃ b c, c.IsSymm ∧ v886128 γ.1 = v453658 (v886128 γ₀.1) b c := by
  obtain ⟨γ', h1, b, c, hc, e⟩ := (((w066881 g r).1 ℚ).1 _).1 ((w066881 g r).2.2.1 γ h.1).1
  have e1 : v886128 γ₀.1 = γ' := by
    rw [h.2, ← (((w066881 g r).1 ℚ).2.2 γ' h1 b c).1, ← e]
    rfl
  exact ⟨b, c, hc, e1 ▸ e⟩
theorem w193330 (h : w419489 γ) : ∃ γ₀, v747052 γ γ₀ :=
  let ⟨_, γ₀, _, _, e, _⟩ := (w066881 g r).2.2.1 γ h
  ⟨γ₀, h, e⟩
include w079641
theorem v747052.mul (h : v747052 γ γ₀) (h' : v747052 δ δ₀) : v747052 (γ * δ) (γ₀ * δ₀) := by
  obtain ⟨P, hP⟩ := (w066881 g r).2.1
  refine ⟨(hP _).1 (P.mul_mem ((hP _).2 h.1) ((hP _).2 h'.1)), Matrix.map_injective (Int.cast_injective (α := ℚ)) ?_⟩
  obtain ⟨b, c, -, e⟩ := h.v989340 w066881
  obtain ⟨b', c', -, e'⟩ := h'.v989340 w066881
  change v886128 (γ₀ * δ₀).1 = w769232 (v886128 (γ * δ).1)
  rw [w228282.w231131, w228282.w231131, e, e', (((w066881 g r).1 ℚ).2.2 _ ((w079641 g).2.1 γ₀).1 b c).2.1,
    (((w066881 g r).1 ℚ).2.2 _ (mul_mem ((w079641 g).2.1 γ₀).1 ((w079641 g).2.1 δ₀).1) _ _).1]
theorem v747052.v308409 (h : v747052 γ γ₀) : v747052 γ⁻¹ γ₀⁻¹ := by
  obtain ⟨P, hP⟩ := (w066881 g r).2.1
  obtain ⟨γ', h'⟩ := w193330 w066881 ((hP _).1 (P.inv_mem ((hP _).2 h.1)))
  have e := (h'.mul w079641 w066881 h).2
  rw [inv_mul_cancel] at e
  have e1 : γ' * γ₀ = 1 := Subtype.ext (e.trans
    (Matrix.submatrix_one _ ((Fin.castAdd_injective g r).sumMap (Fin.castAdd_injective g r))))
  rwa [← eq_inv_of_mul_eq_one_left e1]
theorem v747052.v918804 (w894543 : w907858) (h : v747052 γ γ₀) {T : w300491 (g + r)} (hT : T ∈ w982834 g r) :
    w228282.v918804 (v089970 γ.1 T) = v089970 γ₀.1 (w228282.v918804 T) := by
  obtain ⟨b, c, hc, e⟩ := h.v989340 w066881
  obtain ⟨z0, w846178, -⟩ := (w894543 g r).1 T hT
  have e1 := ((w894543 g r).2.1 (w228282.v918804 T) hT.2 (w340883 T) _ w846178).2.2.2.2 _ ((w079641 g).2.1 γ₀).1 b c hc
  rw [z0, ← e, ← (w079641 (g + r)).1, ← (w079641 g).1] at e1
  rw [e1]
  ext i j
  simp [w228282.v918804, v749107]
theorem w353548 (w258653 : w781981) (h : w419489 γ) (h' : w419489 δ) {T : w300491 (g + r)} (hT : T ∈ w982834 g r) :
    v089970 δ.1 T ∈ w982834 g r ∧ v089970 (γ * δ).1 T = v089970 γ.1 (v089970 δ.1 T) := by
  obtain ⟨a, -, b⟩ := (w258653 g r T hT).2.2.2 _ ((w066881 g r).2.2.1 δ h').1
  rw [(w079641 (g + r)).1, (w079641 (g + r)).1, (w079641 (g + r)).1, w228282.w231131]
  exact ⟨a, b _ ((w066881 g r).2.2.1 γ h).1⟩
theorem w401532 (w399601 : w573018) (h : w419489 γ) {𝔩 w431854 : Lie (g + r)} (c : w810138.w773707 (v886128 γ.1) 𝔩 w431854) {T : w300491 (g + r)} (a : w228282.w668408 𝔩 T) :
    w228282.w668408 w431854 (v089970 γ.1 T) := by
  rw [(w079641 (g + r)).1]
  exact (((w399601 g r _ ((w066881 g r).2.2.1 γ h).1).2.2.2 _ _ c).2.2 T a.1).2.1 a
end

theorem w827082 (C n W Y : ℝ) (c k N : ℕ) (hC : 1 ≤ C) (hn : 0 ≤ n) (hW : 0 ≤ W) (hY : 2 ≤ Y)
    (hk : (2 : ℝ) ^ k ≤ Real.exp ((2 * c + 3) * Y)) (hN : (N : ℝ) ≤ Real.exp W) {B : ℝ}
    (hB : B = Real.exp (2 * (W + (C + n + 2 * c + 8) * Y))) :
    2 ≤ B ∧ C ≤ B ∧ Real.exp Y ≤ B ∧ N ≤ B ∧ 3 * 2 ^ k * (n * (n * (N * Real.exp Y) * N)) ≤ B := by
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have a1 : 0 ≤ c * Y := by positivity
  have a2 : C ≤ C * Y := by nlinarith
  have a3 : n ≤ n * Y := by nlinarith
  subst hB
  refine ⟨(w527224.w557516.w665433 2).trans (Real.exp_le_exp.2 (by linarith)), (w527224.w557516.w665433 C).trans (Real.exp_le_exp.2 (by linarith)),
    Real.exp_le_exp.2 (by linarith), hN.trans (Real.exp_le_exp.2 (by linarith)), ?_⟩
  calc _ ≤ Real.exp 3 * Real.exp ((2 * c + 3) * Y) * (Real.exp n * (Real.exp n * (Real.exp W * Real.exp Y) * Real.exp W)) := by
        gcongr <;> exact w527224.w557516.w665433 _
    _ ≤ _ := by
        simp only [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)

theorem w855362 (w079641 : v972529) (w367541 : w468798.w153466) (w030712 : w468798.w710860) (w180622 : w527224.w231960) (ch : w527224.w722121) (prop : w527224.w834153) (w066881 : w867821) (w894543 : w907858)
    (w258653 : w781981) (w399601 : w573018) (w194719 : w583561) (w375114 : w675701) (fix : w719271) (adm : w855555) (c1 : v739701) (c2 : w171972) (w646523 : w445497) (w226472 : w806851) :
    w049437 := by
  intro g r c₀
  obtain ⟨C, hC, hE⟩ := w180622 g
  obtain ⟨_, -, w745764⟩ := w180622 (g + r)
  obtain ⟨w010438, hB⟩ := w375114 g r
  obtain ⟨c₁, h₁⟩ := c1 g r
  obtain ⟨c₂, h₂⟩ := c2 g r
  obtain ⟨w929975, hA⟩ := w646523 g r c₀
  obtain ⟨c, hc⟩ := w527224.w557516.w553625 (((c₁ + c₂) * (w010438 + 1) * 2 : ℕ) : ℝ) (C + Fintype.card (w613553 (g + r)) + 2 * c₁ + 8)
    (2 * c₁ + 3) (Nat.cast_nonneg _) (by positivity) (by positivity) w929975
  refine ⟨c * w929975, fun Γ _ ρ π 𝒯 A a lam Y δ D hδ hb => ?_⟩
  have hY := D.two
  obtain ⟨w079372, hnum⟩ := hc Y hY
  obtain ⟨𝔮, P, hP, w264725⟩ := hA Γ ρ π 𝒯 A a lam Y (Y ^ c) δ D hδ hb w079372
  obtain ⟨t₀, ht₀⟩ : P.Nonempty := Finset.card_pos.1 (Nat.cast_pos.1 ((Real.exp_pos _).trans_le hP))
  obtain ⟨hball, hT₀, w793874, N, N', γ, hN, hN', w712974, hSp, hγ, g1, g2, q, v₀, s₀, 𝔥, U, L, hG⟩ := w264725 t₀ ht₀
  refine ⟨_, hT₀, N, N', by rwa [pow_mul], by rwa [pow_mul], w712974, w793874 ▸ hSp,
    w226472 g r c₀ Γ ρ π 𝒯 A a lam Y D _ hT₀ ?_⟩
  obtain ⟨w112801, hc0, -⟩ := D.base
  obtain ⟨k, hk, hch⟩ := D.ch
  obtain ⟨k', hk'⟩ : ∃ k', k' = (c₁ + 1) * (k + 1) + 1 := ⟨_, rfl⟩
  have w186242 : (2 : ℝ) ^ k' ≤ Real.exp ((2 * c₁ + 3) * Y) := (w527224.w557516.w217594 k').trans (Real.exp_le_exp.2 (by
    have : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
    rw [hk']; push_cast; nlinarith))
  have hW : 0 ≤ (Y ^ c) ^ w929975 := by positivity
  obtain ⟨B, eB⟩ : ∃ B, B = Real.exp (2 * ((Y ^ c) ^ w929975 + (C + Fintype.card (w613553 (g + r)) + 2 * c₁ + 8) * Y)) := ⟨_, rfl⟩
  obtain ⟨w747348, w583709, w462446, w810668, w623347⟩ := w827082 C _ _ Y c₁ k' N' hC (Nat.cast_nonneg _) hW hY w186242 hN' eB
  obtain ⟨n, n1, w570428⟩ : ∃ n : ℕ, n * 2 ^ k' ≤ P.card ∧ (1 / 4) ^ n * (B ^ (w010438 + 1)) ^ (c₁ + c₂) ≤ 1 := by
    have hU : 0 ≤ (Y ^ c) ^ w929975 + (C + Fintype.card (w613553 (g + r)) + 2 * c₁ + 8) * Y := by positivity
    generalize (Y ^ c) ^ w929975 + (C + Fintype.card (w613553 (g + r)) + 2 * c₁ + 8) * Y = V at hU eB hnum
    refine ⟨⌈(((c₁ + c₂) * (w010438 + 1) * 2 : ℕ) : ℝ) * V⌉₊, ?_, ?_⟩
    · have := (mul_le_mul (Nat.ceil_lt_add_one (by positivity)).le w186242 (by positivity) (by positivity)).trans
        (hnum.trans hP)
      exact_mod_cast this
    · have h1 := Nat.le_ceil ((((c₁ + c₂) * (w010438 + 1) * 2 : ℕ) : ℝ) * V)
      generalize ⌈(((c₁ + c₂) * (w010438 + 1) * 2 : ℕ) : ℝ) * V⌉₊ = n at h1 ⊢
      have h2 : (B ^ (w010438 + 1)) ^ (c₁ + c₂) ≤ 4 ^ n := by
        rw [eB, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
        refine (Real.exp_le_exp.2 (le_trans (le_of_eq (by push_cast; ring)) h1)).trans ?_
        rw [← mul_one (n : ℝ), Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) n
      calc _ ≤ (1 / 4 : ℝ) ^ n * 4 ^ n := by gcongr
        _ = 1 := by rw [← mul_pow]; norm_num
  clear eB hnum w186242 hN' hW hP
  have x1 : B ≤ B ^ (w010438 + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have w838305 : C * B ^ w010438 * 1 ≤ B ^ (w010438 + 1) := by
    rw [mul_one, pow_succ']; exact mul_le_mul_of_nonneg_right w583709 (by positivity)
  have w862646 : B ^ w010438 ≤ B ^ (w010438 + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  have w942729 : ∀ e ≤ c₁ + c₂, (1 / 4) ^ n * (B ^ (w010438 + 1)) ^ e ≤ 1 := fun e he =>
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) he) (by positivity)).trans w570428
  obtain ⟨γ₀, p0⟩ := w193330 w066881 hγ
  obtain ⟨δ₀, p1⟩ := w193330 w066881 hδ
  have pp := p0.mul w079641 w066881 p1
  have w420184 : ∀ t ∈ closedBall a.c (a.R / 18), a.β t ∈ w624951 (g + r) := fun t ht =>
    w112801.2.2 (closedBall_subset_ball (by linarith [w112801.1]) ht)
  have w579066 := w112801.2.2 (mem_ball_self w112801.1)
  have w513829 : w488775 (Fintype.card (w613553 (g + r)) * (Fintype.card (w613553 (g + r)) * (N' * Real.exp Y) * N'))
      (w990159 (w177209 (γ * δ) (a.β a.c))) := by
    rw [((w367541 _).2.2.2 δ _ w579066).2.2.2 γ, ((w030712 _).2.2 γ).2 _ ((w367541 _).2.2.2 δ _ w579066).2.1, hc0]
    exact w267958 (w267958 (w001993.2 g1) hb) (w001993.2 g2)
  have z0 : ∀ t ∈ P, w228282.w668408 (w902915 ⊥ (v089970 (γ * δ).1 (w905812 lam (a.β t₀)))) (v089970 (γ * δ).1 (w905812 lam (a.β t))) := fun t ht => by
    obtain ⟨-, a1, a2, -⟩ := w264725 t ht
    obtain ⟨a3, w560602⟩ := w353548 w079641 w066881 w258653 hγ hδ (D.mem a1)
    obtain ⟨w531508, w142267⟩ := w353548 w079641 w066881 w258653 hγ hδ (D.mem hT₀)
    rw [w560602, w142267]
    exact w401532 w079641 w066881 w399601 hγ ((w194719 g r _ w531508).2.2.2 γ hγ) (by rw [w793874, ← a2]; exact (w194719 g r _ a3).1)
  rw [← (w353548 w079641 w066881 w258653 hγ hδ (D.mem hT₀)).2] at hG
  generalize γ * δ = κ at pp w513829 z0 hG
  generalize γ₀ * δ₀ = w568087 at pp
  have pc : ∀ ω, v747052 (w419497 κ ρ ω) (w419497 w568087 π ω) := fun ω => (pp.mul w079641 w066881 (D.w462907 ω)).mul w079641 w066881 (pp.v308409 w079641 w066881)
  have w986238 : ∀ ω, v089970 (w419497 κ ρ ω).1 (v089970 κ.1 (w905812 lam (a.β t₀))) = v089970 κ.1 (v089970 (ρ ω).1 (w905812 lam (a.β t₀))) := fun ω => by
    rw [← (w353548 w079641 w066881 w258653 (pc ω).1 pp.1 (D.mem hT₀)).2, ← (w353548 w079641 w066881 w258653 pp.1 (D.w462907 ω).1 (D.mem hT₀)).2,
      w527224.w155121, inv_mul_cancel_right]
  have w503436 : ∀ w ∈ w624951 (g + r), Eqv (3 * 2 ^ k') (sym (w177209 κ (a.β a.c))) (sym w) → w529457 (B ^ w010438) (w905812 lam w) := by
    intro w hw he
    have h1 : (1 : ℝ) ≤ 2 ^ k' := one_le_pow₀ one_le_two
    exact ⟨(hB lam w hw).1, (hB lam w hw).2.2 B w747348 (D.sz.trans w462446) (w006661
      ((((w745764 _ ((w367541 _).2.2.2 κ _ w579066).2.1).2.2.2 _ hw).2 _ (by linarith) he).2.2.2.2.1 _ w513829) w623347)⟩
  have up : ∀ T : w300491 (g + r), w529457 (B ^ w010438) T → w529457 (B ^ (w010438 + 1)) T := fun T h =>
    ⟨h.1, w006661 h.2.1 w862646, w006661 h.2.2.1 w862646, w006661 h.2.2.2.1 w862646, w006661 h.2.2.2.2 w862646⟩
  have w024866 : ∀ i j, Differentiable ℂ fun w : w541248 (g + r) => w905812 lam w i j := fun i j => by
    have : Differentiable ℂ fun w : w541248 (g + r) => sym w i j := by
      simp only [sym, Matrix.of_apply]
      split_ifs <;> exact differentiable_apply _
    exact this.add_const _
  have w684590 : ∀ ω, v968609 A (c₁ + 1) ω → w529457 (B ^ w010438) (v089970 (w419497 κ ρ ω).1 (v089970 κ.1 (w905812 lam (a.β t₀)))) ∧
      w929671 (w902915 ⊥ (v089970 κ.1 (w905812 lam (a.β t₀)))) (B ^ (w010438 + 1)) ((1 / 4) ^ n)
        (v089970 (w419497 κ ρ ω).1 (v089970 κ.1 (w905812 lam (a.β t₀)))) := fun ω hω => by
    have s1 := (ch _ k a w112801).2.2 Γ ρ A _ ω hch hω
    rw [← hk'] at s1
    obtain ⟨s2, w624511⟩ := ((ch _ k' a w112801).1 _ s1).2.2 _ _ ((w030712 _).2.2 κ).1 fun v w573381 => ((w367541 _).2.2.2 κ v w573381).2.1
    have w247127 := ((w367541 _).2.2.2 (ρ ω) _ (w420184 t₀ hball)).2.1
    rw [w986238, ← (hB lam _ (w420184 t₀ hball)).2.1 _ (D.w462907 ω).1, ← (hB lam _ w247127).2.1 κ pp.1]
    have w886459 := w503436 _ ((w367541 _).2.2.2 κ _ w247127).2.1 (prop _ k' 0 _ _ (fun _ => 0) 0 ∅ s2 (differentiable_const _) w624511
      (fun _ _ _ => norm_zero.le) (fun z hz => absurd hz (Finset.notMem_empty z)) (by simp) t₀ hball).2
    exact ⟨w886459, up _ w886459, fun F M hF hM h0 => (prop _ k' n _ _ (fun w => F (w905812 lam w)) M P s2 (hF _ w024866) w624511
      (fun w hw he => hM _ (up _ (w503436 w hw he))) (fun t ht => ⟨(w264725 t ht).1, h0 _ (by
        rw [w527224.w282922, (hB lam _ (w420184 t (w264725 t ht).1)).2.1 κ pp.1]; exact z0 t ht)⟩) n1 t₀ hball).1⟩
  have wd : ∀ ω ∈ A, v968609 A (c₁ + 1) ω := fun ω hω => ⟨[ω], by simp, by simpa using hω, by simp⟩
  have v1 := (w684590 1 ⟨[], by simp, by simp, rfl⟩).1
  rw [map_one, v834731] at v1
  have s0 : w228282.v918804 (v089970 κ.1 (w905812 lam (a.β t₀))) ∈ w499241 g := v1.1.right
  have F := w527224.w219868 w079641 D.pure fun _ => w568087
  have hm : ∀ T ∈ 𝒯, (fun _ => w228282.v918804 (v089970 κ.1 T)) ∈ w527224.v481252 (fun _ => w568087) '' ((fun T _ => w228282.v918804 T) '' 𝒯) := fun T hT =>
    ⟨_, ⟨T, hT, rfl⟩, funext fun _ => (pp.v918804 w079641 w066881 w894543 (D.mem hT)).symm⟩
  have ad := adm g r _ _ 𝔥 U L _ ((hG.2.2.1.map _).smul _) hG.2.2.2.2.2.1 hG.2.2.2.2.2.2.1
  have pu := h₁ Γ (w419497 κ ρ) (w419497 w568087 π) _ A _ _ N' 𝔥 _ _ F D.gen (w747348.trans x1) (w810668.trans x1) (fun ω hω => by
      obtain ⟨a1, -, a2, -⟩ := (w684590 ω (wd ω hω)).1
      have a3 : w228282.v918804 _ ∈ w499241 g := a1.2
      rw [(pc ω).v918804 w079641 w066881 w894543 v1.1] at a2 a3
      have w560602 := (hE _ s0).1 (w419497 w568087 π ω)
      exact ⟨w001993.1 (w006661 (((hE _ s0).2.2.2 _ a3).1 _ 1 _ zero_le_one v1.2.2.1 a2 fun x => by
          rw [one_pow, one_mul]; exact (w560602 x).le) w838305),
        w001993.1 (w006661 (((hE _ a3).2.2.2 _ s0).1 _ 1 (w154094 ℝ (w419497 w568087 π ω)⁻¹) zero_le_one a2 v1.2.2.1 fun x => by
          rw [one_pow, one_mul, ← w560602, Matrix.mulVec_mulVec, w886952, Matrix.one_mulVec]) w838305)⟩)
    hG.2.2.2.2.2.2.2.1 (fun T hT => ((ad T hT.1).1 hT).1) (z0 t₀ ht₀) (hm _ hT₀) (up _ v1)
    (fun ω => (pc ω).v918804 w079641 w066881 w894543 v1.1) (fun ω ⟨L, a1, a2⟩ => (w684590 ω ⟨L, a1.trans (Nat.le_succ _), a2⟩).2)
    (by positivity) (w942729 _ (Nat.le_add_right _ _))
  intro ω hω
  have a1 := h₂ _ _ N' q v₀ s₀ 𝔥 U L _ _ _ (w747348.trans x1) (w810668.trans x1) hG (z0 t₀ ht₀) (pc ω).1 (w684590 ω (wd ω hω)).2
    (by rw [w986238]; exact pu _ (hm _ (D.w006465 ω _ hT₀))) (fun x hx => by
      rw [← (pc ω).2]
      refine fix g ((fun τ => τ false) '' _) _ x ⟨_, _, hm _ hT₀, rfl⟩ ?_ (F.four false ω) ?_ ?_
      · rintro _ ⟨τ, hτ, rfl⟩
        exact F.mem τ hτ false
      · rintro _ ⟨τ, hτ, rfl⟩
        exact ⟨_, F.w006465 ω⁻¹ τ hτ, by rw [← map_inv]⟩
      · rintro _ ⟨τ, hτ, rfl⟩
        exact w618419 hx (pu τ hτ).2.2) (by positivity) (w942729 _ (Nat.le_add_left _ _))
  have a2 := w401532 w079641 w066881 w399601 (pp.v308409 w079641 w066881).1 (w066414 κ ((w194719 g r _ (D.mem hT₀)).2.2.2 κ pp.1)) a1
  rwa [w986238, ← (w353548 w079641 w066881 w258653 (pp.v308409 w079641 w066881).1 pp.1 (D.mem (D.w006465 ω _ hT₀))).2, inv_mul_cancel, v834731] at a2

end w228282.w642562.w641763
