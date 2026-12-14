import P.M60696
import P.M79858
set_option autoImplicit false
noncomputable section
namespace w228282.w642562
open Matrix Complex Filter Topology Metric w810138 w810138.w527224
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302)
open MvPolynomial (eval)

theorem w073158 {d : Type} [Fintype d] {Z : ℝ} {w : d → ℂ} (h : w022443 Z w) : ‖w‖ ≤ Real.exp Z := by
  obtain ⟨q, a, hq, -, ha⟩ := h
  refine (pi_norm_le_iff_of_nonneg (Real.exp_pos Z).le).2 fun i => ?_
  rw [(ha i).2, norm_div, Complex.norm_intCast, Complex.norm_natCast]
  exact (div_le_self (abs_nonneg _) (by exact_mod_cast hq)).trans (ha i).1
theorem w975957 {d : Type} {Z Z' : ℝ} {w : d → ℂ} (h : w022443 Z w) (w512847 : Z ≤ Z') : w022443 Z' w := by
  obtain ⟨q, a, hq, h1, ha⟩ := h
  have := Real.exp_le_exp.2 w512847
  exact ⟨q, a, hq, h1.trans this, fun i => ⟨(ha i).1.trans this, (ha i).2⟩⟩
theorem w023310 (u : ℂ) : ‖ex u‖ = Real.exp (-(2 * Real.pi * u.im)) := by
  rw [ex, Complex.norm_exp]; simp

theorem w616381 (w266215 : w468798.w490032) (w258432 : w468798.w106873) (w909598 : w468798.w451262) (w684294 : w468798.w526187) (uniq : w312634) (w620623 : w976268)
    (move : w042696) (two : w616915) (w942729 : w481345) (w454045 : w123512) (w425815 : w613543) (w261685 : w614027) (w158765 : w758923) (w180622 : w231960) (ch : w722121)
    (ind : w226838) (bp : w380002) : w544818 := by
  classical
  obtain ⟨c₁, bp⟩ := bp
  obtain ⟨C, short⟩ := w321059 w266215 w909598 uniq w620623 move two w942729 ch
  obtain ⟨c, hc⟩ := w712394 c₁ C 0
  refine ⟨c, fun G G' d e _ _ X h S Γ f π hX w240261 hz hS hcon hO hf => ?_⟩
  obtain ⟨n1, -⟩ := hc X hX
  obtain ⟨r, ε, a, o, D, hr, hε, w713276, hD, ho, hfin, hnon, hcard, hsep, w775088⟩ :=
    bp d h X hX w240261 (fun h0 => hS.ne (by rw [h0]; exact map_zero _)) hz
  have hb := w713276 a (mem_ball_self hε) I w056380
  have hXY : X ≤ X ^ (c₁ + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have w722820 : X ^ c₁ ≤ X ^ (c₁ + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  have w625366 : X ^ (c₁ + 1) ≤ (X ^ (c₁ + 1)) ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have w234689 : 0 ≤ (C : ℝ) * (X ^ (c₁ + 1)) ^ 3 := by positivity
  generalize X ^ (c₁ + 1) = Y at hXY w722820 w625366 w234689 n1
  generalize X ^ c = W at n1 hf ⊢
  have nb : ‖w617739 r a I‖ ≤ Real.exp Y := by
    have := w073158 (w775088 0 1 one_pos zero_le_one)
    simp only [Nat.cast_zero, zero_div, zero_smul, add_zero, Nat.cast_one, Real.log_one] at this
    exact this.trans (Real.exp_le_exp.2 w722820)
  have no : ‖o‖ ≤ 2 * Real.exp Y := by
    have := w073158 (w775088 1 1 one_pos le_rfl)
    simp only [Nat.cast_one, div_one, one_smul, add_zero, Real.log_one] at this
    have a1 := norm_sub_le (w617739 r a I + o) (w617739 r a I)
    rw [add_sub_cancel_left] at a1
    linarith [Real.exp_le_exp.2 w722820]
  have w223984 : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
  have y2 : 1 ≤ Real.exp (C * Y ^ 3) := Real.one_le_exp w234689
  have w501625 : 3 * (Real.exp (C * Y ^ 3) * Real.exp Y) ≤ Real.exp W := by
    refine le_trans ?_ (Real.exp_le_exp.2 (show 2 + (C * Y ^ 3 + Y) ≤ W by linarith))
    rw [Real.exp_add, Real.exp_add]
    gcongr
    linarith [Real.add_one_le_exp 2]
  have w822701 : Real.exp Y ≤ Real.exp (C * Y ^ 3) * Real.exp Y := le_mul_of_one_le_left (by linarith) y2
  have w372155 : ‖w617739 r a I‖ + 1 ≤ Real.exp W := by linarith
  obtain ⟨σ, a₀, k, w112801, hc0, hR, hk, w295981, w706694, hgen, hrep⟩ := short _ _ _ e _ S Γ _ o _ Y _ f π hS hf
    (by nlinarith [mul_le_mul_of_nonneg_left no (zero_le_one.trans y2)]) hfin hnon hsep
    (by linarith) (hcard.trans hXY) (Real.exp_le_exp.2 (neg_le_neg w722820))
    (fun w => (hO w).imp fun _ hT => ⟨hT.1.trans hXY, hT.2⟩) (w258432 _ _ e _ S Γ hS hcon.nonempty _ hb)
    (w581718 w266215 hS w909598 w454045 w425815 w261685 hcon.isPreconnected hD ho)
  have w186242 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have w809222 := (w943831 k 0 W (by linarith) (by simp; linarith)).1
  have h₀ : a₀.β 0 ∈ w624951 G' := w112801.2.2 (by rw [hc0]; exact mem_ball_self w112801.1)
  obtain ⟨ε', hε', w752278⟩ := w426365 w266215 hS w158765 hf hb w372155
  obtain ⟨y, hy, hind⟩ := ind d a (min ε (min ε' 1)) (lt_min hε (lt_min hε' one_pos))
  have w473951 := w713276 y (ball_subset_ball (min_le_left _ _) hy)
  have hya : dist y a < min ε' 1 := lt_of_lt_of_le hy (min_le_right _ _)
  have hyb : w617739 r y I ∈ ball (w617739 r a I) ε' := by
    refine (dist_pi_lt_iff hε').2 ?_
    rintro (_ | i)
    · exact (dist_self _).trans_lt hε'
    · exact (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hya (min_le_left _ _))
  have w815496 : ∀ u ∈ v017302, ‖w617739 r y u‖ ≤ Real.exp W := by
    intro u hu
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos W).le).2 ?_
    rintro (_ | i)
    · have a1 : ‖(r : ℂ) * ex I‖ ≤ Real.exp Y := (norm_le_pi_norm (w617739 r a I) none).trans nb
      show ‖(r : ℂ) * ex u‖ ≤ _
      rw [norm_mul, w023310, Complex.norm_real, Real.norm_of_nonneg hr.le] at a1 ⊢
      have hu' : 0 < u.im := hu
      have a2 : Real.exp (-(2 * Real.pi * u.im)) ≤ Real.exp (-(2 * Real.pi * I.im)) * Real.exp 8 := by
        rw [← Real.exp_add, I_im]
        exact Real.exp_le_exp.2 (by nlinarith [Real.pi_le_four, Real.pi_pos])
      calc _ ≤ r * (Real.exp (-(2 * Real.pi * I.im)) * Real.exp 8) := by gcongr
        _ ≤ Real.exp Y * Real.exp 8 := by rw [← mul_assoc]; gcongr
        _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    · have a1 : ‖a i‖ ≤ ‖w617739 r a I‖ := norm_le_pi_norm (w617739 r a I) (some i)
      have a2 := (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hya (min_le_right _ _))
      rw [dist_eq_norm] at a2
      show ‖y i‖ ≤ _
      linarith [norm_sub_norm_le (y i) (a i)]
  obtain ⟨w285666, w751357⟩ := w159904 w266215 w684294 uniq hS hO w473951
  obtain ⟨T₀, hT₀, hTS, w795275⟩ := hO (w617739 r y I)
  have h1 : ∀ i : Fin T₀.card, ∃ β, ∃ γ ∈ Γ, v782116 S r y β ∧ β I = w468274 γ (T₀.equivFin.symm i).1 ∧
      ∀ (G'' : ℕ) (F : w541248 G' → w541248 G''), AnalyticOnNhd ℂ F (w624951 G') → Set.MapsTo F (w624951 G') (w624951 G'') →
        Eqv (Real.exp W) (sym (F (a₀.β 0))) (sym (F (f (β I).1))) := by
    intro i
    have hq := hTS _ (T₀.equivFin.symm i).2
    obtain ⟨q', hq', w694113⟩ := w752278 _ hyb _ hq
    obtain ⟨γ, a', hst, e0⟩ := hrep q' hq'
    obtain ⟨β, hβ, e1⟩ := w285666 I w056380 _ (hS.w050415 γ.1 γ.2 _ hq)
    refine ⟨β, γ.1, γ.2, hβ, e1, fun G'' F hF hF' => ?_⟩
    obtain ⟨_, -, E2⟩ := w180622 G''
    have m1 : f (w468274 γ.1 q').1 ∈ w624951 G' :=
      hf.mem (w617739 r a I, w468274 γ.1 q') (hS.w050415 γ.1 γ.2 _ hq') (show ‖w617739 r a I‖ ≤ _ by linarith)
    have w066881 : f (β I).1 ∈ w624951 G' := hf.mem _ (hβ.2 I w056380) (w815496 I w056380)
    obtain ⟨w802905, w538570⟩ := ((ch _ k a₀ w112801).1 a' hst).2.2 G'' F hF hF'
    have e2 : Eqv (2 ^ k) (sym (F (a₀.β a₀.c))) (sym (F (a'.β a'.c))) := ((ch _ k _ w802905).1 _ w538570).2.1
    have w727708 : f (w468274 γ.1 q').1 = w177209 (π γ) (f q'.1) := hf.w163620 γ (w617739 r a I, q') hq'
    rw [hc0, e0, ← w727708] at e2
    have w033666 := w694113 γ.1 γ.2 G'' F hF hF'
    rw [← e1] at w033666
    have w574061 := (((E2 _ (hF' h₀)).2.2.2 _ (hF' m1)).2 _ w186242 e2).2.2.1 3 _ zero_le_three w033666
    exact (((E2 _ (hF' h₀)).2.2.2 _ (hF' w066881)).2 _ (by linarith) w574061).2.1 _ w809222
  choose β γ hγ hβ w800312 w152810 using h1
  have h2 := fun i => (w751357 _ (hβ i)).2
  choose w443008 T hT hp0 hpX hper using h2
  refine ⟨r, y, T₀.card, β, w443008, fun i => ⟨T i, hT i⟩, _, _, o, σ, a₀, k,
    ⟨hind, hr, w473951, hT₀, hβ, fun β' hβ' => ?_, w285666, fun i => ⟨hp0 i, hpX i, hper i⟩⟩, w815496, by linarith, w112801, hc0,
    le_trans (Real.exp_le_exp.2 (by linarith)) hR, w295981, w706694,
    fun m Q hQ hm => w975957 (w775088 m Q hQ hm) (by linarith), hgen, by linarith, fun _ h => h, w152810⟩
  have hq := hβ'.2 I w056380
  obtain ⟨δ, hδ, hmem⟩ := w795275 _ hq
  refine ⟨T₀.equivFin ⟨_, hmem⟩, _, Γ.inv_mem (Γ.mul_mem (hγ _) hδ),
    (w751357 _ (hβ _)).1 β' hβ' _ (Γ.inv_mem (Γ.mul_mem (hγ (T₀.equivFin ⟨_, hmem⟩)) hδ)) ?_⟩
  rw [w800312, Equiv.symm_apply_apply, ← w087965 w266215 hS _ hδ hq, w373085 w266215 hS (Γ.mul_mem (hγ _) hδ) hq]

end w228282.w642562
