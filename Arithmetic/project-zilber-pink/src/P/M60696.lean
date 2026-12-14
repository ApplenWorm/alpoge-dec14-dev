import P.M87772
set_option autoImplicit false
noncomputable section
namespace w810138.w527224
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open MvPolynomial (eval)
variable {g : ℕ}

theorem w712394 (c₁ C c₀ : ℕ) : ∃ c : ℕ, ∀ X : ℝ, 2 ≤ X →
    3 * ((C + 3) * (X ^ (c₁ + 1)) ^ 3) ≤ X ^ c ∧ (X + X ^ c₁) ^ c₀ ≤ X ^ c := by
  refine ⟨3 * (C + 3) + (c₁ + 1) * 3 + (c₁ + 2) * c₀, fun X hX => ⟨?_, ?_⟩⟩
  · have h1 : ((3 * (C + 3) : ℕ) : ℝ) ≤ X ^ (3 * (C + 3)) :=
      le_trans (by exact_mod_cast (Nat.lt_two_pow_self (n := 3 * (C + 3))).le) (pow_le_pow_left₀ zero_le_two hX _)
    push_cast at h1
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _))
    rw [← mul_assoc, pow_add X (3 * (C + 3)), pow_mul X (c₁ + 1)]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))
    rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have h1 : 1 ≤ X ^ c₁ := one_le_pow₀ (by linarith)
    have h2 : X + 1 ≤ X ^ 2 := by nlinarith
    rw [pow_add]
    nlinarith [mul_le_mul_of_nonneg_left h2 (zero_le_one.trans h1)]

theorem w943831 (k m : ℕ) (V : ℝ) (hk : (k : ℝ) + 2 ≤ V) (hm : 2 * (m : ℝ) + 2 ≤ V) :
    (2 : ℝ) ^ k * 3 ≤ Real.exp V ∧ (m : ℝ) ^ 2 + 4 ≤ Real.exp V := by
  constructor
  · refine le_trans ?_ (Real.exp_le_exp.2 hk)
    rw [Real.exp_add, ← Real.exp_one_pow]
    exact mul_le_mul (pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) k)
      (by linarith [Real.add_one_le_exp 2]) zero_le_three (by positivity)
  · refine le_trans ?_ (Real.exp_le_exp.2 hm)
    have h1 := Real.add_one_le_exp ((m : ℝ) + 1)
    have h2 : (0 : ℝ) ≤ m := by positivity
    rw [show 2 * (m : ℝ) + 2 = (m + 1) + (m + 1) by ring, Real.exp_add]
    nlinarith

theorem w535883 : w071543 := by
  classical
  intro w367541 _ w258432 w411932 w954871 short w180622 ch w905648 w059037 w305471 ind bp w708567 w002935 g c₀
  obtain ⟨c₁, bp⟩ := bp
  obtain ⟨C, short⟩ := short
  obtain ⟨c, hc⟩ := w712394 c₁ C c₀
  obtain ⟨_, -, w926895⟩ := w180622 g
  obtain ⟨_, -, E2⟩ := w180622 (g + g)
  refine ⟨c, fun d e _ _ X h S Γ ρ hX w240261 hz hS hH hcon hB h4 hO hA => ?_⟩
  obtain ⟨n1, w570428⟩ := hc X hX
  have hF := w002935 g _ e _ S Γ ρ hS hH hcon hB h4
  obtain ⟨r, ε, a, o, D, hr, hε, w713276, hD, ho, hfin, hnon, hcard, hsep, w775088⟩ :=
    bp d h X hX w240261 (fun h0 => hS.ne (by rw [h0]; exact map_zero _)) hz
  have hb := w713276 a (mem_ball_self hε) I w056380
  have hXY : X ≤ X ^ (c₁ + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have w722820 : X ^ c₁ ≤ X ^ (c₁ + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  obtain ⟨a₀, k, w112801, hc0, hR, hk, w706694, hgen, hrep⟩ := short _ _ e _ S Γ _ o _ (X ^ (c₁ + 1)) hS hH hfin hnon hsep
    (by linarith) (hcard.trans hXY) (Real.exp_le_exp.2 (neg_le_neg w722820))
    (fun w => (hO w).imp fun _ hT => ⟨hT.1.trans hXY, hT.2⟩) (w258432 _ _ e _ S Γ hS hcon.nonempty _ hb)
    (w954871 _ _ e _ D S Γ _ o hS hH hcon.isPreconnected hD ho)
  have w625366 : X ^ (c₁ + 1) ≤ (X ^ (c₁ + 1)) ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have w234689 : 0 ≤ (C : ℝ) * (X ^ (c₁ + 1)) ^ 3 := by positivity
  have hx0 : 0 ≤ X ^ c₁ := by positivity
  have w774620 : (k : ℝ) + 2 ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  have w693917 : 2 * X + 2 ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  have w106164 : X + X ^ c₁ ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  generalize (C + 3) * (X ^ (c₁ + 1)) ^ 3 = V at w774620 w693917 w106164 n1
  generalize X ^ c = W at n1 w570428 ⊢
  have hV1 : 1 ≤ Real.exp V := Real.one_le_exp (by linarith)
  have hVW : Real.exp V * Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have w657596 : Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have w186242 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have w809222 := (w943831 k 0 V w774620 (by simp; linarith)).1
  obtain ⟨hπ, -, hpr, w573381⟩ := w708567 g
  have han : ∀ j (D : Set (w541248 (g + g))), AnalyticOnNhd ℂ (w701003 j) D := fun j D => by
    obtain ⟨π, hπ⟩ := hπ j
    rw [← funext hπ]
    exact π.analyticOnNhd D
  have hd : ∀ p ∈ S, p.2.1 = w325479 fun j => w701003 j p.2.1 := fun p hp => by
    obtain ⟨v, e0⟩ := hB.1 p hp
    rw [e0, funext (w573381 v).1]
  have hm : ∀ p ∈ S, ∀ j, w701003 j p.2.1 ∈ w624951 g := fun p hp j => hpr j (hH p hp)
  have hact : ∀ p ∈ S, ∀ (γ : Γ) j, w701003 j (w177209 γ.1 p.2.1) = w177209 (ρ j γ) (w701003 j p.2.1) := fun p hp γ j => by
    have := ((w573381 _).2 (hm p hp)).2.2.1 γ.1 _ (hB.2 γ)
    rw [← hd p hp] at this
    rw [this, (w573381 _).1]
  have hE : ∀ p ∈ S, ∀ q ∈ S, ∀ κ, Eqv κ (sym p.2.1) (sym q.2.1) →
      ∀ j, Eqv κ (sym (w701003 j p.2.1)) (sym (w701003 j q.2.1)) := fun p hp q hq κ hκ =>
    ((w573381 _).2 (hm p hp)).2.2.2 κ _ (hm q hq) (by rwa [← hd p hp, ← hd q hq])
  obtain ⟨w545084, h₀⟩ := w706694 0 (mem_ball_self w112801.1)
  obtain ⟨ε', hε', w752278⟩ := w305471 _ _ e _ S Γ _ hS hH hb
  obtain ⟨y, hy, hind⟩ := ind d a (min ε ε') (lt_min hε hε')
  have w473951 := w713276 y (ball_subset_ball (min_le_left _ _) hy)
  have hyb : w617739 r y I ∈ ball (w617739 r a I) ε' := by
    refine (dist_pi_lt_iff hε').2 ?_
    rintro (_ | i)
    · exact (dist_self _).trans_lt hε'
    · exact (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hy (min_le_right _ _))
  obtain ⟨w285666, w751357⟩ := w059037 _ d e _ S Γ X r y hS hH hO w473951
  obtain ⟨T₀, hT₀, hTS, w795275⟩ := hO (w617739 r y I)
  have h1 : ∀ i : Fin T₀.card, ∃ β, ∃ γ ∈ Γ, v782116 S r y β ∧ β I = w468274 γ (T₀.equivFin.symm i).1 ∧
      Eqv (Real.exp V) (sym (a₀.β 0)) (sym (β I).1) := by
    intro i
    have hq := hTS _ (T₀.equivFin.symm i).2
    obtain ⟨q', hq', w694113⟩ := w752278 _ hyb _ hq
    obtain ⟨γ, hγ, a', hst, e0⟩ := hrep q' hq'
    obtain ⟨β, hβ, e1⟩ := w285666 I w056380 _ (hS.w050415 γ hγ _ hq)
    refine ⟨β, γ, hγ, hβ, e1, ?_⟩
    have e2 := ((ch _ k a₀ w112801).1 a' hst).2.1
    rw [hc0, e0] at e2
    have w033666 := (((E2 _ (hH _ hq')).2.2.2 _ (hH _ hq)).2 3 (by norm_num) w694113).2.2.2.1 γ
    rw [← w635917 w367541 γ _ (hH _ hq'), ← w635917 w367541 γ _ (hH _ hq)] at w033666
    have w574061 := (((E2 _ (hH _ h₀)).2.2.2 _ (hH _ (hS.w050415 γ hγ _ hq'))).2 _ w186242 e2).2.2.1 3 _ zero_le_three w033666
    rw [e1]
    exact (((E2 _ (hH _ h₀)).2.2.2 _ (hH _ (hS.w050415 γ hγ _ hq))).2 _ (by linarith) w574061).2.1 _ w809222
  choose β γ hγ hβ w800312 w152810 using h1
  have h2 := fun i => (w751357 _ (hβ i)).2
  choose w443008 T hT hp0 hpX hper using h2
  have hM := fun i j => w905648 g (w443008 i) (fun u => w701003 j (β i u).1) (ρ j ⟨T i, hT i⟩)
    ((han j Set.univ).comp (w768494 (hβ i).1) (Set.mapsTo_univ _ _)) (fun u hu => hm _ ((hβ i).2 u hu) j) (hp0 i)
    (hF.four j _) fun u hu => by
      rw [hper i u hu]
      exact hact _ ((hβ i).2 u hu) ⟨T i, hT i⟩ j
  have hs₀ : ∀ j, sym (w701003 j (a₀.β 0)) ∈ w499241 g := hm _ h₀
  have hsa : ∀ v ∈ w624951 g, ∀ δ : w467740 g, v089970 δ.1 (sym v) ∈ w499241 g := fun v w573381 δ => by
    rw [← w635917 w367541 δ v w573381]
    exact ((w367541 g).2.2.2 δ v w573381).2.1
  have w501082 : (a₀.map (w701003 false)).v014755 :=
    (((ch _ 0 a₀ w112801).1 a₀ ⟨fun _ => a₀, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩).2.2 g _ (han false _)
      (hpr false)).1
  refine ⟨r, y, T₀.card, β, w443008, fun i => ⟨T i, hT i⟩, _, a₀.map (w701003 false), fun j => sym (w701003 j (a₀.β 0)),
    ⟨hind, hr, w473951, hT₀, hβ, fun β' hβ' => ?_, w285666, fun i => ⟨hp0 i, hpX i, hper i⟩,
      fun i j => ⟨(hM i j).1, (hM i j).2.1⟩, fun i j => (hM i j).2.2.1, fun i j => (hM i j).2.2.2.1⟩,
    ⟨by linarith, hF, hgen, ⟨w501082, hc0, le_trans (Real.exp_le_exp.2 (by linarith)) hR, ⟨_, h₀, rfl⟩, rfl⟩,
      ⟨k + 1, by push_cast; linarith, fun δ hδ => ?_⟩, fun δ hδ j => ?_, fun m Q hQ w710219 hlt => ?_⟩,
    by linarith, ?_, fun i j => ?_⟩
  · have hq := hβ'.2 I w056380
    obtain ⟨δ, hδ, hmem⟩ := w795275 _ hq
    refine ⟨T₀.equivFin ⟨_, hmem⟩, _, Γ.inv_mem (Γ.mul_mem (hγ _) hδ),
      (w751357 _ (hβ _)).1 β' hβ' _ (Γ.inv_mem (Γ.mul_mem (hγ (T₀.equivFin ⟨_, hmem⟩)) hδ)) ?_⟩
    rw [w800312, Equiv.symm_apply_apply, ← w559825 w367541 _ _ _ (hH _ hq), w408542 w367541 _ _ (hH _ hq)]
  · have s1 := (((ch _ k a₀ w112801).1 _ hδ).2.2 g _ (han false _) (hpr false)).2
    have s2 := (ch g k _ ((ch g k _ w501082).1 _ s1).1).2.1 ((a₀.map (w701003 false)).map (w177209 (ρ false δ))) rfl rfl
      fun t ht => by
        obtain ⟨ξ, hξ⟩ := w706694 t (hc0 ▸ ht)
        exact hact _ hξ δ false
    exact (w411932 _ Unit v393366 (fun _ _ => True) k 1 _ _ _).2.1 s1
      ((w411932 _ Unit v393366 (fun _ _ => True) k 1 _ _ (a₀.map (w701003 false))).2.2.2.1.1 s2)
  · have e2 : Eqv (2 ^ k) (sym (a₀.β a₀.c)) (sym (w177209 δ.1 (a₀.β a₀.c))) := ((ch _ k a₀ w112801).1 _ hδ).2.1
    rw [hc0] at e2
    have w694113 : Eqv (2 ^ k) (sym (w701003 j (a₀.β 0))) (sym (w701003 j (w177209 δ.1 (a₀.β 0)))) :=
      hE _ h₀ _ (hS.w050415 δ.1 δ.2 _ h₀) _ e2 j
    rw [hact _ h₀ δ j, w635917 w367541 _ _ (hm _ h₀ j)] at w694113
    exact (((w926895 _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ h₀ j) _)).2 _ w186242 w694113).2.1 _
      (le_trans (by linarith) (w809222.trans (Real.exp_le_exp.2 (by linarith))))
  · obtain ⟨ξ, hξ⟩ := w706694 ((m : ℂ) / Q) (by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlt)
    have hl : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
    obtain ⟨𝔥, N, a1, a2, a3⟩ := (hA _ (by linarith) _ hξ (w775088 m Q hQ w710219)).1
    exact ⟨_, ⟨_, hξ, rfl⟩, rfl, 𝔥, N, a1, a2, a3.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩
  · have := w775088 0 1 one_pos zero_le_one
    rw [Nat.cast_zero, zero_div, Nat.cast_one, Real.log_one, add_zero] at this
    obtain ⟨α, hα⟩ := (hA _ hx0 _ h₀ this).2
    refine ⟨α, fun i j => ?_⟩
    rw [← w635917 w367541 α _ (hm _ h₀ false)]
    exact (hα i j).trans (Real.exp_le_exp.2 w570428)
  · have hI := (hβ i).2 I w056380
    have e1 : Eqv (Real.exp V) (sym (w701003 j (a₀.β 0))) (sym (w701003 j (β i I).1)) := hE _ h₀ _ hI _ (w152810 i) j
    have w939158 : sym (w701003 j (β i I).1) ∈ w499241 g := hm _ hI j
    have hp := (w943831 k (w443008 i) V w774620 (by linarith [hpX i])).2
    have hp1 : (1 : ℝ) ≤ w443008 i := by exact_mod_cast hp0 i
    obtain ⟨f1, -, f2, -⟩ := ((w926895 _ (hs₀ j)).2.2.2 _ w939158).2 _ hV1 e1
    have w528567 : 1 ≤ Real.exp V * Real.exp V := one_le_mul_of_one_le_of_one_le hV1 hV1
    refine ⟨?_, fun b hb => ?_⟩
    · have e2 := (((w926895 _ w939158).2.2.2 _ (hsa _ (hm _ hI j) _)).2 _ (by nlinarith) (hM i j).2.2.2.2.1).2.1 _ hp
      have w694113 := (((w926895 _ w939158).2.2.2 _ (hs₀ j)).2 _ hV1 f1).2.2.2.1 (ρ j ⟨T i, hT i⟩)
      have w033666 := (((w926895 _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ hI j) _)).2 _ w528567 (f2 _ _ (Real.exp_pos V).le e2)).2.2.1 _ _
        (Real.exp_pos V).le w694113
      exact (((w926895 _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ h₀ j) _)).2 _ (one_le_mul_of_one_le_of_one_le w528567 hV1) w033666).2.1 _ hVW
    · have e2 := (((w926895 _ w939158).2.2.2 _ hb.1).2 _ (by linarith) ((hM i j).2.2.2.2.2 b hb)).2.1 _
        (le_trans (by nlinarith [sq_nonneg ((w443008 i : ℝ) - 2)]) hp)
      exact (((w926895 _ (hs₀ j)).2.2.2 _ hb.1).2 _ w528567 (f2 _ _ (Real.exp_pos V).le e2)).2.1 _ w657596

end w810138.w527224
