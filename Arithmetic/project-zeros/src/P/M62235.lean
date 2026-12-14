module

public import P.M45825
public import P.M61589
public import P.M58109
public import P.M69489
public import P.M62123
public import P.M83736
public import P.M47864
public import P.M40657
public import P.M27767
public import P.M56492
public import P.M09036
public import P.M74183
public import P.M67268
public import P.M68071
public import P.M18843
public import P.M10674

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w541013

open w357961 w357961.w080701 w357961.w080701.w063112 w903466 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem w712043 (hH : v690086.w416668 L) : ∀ w568087 k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (w683382 : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → w131897 → w778835 E.w.D q) (w698149 : ι → w131897 → w778835 E.w.D q'),
      E.w820842 w568087 w683382 m q q' X w698149 →
    ∀ (r : ℕ) (t : ℝ), 0 ≤ t → t ≤ E.A → E.P ^ r ∣ q' → (r : ℝ) ≤ E.Z ^ 3 →
    ∀ (a : w354910 L) (k₁ : κ), E.w323743 m a q →
      E.S.b (E.ℛ.w293067 a q (X k₁)) (E.S.v885041 (t.toNNReal • w851296 E.w.W (E.v163401 r (X k₁)))) - E.g.β * (E.Z ^ k)⁻¹ ≤
          E.S.b (E.ℛ.w293067 a q (X k₁)) (E.S.v885041 (t.toNNReal • E.w343060 w683382 (E.P ^ r) X w698149)) ∧
        -(E.g.β * (E.Z ^ k)⁻¹) ≤ E.S.b (E.ℛ.w293067 a q (X k₁)) (E.S.v885041 (t.toNNReal • E.w343060 w683382 (E.P ^ r) X w698149)) := by
  intro w568087 k
  obtain ⟨k', c₁, w815496⟩ := w118307 (L := L) (w568087 + 5) (k + 1)
  obtain ⟨c₂, w254702⟩ := w776504 (L := L)
  refine ⟨max (max c₁ c₂) (w568087 + k + 10), ?_⟩
  intro E hE ι κ _ _ _ _ w683382 m q q' _ _ X w698149 hF r t w846707 htA hr w449104 a k₁ w604799
  have w371426 : E.v364617 c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have w463963 : E.v364617 c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have w530396 : E.v364617 (w568087 + k + 10) := hE.mono (le_max_right _ _)
  have hcR : w568087 + k + 10 ≤ E.w229224 := w530396.1
  have hZT : E.Z ^ (w568087 + k + 10) ≤ E.sc.T := w530396.2.1
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w019127 : 0 < E.Z := by linarith
  have w081952 : 1 ≤ E.Z := by linarith
  have w857782 : 1 ≤ E.sc.T := by linarith [E.sc.w487912]
  have w404670 : 0 < E.sc.T := by linarith
  have w814361 : 0 < E.g.β := E.g.w751549
  have he0 : 0 < E.sc.e := E.sc.w126749
  have w551961 : 0 < E.sc.τ := E.sc.w282656
  have hc1 : 1 ≤ E.w229224 := by omega
  have w625031 : ∀ j, j ≤ w568087 + k + 10 → E.Z ^ j ≤ E.sc.T := fun j hj =>
    (pow_le_pow_right₀ w081952 hj).trans hZT
  have w776354 : E.Z ≤ E.sc.T := by simpa using w625031 1 (by omega)
  have hε : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 3))⁻¹ := by
    have h1 : E.sc.e ≤ (E.sc.T ^ (k + 5))⁻¹ :=
      E.w654594.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by omega)))
    have h2 : (E.sc.T ^ (k + 5))⁻¹ * E.sc.T ^ 2 = (E.sc.T ^ (k + 3))⁻¹ := by
      rw [show k + 5 = (k + 3) + 2 by omega, pow_add E.sc.T (k + 3) 2, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity),
        mul_one]
    have h3 : (E.sc.T ^ (k + 3))⁻¹ ≤ (E.Z ^ (k + 3))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ w019127.le w776354 _)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ (k + 5))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (E.sc.T ^ (k + 3))⁻¹ := h2
      _ ≤ _ := h3
  have w741042 : E.sc.e ≤ (E.Z ^ (k + 3))⁻¹ :=
    (le_mul_of_one_le_right he0.le (one_le_pow₀ w857782)).trans hε
  set ρ : ℝ := (E.Z ^ (k + 1))⁻¹ with hρ
  set σ : ℝ := (E.Z ^ k)⁻¹ with hσ
  have w401770 : 0 ≤ ρ := by positivity
  have w719359 : E.Z ^ 2 * (E.Z ^ (k + 3))⁻¹ = ρ := by
    rw [hρ, show k + 3 = (k + 1) + 2 by omega, pow_add E.Z (k + 1) 2, mul_inv]
    field_simp
  have w104701 : E.Z * (E.Z ^ (k + 3))⁻¹ ≤ ρ := by
    rw [← w719359]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith
  have w495751 : 6 * ρ ≤ σ := by
    rw [hρ, hσ, pow_succ, mul_inv]
    have hi : 6 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one w019127]; linarith
    have := inv_nonneg.2 (pow_nonneg w019127.le k)
    nlinarith
  have w236637 : w369767 (fun o k => X k o) := w812984 hF.2.2.1
  have w123109 : w369767 (X k₁) := (w834876.1 w236637).1 k₁
  set y := E.ℛ.w293067 a q (X k₁) with w198322
  have hy0 : y.v463997 = 0 :=
    (E.indep.size _ _ ⟨m, q, inferInstance, a, a, X k₁, w604799.1, w604799.2.1, w604799.2.2.2.1, w604799.2.2.2.1,
      w604799.2.2.2.2, w123109, rfl⟩).1.1
  have w286368 : w225675 y ≤ E.Z := by
    have h := w254702 E w463963 m q a (X k₁) w604799 w123109
    have := w903466.w603083 y
    nlinarith
  have w577631 := w920300.w541013.w302271.w990789 E w604799
  obtain ⟨hU, hpr, hG, w811829, w138262, w491809⟩ :=
    w920300.w368499.w185648 E w683382 m q q' X w698149 w568087 hF r hr w449104 k₁
  set w730869 := w920300.w368499.w103432 E w683382 r X w698149 k₁ with w819325
  set V := w920300.w368499.w521362 E w683382 r X w698149 k₁ with w885043
  obtain ⟨w673609, hUV, w418712⟩ := w250976.1 hU
  obtain ⟨w353311, w156758⟩ := w878789 (W := E.w.W) w418712
  have w431388 := (w920300.w379801.w457694 E.S hU).2
  set G := E.w343060 w683382 (E.P ^ r) X w698149 with w281082
  have w950505 : G = w851296 E.w.W w730869 ⊞₂ w851296 E.w.W V := hG.symm.trans w353311
  have w088342 : (w851296 E.w.W w730869).v463997 = 0 := (E.w.W.w292090 (w437213 w673609.1)).1
  have w002051 : (w851296 E.w.W V).v463997 = 0 := (E.w.W.w292090 (w437213 hUV.1)).1
  have w723505 : G.v463997 = 0 := by rw [← hG]; exact (E.w.W.w292090 (w437213 hU.1)).1
  have w404911 : (w851296 E.w.W (E.v163401 r (X k₁))).v463997 = 0 := (E.w.W.w292090 (w437213 w811829)).1
  have w171636 : 0 ≤ Real.log (Fintype.card (w778835 E.w.D (E.P ^ r))) := Real.log_natCast_nonneg _
  have w905504 : 0 ≤ Real.log (Fintype.card ((κ → w778835 E.w.D q) × ({b : ι // b ≠ w683382 k₁} → w778835 E.w.D (E.P ^ r)))) :=
    Real.log_natCast_nonneg _
  have hsum : Real.log (Fintype.card (w778835 E.w.D (E.P ^ r))) +
      Real.log (Fintype.card ((κ → w778835 E.w.D q) × ({b : ι // b ≠ w683382 k₁} → w778835 E.w.D (E.P ^ r)))) ≤
        E.sc.T := by
    have a1 : E.Z ^ 4 ≤ E.Z ^ (w568087 + 4) := pow_le_pow_right₀ w081952 (by omega)
    have a3 : (3 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have a2 : 3 * E.Z ^ (w568087 + 4) ≤ E.Z ^ (w568087 + 6) := by
      rw [show w568087 + 6 = (w568087 + 4) + 2 by omega, pow_add E.Z (w568087 + 4) 2]
      have := mul_le_mul_of_nonneg_left a3 (pow_pos w019127 (w568087 + 4)).le
      linarith
    linarith [w625031 (w568087 + 6) (by omega)]
  have w414016 : E.sc.T ≤ E.sc.T ^ 2 := by nlinarith
  have w760078 : H V ≤ E.sc.T ^ 2 := by rw [w369767.H hUV]; linarith
  have hHp : H (v908891 w730869 V) ≤ E.sc.T ^ 2 := by
    rw [w369767.H hU, Fintype.card_prod, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
    linarith
  have w039306 : Real.log (Fintype.card (w778835 E.w.D (E.P ^ r))) ≤ E.sc.T ^ 2 := by linarith
  have w161318 : -(E.sc.e * E.sc.T ^ 2) ≤ w530770 y (w851296 E.w.W V) :=
    w920300.v476373.w874615.w817524 E.ℛ hc1 w577631 w604799.2.2.2.2 w123109 hUV.1 w760078
  have hPG : -(E.sc.e * E.sc.T ^ 2) ≤ w530770 y G := by
    rw [← hG]; exact w920300.v476373.w874615.w817524 E.ℛ hc1 w577631 w604799.2.2.2.2 w123109 hU.1 hHp
  set w975862 : ℝ≥0 := t.toNNReal with w187204
  have w024459 : (w975862 : ℝ) = t := Real.coe_toNNReal t w846707
  have w459112 : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := by
    unfold w541013.A
    rw [Real.coe_toNNReal _ (by positivity)]
  have w348573 : t ≤ E.g.β * E.Z := by rw [← w459112]; exact htA
  have w971226 : (w975862 • G).v463997 = 0 := by rw [w560912.w064075, w723505, mul_zero]
  have w872332 : w530770 y.w219048 (w975862 • G).w219048 ≤ E.S.b y (E.S.v885041 (w975862 • G)) :=
    (w357961.w877358.w429547 E.S.v485645 y (w975862 • G)).1
  rw [w883580.w738729 hy0, w883580.w738729 w971226, w903466.w659468, w024459] at w872332
  have w800715 : -(E.g.β * ρ) ≤ t * w530770 y G := by
    have e1 : -(t * (E.sc.e * E.sc.T ^ 2)) ≤ t * w530770 y G := by
      have := mul_le_mul_of_nonneg_left hPG w846707
      linarith
    have e2 : t * (E.sc.e * E.sc.T ^ 2) ≤ E.g.β * E.Z * (E.Z ^ (k + 3))⁻¹ :=
      mul_le_mul w348573 hε (by positivity) (by positivity)
    have w694113 : E.g.β * E.Z * (E.Z ^ (k + 3))⁻¹ ≤ E.g.β * ρ := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left w104701 w814361.le
    linarith
  have w295981 : E.g.β * ρ ≤ E.g.β * σ := mul_le_mul_of_nonneg_left (by linarith) w814361.le
  refine ⟨?_, by linarith⟩
  have hdist : dist (w851296 E.w.W (E.v163401 r (X k₁))) (w851296 E.w.W w730869) ≤ 4 * E.sc.e :=
    (w920300.v476373.w238584.w917322 E.w E.sc w811829 w673609.1 hpr (by nlinarith) w039306).trans
      (div_le_self (by positivity) (Real.one_le_sqrt.2 w857782))
  have hm1 : (w975862 • w851296 E.w.W (E.v163401 r (X k₁))).v463997 = 0 := by rw [w560912.w064075, w404911, mul_zero]
  have w304552 : (w975862 • w851296 E.w.W w730869).v463997 = 0 := by rw [w560912.w064075, w088342, mul_zero]
  have hbF := w883580.w476720 E.S.v485645 hy0 hy0 hm1 w304552
  rw [dist_self, zero_mul, add_zero, w903466.v039638, w024459] at hbF
  have w203289 : w225675 y * (t * dist (w851296 E.w.W (E.v163401 r (X k₁))) (w851296 E.w.W w730869)) ≤
      E.Z * (E.g.β * E.Z * (4 * E.sc.e)) :=
    mul_le_mul w286368 (mul_le_mul w348573 hdist dist_nonneg (by positivity)) (by positivity) w019127.le
  have w392273 : E.Z * (E.g.β * E.Z * (4 * E.sc.e)) ≤ 4 * (E.g.β * ρ) := by
    have : E.Z * (E.g.β * E.Z * (4 * E.sc.e)) = 4 * E.g.β * (E.Z ^ 2 * E.sc.e) := by ring
    rw [this, ← w719359, mul_assoc 4]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ w814361.le
    exact mul_le_mul_of_nonneg_left w741042 (by positivity)
  have w921895 : (0 : ℝ≥0) < E.A := by
    rw [← NNReal.coe_pos, w459112]; positivity
  set t' : ℝ≥0 := w975862 / E.A with w536805
  have w788340 : E.A * t' = w975862 := mul_div_cancel₀ w975862 w921895.ne'
  have w830572 : t' ≤ 1 := by
    rw [w536805, div_le_one w921895, w187204]
    exact Real.toNNReal_le_iff_le_coe.2 htA
  have w387345 : ∀ x : E.w.W.M.F, E.A • (t' • x) = w975862 • x := fun x => by rw [smul_smul, w788340]
  have w336201 : ((E.A : ℝ≥0) : ℝ) * (t' : ℝ) = t := by rw [← NNReal.coe_mul, w788340, w024459]
  have hu0 : (t' • w851296 E.w.W w730869).v463997 = 0 := by rw [w560912.w064075, w088342, mul_zero]
  have hw0 : (t' • w851296 E.w.W V).v463997 = 0 := by rw [w560912.w064075, w002051, mul_zero]
  have w180398 : E.Z ≤ E.Z ^ (w568087 + 5) := le_self_pow₀ w081952 (by omega)
  have w425667 : w225675 (w851296 E.w.W w730869) ≤ E.Z ^ (w568087 + 5) := by
    have h := w881223 E w730869 w673609
    have h2 : w225675 (w851296 E.w.W w730869) ^ 2 ≤ (E.Z ^ 2) ^ 2 := by rw [h]; nlinarith [w138262]
    have h3 := (pow_le_pow_iff_left₀ (w903466.w603083 _) (by positivity) two_ne_zero).1 h2
    exact h3.trans (pow_le_pow_right₀ w081952 (by omega))
  have w869904 : w225675 (w851296 E.w.W V) ≤ E.Z ^ (w568087 + 5) := by
    have h := w881223 E V hUV
    have a1 : 2 * E.Z ^ (w568087 + 4) ≤ (E.Z ^ (w568087 + 5)) ^ 2 := by
      rw [← pow_mul]
      calc 2 * E.Z ^ (w568087 + 4) ≤ E.Z * E.Z ^ (w568087 + 4) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = E.Z ^ (w568087 + 5) := by ring
        _ ≤ E.Z ^ ((w568087 + 5) * 2) := pow_le_pow_right₀ w081952 (by omega)
    have h2 : w225675 (w851296 E.w.W V) ^ 2 ≤ (E.Z ^ (w568087 + 5)) ^ 2 := by rw [h]; linarith
    exact (pow_le_pow_iff_left₀ (w903466.w603083 _) (by positivity) two_ne_zero).1 h2
  have w916552 : w225675 (t' • w851296 E.w.W w730869) ≤ E.Z ^ (w568087 + 5) := by
    rw [w903466.w889675]
    exact (mul_le_of_le_one_left (w903466.w603083 _) w830572).trans w425667
  have hwn : w225675 (t' • w851296 E.w.W V) ≤ E.Z ^ (w568087 + 5) := by
    rw [w903466.w889675]
    exact (mul_le_of_le_one_left (w903466.w603083 _) w830572).trans w869904
  have w418967 : w530770 (E.S.v040221 (t' • w851296 E.w.W w730869)) (E.S.v040221 (t' • w851296 E.w.W V)) -
      w530770 (t' • w851296 E.w.W w730869) (t' • w851296 E.w.W V) ≤ (E.Z ^ k')⁻¹ := by
    have e1 : E.S.v040221 (t' • w851296 E.w.W w730869) = t' • E.S.w664428 w730869 := w883580.Field.w507421.w817772 _ _ _
    have e2 : E.S.v040221 (t' • w851296 E.w.W V) = t' • E.S.w664428 V := w883580.Field.w507421.w817772 _ _ _
    rw [e1, e2, w903466.w335579, w903466.w335579, w431388, w156758]
    simp only [mul_zero, sub_self]
    positivity
  have hR := w815496 E w371426 y (t' • w851296 E.w.W w730869) (t' • w851296 E.w.W V) hy0 hu0 hw0 (w286368.trans w180398) w916552 hwn w418967
  rw [← w903466.w658576, w387345, w387345, ← w950505, w903466.w659468, ← mul_assoc, w336201] at hR
  have w381148 : -(E.g.β * ρ) ≤ t * w530770 y (w851296 E.w.W V) := by
    have e1 : -(t * (E.sc.e * E.sc.T ^ 2)) ≤ t * w530770 y (w851296 E.w.W V) := by
      have := mul_le_mul_of_nonneg_left w161318 w846707
      linarith
    have e2 : t * (E.sc.e * E.sc.T ^ 2) ≤ E.g.β * E.Z * (E.Z ^ (k + 3))⁻¹ :=
      mul_le_mul w348573 hε (by positivity) (by positivity)
    have w694113 : E.g.β * E.Z * (E.Z ^ (k + 3))⁻¹ ≤ E.g.β * ρ := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left w104701 w814361.le
    linarith
  have w911673 : 6 * (E.g.β * ρ) ≤ E.g.β * σ := by
    have := mul_le_mul_of_nonneg_left w495751 w814361.le
    linarith
  have w570967 := (abs_sub_le_iff.1 hbF).1
  linarith

end w920300.w541013

end
