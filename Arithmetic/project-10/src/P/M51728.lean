import P.M00914
import P.M88792
import P.M94494

open scoped NNReal BigOperators
noncomputable section
namespace w439130.v599322
open w357961 w357961.w075803 MvPolynomial E E.w816080 E.w999802
open w357961.w560388.w779380 (w756867)

theorem w130503 {Q J : ℝ} {K : ℕ} (hQ : 2 ≤ Q) (hK : 0 < K) (w552198 : K ≤ Q ^ 6) (w513829 : Q ^ (200 * K) ≤ J) :
    ∃ t : ℝ, Q ^ 200 ≤ t ∧ t ^ K ≤ J ∧ Real.log J ≤ t := by
  have w828684 : 0 < Q := by linarith
  have w847787 : 0 < J := (pow_pos w828684 _).trans_le w513829
  have K0 : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hL : 200 * (K : ℝ) * Real.log Q ≤ Real.log J := by
    have := Real.log_le_log (pow_pos w828684 _) w513829
    rw [Real.log_pow] at this
    exact_mod_cast this
  obtain ⟨x, hx⟩ : ∃ x, Real.log J = K * (x + x) := ⟨Real.log J / K / 2, by field_simp; ring⟩
  have hQx : Q ^ 100 ≤ Real.exp x := by
    rw [← Real.exp_log (pow_pos w828684 100), Real.exp_le_exp, Real.log_pow]
    push_cast
    refine le_of_mul_le_mul_left ?_ K0
    linarith
  refine ⟨Real.exp (x + x), ?_, ?_, ?_⟩
  · rw [Real.exp_add, show 200 = 100 + 100 from rfl, pow_add]
    exact mul_le_mul hQx hQx (pow_pos w828684 _).le (Real.exp_pos _).le
  · rw [← Real.exp_nat_mul, ← hx, Real.exp_log w847787]
  · have h₁ : 2 * (K : ℝ) ≤ Real.exp x :=
      calc 2 * (K : ℝ) ≤ Q * Q ^ 6 := mul_le_mul hQ w552198 K0.le w828684.le
        _ = Q ^ 7 := by ring
        _ ≤ Q ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
        _ ≤ _ := hQx
    have h₂ : x ≤ Real.exp x := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x)
    rw [hx, Real.exp_add]
    calc (K : ℝ) * (x + x) = 2 * K * x := by ring
      _ ≤ 2 * K * Real.exp x := mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le

theorem w036318 {n Q : ℕ} (hQ : 100 ≤ Q) (hn : n ≤ Q) : w955692 n ≤ Q ^ 6 := by
  have q : 100 * Q ≤ Q * Q := Nat.mul_le_mul_right Q hQ
  have hb : w885132 n ≤ 220 * (Q * Q) := by
    have h₁ : (108 * n + 72) * (n + 1) ≤ 109 * Q * (2 * Q) := Nat.mul_le_mul (by omega) (by omega)
    have h₂ : w487940 2000 n ≤ 20 * Q := by unfold w487940; omega
    have h₃ : 109 * Q * (2 * Q) = 218 * (Q * Q) := by ring
    unfold w885132
    omega
  have hc : w102892 n ≤ 230 * Q := by unfold w102892; omega
  have h₁ : w885132 n * w102892 n ≤ 50600 * (Q * Q * Q) := (Nat.mul_le_mul hb hc).trans_eq (by ring)
  have h₂ : Q * Q ≤ Q * Q * Q := Nat.le_mul_of_pos_right _ (by omega)
  have h₃ : 100 * 100 * 100 * (Q * Q * Q) ≤ Q ^ 6 :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hQ hQ) hQ)).trans_eq (by ring)
  unfold w955692
  omega

theorem w098623 {n a : ℕ} (h : n ≤ a) : w955692 n ≤ w955692 a := by
  unfold w955692 w102892 w885132 w487940
  gcongr

theorem w255934 (hL : w406620) {T : w673368} {s : w560388.w816080} {m a : ℕ} {J : ℝ}
    (hyp : w541061.v724991 T s m) (hn : T.n ≤ a) (w513829 : (w384688 a m : ℝ) ≤ J) :
    w541061.w436298 T s m (w384688 a m) J := by
  obtain ⟨w097175⟩ := G.w148654
  obtain ⟨A⟩ := w811547 w097175
  obtain ⟨d⟩ := w378748 A
  obtain ⟨-, n0, hQ, w824767⟩ := w787507 hyp
  have mono := w098623 hn
  have w456038 : 0 < w955692 T.n := by unfold w955692; omega
  have low : (100 * m ^ 3) ^ (200 * w955692 T.n) ≤ w384688 a m := Nat.pow_le_pow_right (by omega) (by omega)
  have w778835 : 10 ^ 6 * (w487940 2000 T.n + 1) ^ 3 ≤ (100 * m ^ 3) ^ 200 := by
    generalize 100 * m ^ 3 = Q at hQ w824767
    have h₁ : w487940 2000 T.n + 1 ≤ Q * Q := le_trans (by unfold w487940; omega) (Nat.mul_le_mul_right Q hQ)
    calc 10 ^ 6 * (w487940 2000 T.n + 1) ^ 3 ≤ Q ^ 3 * (Q * Q) ^ 3 :=
          Nat.mul_le_mul (le_trans (by norm_num) (Nat.pow_le_pow_left hQ 3)) (Nat.pow_le_pow_left h₁ 3)
      _ = Q ^ 9 := by ring
      _ ≤ Q ^ 200 := Nat.pow_le_pow_right (by omega) (by norm_num)
  obtain ⟨t, w717004, hK, w463900⟩ := w130503 (Q := ((100 * m ^ 3 : ℕ) : ℝ)) (J := J)
    (by exact_mod_cast le_trans (by norm_num) hQ) w456038
    ((Nat.cast_le.2 (w036318 hQ w824767)).trans_eq (Nat.cast_pow _ _))
    ((Nat.cast_pow _ _).symm.trans_le ((Nat.cast_le.2 low).trans w513829))
  have hT : 10 ^ 6 * ((w487940 2000 T.n : ℝ) + 1) ^ 3 ≤ t := by
    refine le_trans ?_ w717004
    rw [← Nat.cast_pow (100 * m ^ 3)]
    refine le_trans (le_of_eq ?_) (Nat.cast_le.2 w778835)
    push_cast
    norm_num
  obtain ⟨s₁, s₂⟩ := w652370.w247256 w763812 T.n _ _ _ _ J t (w903199 hT hK w463900) hQ w824767 w717004
  obtain ⟨S, num, w641148, sizes⟩ := hL d (w785088.w196616 d) T.n J t _ n0 hT hK w463900 s₁ s₂
  exact w319698 w763812 w652370 ⟨num, w641148, hQ, n0, w824767, w717004, sizes⟩ hyp
    (Nat.pow_le_pow_right (by omega) (by omega))

open w541061 in
theorem w947894 {T : w673368} {s : w560388.w816080} {m Q : ℕ} {J : ℝ} (hH : v724991 T s m) (w632629 : 0 ≤ J)
    (hF : w436298 T s m Q J) : w203720 T s m Q J := by
  have w168678 := w727035.w810399 w727035.w734330
  have w422018 := w572507 w168678 w637066 w013403 w038118 w750376 w831984 w727035.w826203
  have hPl := w412570 w168678 w422018 w038118 w013403 w750376 w831984 w727035.w826203 w727035.w531168
  have hR : w371437 := w317327 hPl w727035.w734330 w038118 w013403 w750376 w727035.w303509 w727035.w525536 w831984
    w727035.w826203 w727035.w531168
  have w181890 : w177130 := w727035.w701098 w992396 w763812.w395860 w436355
  have hT := hH.wf
  intro M hM w354958
  obtain ⟨q, hq, w780477, w423175, w566506⟩ := hF M hM w354958
  have w281186 : 0 < J := w433755 q J hq w632629 w423175
  refine ⟨q, hq, w780477, w423175, fun y e hV => ?_⟩
  obtain ⟨L, hL⟩ := w566506 y e hV
  obtain ⟨p, hp, hp0, W, ζ, σ, E, w062196, w169809, hU, w934649, w205544, w418967⟩ := hL
  refine ⟨p, hp, hp0, W, ζ, σ, E, w062196, w169809, hU, w934649, w205544, fun y' hy' => ?_⟩
  have h0 := w732879 T _ J q y e p y' hT hV hy'
  have hrd := w181890 T s m _ _ _ L hH (by positivity) le_rfl p W ζ σ E y' h0 (w418967 y' hy')
  have w350140 := w077100 T _ J q y e hT w281186 hV
  have hk : 1 ≤ T.k := hT.card.2.2
  intro r hr
  have w693142 := hR T s m _ _ _ L hH (by positivity) (by have : 0 ≤ m ^ 3 := Nat.zero_le _; omega) r hr
  obtain ⟨-, -, -, w528902, w369475, hlen, w618899⟩ := w727035.w826203 T hT T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ w439130.v023688 (y r.z f.ϖ) / J * f.g ∧ w439130.v023688 (y r.z f.ϖ) / J * f.g ≤ T.k := by
    intro f hf
    have w860464 := w350140 r hr f hf
    have h2' := w618899 f hf
    refine ⟨mul_nonneg w860464.1 h2'.1, ?_⟩
    have := mul_le_mul w860464.2 h2'.2.1 h2'.1 (by norm_num)
    linarith
  obtain ⟨w819175, hC⟩ := w483629 r.pl (fun f => w439130.v023688 (y r.z f.ϖ) / J * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨hr1, w367731⟩ := hrd r hr
  have ht := w915868 r.pl (fun f => w439130.v023688 (y r.z f.ϖ) / J * f.g)
    (fun f => w919496.rel (L.ev T true r.S) (L.ev T false f.P))
    (fun f => w919496.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => w919496.rel (G.w634623 s ζ E σ y' r.S) (G.w634623 s ζ E σ y' f.P))
    (fun f => w919496.rel (G.w634623 s ζ E σ y' r.S) (G.w634623 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (w919496.rel (L.ev T true r.S) (L.ev T false (r.K T.o)))
    (w919496.rel (G.w634623 s ζ E σ y' r.S) (G.w634623 s ζ E σ y' (r.K T.o)))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity) (fun f hf => (hc f hf).1)
    hr1 w367731 w693142
  have he := w739605 T.k m _ r.γ s.N hk hH.k hH.w098071 w819175 hC w528902 w369475
  exact ht.trans (add_le_add le_rfl he)

open w541061 in
theorem w763049 : w861263 := by
  intro hL T a hT hτ hι hn
  have hk : 1 ≤ T.k := hT.card.2.2
  have w963490 : T.k + 1 ≤ 20 * T.k ^ 4 := (w910032 T.k 1 (2 * T.k * 1) 1 1 hk rfl (by norm_num) le_rfl (by norm_num)).1
  obtain ⟨s, hsA, w211589, hsN, w515400, hs⟩ := w700763 T.dep T.n a (20 * T.k ^ 4) hT.ne hT.dep hι hn (by omega)
  obtain ⟨-, w815056, w106705, hmN⟩ := w910032 T.k (w497490.w472919 (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * w497490.w472919 (a ^ 2) a (20 * T.k ^ 4)) s.A s.N hk rfl hsA hsN w515400
  intro J w513829 M hM w354958
  have hJ1 : ((w384688 a (2 * T.k * w497490.w472919 (a ^ 2) a (20 * T.k ^ 4)) : ℕ) : ℝ) ≤ J := w513829
  have w632629 : 0 ≤ J := le_trans (Nat.cast_nonneg _) hJ1
  have w426712 : w439130.v023688 M ≤ ((2 * T.k * w497490.w472919 (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ) * J :=
    w354958.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast w815056) w632629)
  obtain ⟨q, hq, w780477, w423175, hy⟩ := w947894 ⟨hT, hτ, w815056, w106705, w211589, hsN, hmN⟩ w632629
    (w255934 hL ⟨hT, hτ, w815056, w106705, w211589, hsN, hmN⟩ hn hJ1) M hM w426712
  have w281186 : 0 < J := w433755 q J hq w632629 w423175
  refine ⟨q, hq, w780477, w423175, fun y e hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, E, w062196, w169809, hU, w934649, w205544, hR⟩ := hy y e hV
  obtain ⟨w844260, w360284, hkp, w749022⟩ :=
    w628355 T.k (w497490.w472919 (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * w497490.w472919 (a ^ 2) a (20 * T.k ^ 4)) p s.N σ hk rfl w515400 hsN w934649 w205544
  refine ⟨p, hp, s.N * σ, w062196, hkp, w844260, w360284, fun y' hy' => ?_⟩
  obtain ⟨w308160, w675730⟩ := hs p W ζ σ E y' w169809 hU w749022 w205544
  have w845738 := hR y' hy'
  have w350140 := w077100 T _ J q y e hT w281186 hV
  intro r hr
  obtain ⟨hS, hK, w241465, w528902, w369475, hlen, w618899⟩ := w727035.w826203 T hT (20 * T.k ^ 4) (by omega) r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ w439130.v023688 (y r.z f.ϖ) / J * f.g ∧ w439130.v023688 (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    have w860464 := w350140 r hr f hf
    have h2' := w618899 f hf
    refine ⟨mul_nonneg w860464.1 h2'.1, ?_⟩
    have := mul_le_mul w860464.2 h2'.2.1 h2'.1 (by norm_num)
    have : (0 : ℝ) ≤ T.k := Nat.cast_nonneg _
    linarith
  obtain ⟨w819175, hC⟩ := w483629 r.pl (fun f => w439130.v023688 (y r.z f.ϖ) / J * f.g) T.k (3 * T.k) hlen (by positivity) hc
  have w032394 := w534971 T.k (w497490.w472919 (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * w497490.w472919 (a ^ 2) a (20 * T.k ^ 4)) _ r.γ _ hk rfl w308160 w819175 hC w528902 w369475
  have w418078 : 0 < G.w845683 s ζ E σ := by
    by_contra h
    push_neg at h
    have : (w497490.w472919 (a ^ 2) a (20 * T.k ^ 4) : ℝ) * G.w845683 s ζ E σ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have w735657 : w756867 r.S = 1 := rfl
  have ht := w727035.w733290 r.pl (fun f => w439130.v023688 (y r.z f.ϖ) / J * f.g)
    (fun f => w919496.rel (G.w634623 s ζ E σ y' r.S) (G.w634623 s ζ E σ y' f.P))
    (fun f => w919496.rel (G.w634623 s ζ E σ y' r.S) (G.w634623 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => w439130.w726233 p T.dep (s.N * σ) y' r.S f.P)
    (fun f => w439130.w726233 p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (w919496.rel (G.w634623 s ζ E σ y' r.S) (G.w634623 s ζ E σ y' (r.K T.o)))
    (w439130.w726233 p T.dep (s.N * σ) y' r.S (r.K T.o)) (G.w845683 s ζ E σ) (1 / ((20 * T.k ^ 4 : ℕ) : ℝ))
    (1 / ((2 * T.k * w497490.w472919 (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ)) w418078 (by positivity) (fun f hf => (hc f hf).1)
    (w675730 _ _ hS hK (by rw [w735657]; omega))
    (fun f hf => ⟨w675730 _ _ hS (w618899 f hf).2.2.1 (by have := (w618899 f hf).2.2.2.1; rw [w735657]; omega),
      w675730 _ _ hS (w618899 f hf).2.2.2.2 (by rw [w735657]; show 1 + 1 ≤ _; omega)⟩)
    (w845738 r hr)
  exact ht.trans (add_le_add le_rfl w032394)

end w439130.v599322
