import P.M89658
import P.M00409

open scoped NNReal
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961

private theorem w029171 {J : ℝ} (w513829 : 0 ≤ J) (k : ℕ) :
    (J ^ (1 / 20 : ℝ)) ^ k = J ^ ((k : ℝ) / 20) := by
  rw [← Real.rpow_mul_natCast w513829]
  congr 1
  ring

private theorem w227145 {u : ℕ} (hu : 5 ≤ u) :
    ((2 ^ (u + 2) : ℕ) : ℝ) ≤ Real.exp u := by
  have hl := Real.log_two_lt_d9
  have w308160 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu' : (5 : ℝ) ≤ u := by exact_mod_cast hu
  have hle : ((u + 2 : ℕ) : ℝ) * Real.log 2 ≤ u := by
    push_cast
    nlinarith
  calc ((2 ^ (u + 2) : ℕ) : ℝ) = Real.exp (Real.log 2) ^ (u + 2) := by
        rw [Real.exp_log (by norm_num)]; push_cast; ring
    _ = Real.exp (((u + 2 : ℕ) : ℝ) * Real.log 2) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp u := Real.exp_le_exp.2 hle

private theorem w821778 {u N x t q : ℝ} (hu : 100 ≤ u) (hN : 1 ≤ N)
    (w070485 : N ≤ Real.exp u) (hx : 1 ≤ x) (hxu : x ≤ u) (hut : u ^ 20 ≤ t) (h2u : 2 * u ≤ t)
    (hxt : 2 + 11 * x * t ≤ t ^ 2)
    (w190203 : 0 ≤ q) (hq : q ≤ 300 * Real.exp (-10 * t)) :
    √(Real.binEntropy q + q * (x * (11 * t))) ≤ 1 / (40 * u ^ 6 * N * x) := by
  have w846707 : 0 ≤ t := le_trans (by positivity) hut
  have hu0 : 0 < u := by linarith
  have he : Real.exp (-10 * t) ≤ 1 / 1000 := by
    rw [show -10 * t = -(10 * t) by ring, Real.exp_neg, one_div]
    have h1 := Real.add_one_le_exp (10 * t)
    have hu2 : (100 : ℝ) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by norm_num) hu 2
    have : u ^ 2 ≤ u ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact inv_anti₀ (by norm_num) (by linarith)
  have w094685 : q ≤ 1 := by linarith
  have hs0 := Real.sqrt_nonneg q
  have hss := Real.mul_self_sqrt w190203
  have hs1 : √q ≤ 1 := Real.sqrt_le_one.mpr w094685
  have hqs : q ≤ √q :=
    calc q = √q * √q := hss.symm
      _ ≤ √q * 1 := mul_le_mul_of_nonneg_left hs1 hs0
      _ = √q := mul_one _
  have w931234 : Real.exp (-5 * t) ^ 2 = Real.exp (-10 * t) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  have hsq : √q ≤ 18 * Real.exp (-5 * t) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, w931234]; linarith [Real.exp_pos (-10 * t)]⟩
  have hY : Real.binEntropy q + q * (x * (11 * t)) ≤ 18 * t ^ 2 * Real.exp (-5 * t) :=
    calc Real.binEntropy q + q * (x * (11 * t)) ≤ 2 * √q + √q * (x * (11 * t)) :=
          add_le_add (w357961.w080701.v724198.w882061 w190203 w094685)
            (mul_le_mul_of_nonneg_right hqs (by positivity))
      _ = √q * (2 + 11 * x * t) := by ring
      _ ≤ (18 * Real.exp (-5 * t)) * t ^ 2 := mul_le_mul hsq hxt (by positivity) (by positivity)
      _ = 18 * t ^ 2 * Real.exp (-5 * t) := by ring
  have hc : 40 * u ^ 6 * N * x ≤ 40 * u ^ 7 * Real.exp u :=
    calc 40 * u ^ 6 * N * x ≤ 40 * u ^ 6 * Real.exp u * u := by gcongr
      _ = 40 * u ^ 7 * Real.exp u := by ring
  have hu3 : (28800 : ℝ) ≤ u ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hu 3
    norm_num at this
    linarith
  have w347995 : Real.exp u ^ 2 ≤ Real.exp t := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hte : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hT : 18 * t ^ 2 * (40 * u ^ 6 * N * x) ^ 2 ≤ Real.exp (5 * t) :=
    calc 18 * t ^ 2 * (40 * u ^ 6 * N * x) ^ 2 ≤ 18 * t ^ 2 * (40 * u ^ 7 * Real.exp u) ^ 2 := by
          gcongr
      _ = (28800 * u ^ 14) * t ^ 2 * Real.exp u ^ 2 := by ring
      _ ≤ (u ^ 3 * u ^ 14) * t ^ 2 * Real.exp t := by gcongr
      _ = u ^ 17 * t ^ 2 * Real.exp t := by ring
      _ ≤ t * t ^ 2 * Real.exp t := by
          gcongr
          exact (pow_le_pow_right₀ (by linarith) (by norm_num)).trans hut
      _ = t ^ 3 * Real.exp t := by ring
      _ ≤ Real.exp t ^ 3 * Real.exp t := by gcongr
      _ ≤ Real.exp (5 * t) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hcpos : 0 < 40 * u ^ 6 * N * x := by positivity
  refine Real.sqrt_le_iff.2 ⟨by positivity, hY.trans ?_⟩
  rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
  calc 18 * t ^ 2 * Real.exp (-5 * t) * (40 * u ^ 6 * N * x) ^ 2
      = 18 * t ^ 2 * (40 * u ^ 6 * N * x) ^ 2 * Real.exp (-5 * t) := by ring
    _ ≤ Real.exp (5 * t) * Real.exp (-5 * t) := by gcongr
    _ = 1 := by rw [← Real.exp_add]; norm_num

private theorem w044301 {d J t : ℝ} {U : ℕ} (hd : d ≤ Real.exp t) (hJ1 : 1 ≤ J)
    (w513829 : J ≤ Real.exp t) (hU : (2 * U ^ 13 : ℝ) < Real.exp t) (ht : 100 ≤ t) :
    ∃ 𝒬 : Finset Nat.Primes, (∀ q ∈ 𝒬, 2 * U ^ 13 < (q : ℕ) ∧ Real.log (q : ℕ) ≤ t ^ 2) ∧
      d * J ^ 6 < 𝒬.card := by
  set e := Real.exp t with he
  have he1 : 1 ≤ e := Real.one_le_exp (by linarith)
  have he0 : 0 ≤ e := by linarith
  have hte : 1 + t ≤ e := by linarith [Real.add_one_le_exp t]
  have w114976 : (361 : ℝ) ^ 2 ≤ e := by
    have : (361 : ℝ) ^ 2 ≤ t ^ 6 / 720 := by
      have := pow_le_pow_left₀ (by norm_num) ht 6
      linarith
    have w911673 := Real.pow_div_factorial_le_exp (x := t) (by linarith) 6
    norm_num [Nat.factorial] at w911673
    linarith
  refine ⟨w439130.E.w716541 e, fun q hq => ?_, ?_⟩
  · obtain ⟨-, w094685, w423175⟩ := w439130.E.w178017.w387030 he0 hq
    have w500233 : e ≤ e ^ 10 := le_self_pow₀ he1 (by norm_num)
    refine ⟨by exact_mod_cast hU.trans_le (w500233.trans w094685), ?_⟩
    have w190203 : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.pos
    rw [Real.log_le_iff_le_exp w190203]
    calc ((q : ℕ) : ℝ) ≤ 2 * e ^ 10 := w423175
      _ ≤ Real.exp 1 * Real.exp (10 * t) := by
          gcongr
          · linarith [Real.add_one_le_exp 1]
          · rw [he, ← Real.exp_nat_mul]; norm_num
      _ = Real.exp (1 + 10 * t) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (t ^ 2) := Real.exp_le_exp.2 (by nlinarith)
  · rw [w439130.E.w178017.w522980]
    have hc := w439130.E.w178017.w727035.w180942 e w114976
    have w689903 : 1 < e := by linarith
    calc d * J ^ 6 ≤ e * e ^ 6 := by
          gcongr
      _ = e ^ 7 := by ring
      _ < e ^ 9 := pow_lt_pow_right₀ w689903 (by norm_num)
      _ ≤ _ := hc

theorem w059235 : w161452 := by
  intro hB A n S₀ S b C Q V U p j₀ J t G Ω hP
  obtain ⟨w605702, w129739, -, ⟨w224432, -, -⟩, -, w984259, w275207, w592256, hcard, w381003, w771616, hnt⟩ := hB hP
  obtain ⟨⟨hQ, hn, w293824, w134693, hUt⟩, -, -, ⟨w430034, w795580⟩, ⟨-, -, -, w240261⟩, -⟩ := hP.par
  have w946225 := hP.w641148.w115411
  obtain ⟨w382967, w436986, w651459, w973163, w977435, -, w726778, eη⟩ := hP.above.eq
  have hN := hP.num
  have w906024 : (20 : ℝ) ≤ J := hP.w641148.w144903
  have w632629 : 0 ≤ J := by linarith
  set w : ℝ := J ^ (1 / 20 : ℝ)
  have w462571 := w029171 w632629
  have w638318 : w ^ 20 = J := by rw [w462571]; norm_num
  have e2 : J ^ (1 / 10 : ℝ) = w ^ 2 := by rw [w462571]; norm_num
  have w033666 : J ^ (1 / 5 : ℝ) = w ^ 4 := by rw [w462571]; norm_num
  have w574061 : J ^ (1 / 4 : ℝ) = w ^ 5 := by rw [w462571]; norm_num
  have w260827 : J ^ (11 / 2 : ℝ) = w ^ 110 := by rw [w462571]; norm_num
  have hw1 : 1 ≤ w := Real.one_le_rpow (by linarith) (by norm_num)
  have hVU : V ≤ U := (Nat.le_mul_of_pos_left V (by positivity)).trans w224432
  have w011666 : 100 ≤ U :=
    calc 100 ≤ Q := hQ
      _ ≤ Q ^ 100 := Nat.le_self_pow (by norm_num) Q
      _ ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ U := w224432
  have hu : (100 : ℝ) ≤ U := by exact_mod_cast w011666
  have hu1 : (1 : ℝ) ≤ U := by linarith
  have hu0 : (0 : ℝ) < U := by linarith
  have w573381 : (V : ℝ) ≤ U := by exact_mod_cast hVU
  have w503594 : (8 : ℝ) ≤ V := by exact_mod_cast w134693
  have w525085 : 10 * n ≤ U :=
    calc 10 * n ≤ Q * Q := Nat.mul_le_mul (by omega) w293824
      _ = Q ^ 2 := (sq Q).symm
      _ ≤ Q ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ U := w224432
  have w247376 : (n : ℝ) ≤ U := by exact_mod_cast (show n ≤ U by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have w483340 : ∀ k ≤ 60, (U : ℝ) ^ k ≤ t := fun k hk => (pow_le_pow_right₀ hu1 hk).trans hUt
  have hut : (U : ℝ) ≤ t := by simpa using w483340 1 (by norm_num)
  have w038255 : 1 ≤ t := hu1.trans hut
  have w846707 : 0 ≤ t := by linarith
  have w239942 : (1 : ℝ) ≤ S.lam := (one_le_pow₀ w038255).trans w605702
  rw [e2] at w129739
  rw [w033666] at w381003
  rw [w574061] at w771616
  have w895881 : t ≤ w := by
    have w294286 : t ^ 2 ≤ w ^ 2 :=
      calc t ^ 2 ≤ t ^ 20 * t ^ 29 := by
            rw [← pow_add]; exact pow_le_pow_right₀ w038255 (by norm_num)
        _ ≤ S.lam * t ^ 29 := by gcongr
        _ ≤ w ^ 2 := w129739
    nlinarith only [w294286, w846707, hw1]
  have w815067 : (S.lam : ℝ) ≤ w ^ 2 :=
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ w038255)).trans w129739
  have huw : ∀ k ≤ 60, (U : ℝ) ^ k ≤ w := fun k hk => (w483340 k hk).trans w895881
  have hmul : ∀ (c : ℝ) (k : ℕ), c ≤ 100 → k < 60 → c * (U : ℝ) ^ k ≤ w := fun c k hc hk =>
    calc c * (U : ℝ) ^ k ≤ U * (U : ℝ) ^ k := by gcongr; linarith
      _ = (U : ℝ) ^ (k + 1) := by ring
      _ ≤ w := huw (k + 1) (by omega)
  have w611656 : ∀ (c : ℝ) (k : ℕ), 0 ≤ c → c ≤ 100 → k < 59 → c * (U : ℝ) ^ k * V ≤ w :=
    fun c k hc0 hc hk =>
    calc c * (U : ℝ) ^ k * V ≤ c * (U : ℝ) ^ k * U := by gcongr
      _ = c * (U : ℝ) ^ (k + 1) := by ring
      _ ≤ w := hmul c (k + 1) hc (by omega)
  have w014727 : J ≤ V * J := le_mul_of_one_le_left w632629 (by linarith)
  have w912962 : (2000 : ℝ) ≤ t := by
    have := pow_le_pow_left₀ (by norm_num) hu 2
    linarith [w483340 2 (by norm_num)]
  have w603626 : (1000 : ℝ) ≤ Real.exp (10 * t) := by linarith [Real.add_one_le_exp (10 * t)]
  have w754067 := mul_le_mul_of_nonneg_right hnt w846707
  have hte : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hNe : (((2 ^ (U + 2) : ℕ) : ℝ)) ≤ Real.exp U := w227145 (by omega)
  have hN1 : (1 : ℝ) ≤ ((2 ^ (U + 2) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  refine ⟨⟨w011666, hn, w525085⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩,
    ⟨Real.exp_pos _, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, w038255, ?_⟩, ⟨?_, w795580, ?_, ?_⟩, ?_⟩
  · change (U : ℝ) ^ 30 ≤ S.lam
    exact (w483340 30 (by norm_num)).trans ((le_self_pow₀ w038255 (by norm_num)).trans w605702)
  · change (S.lam : ℝ) ^ 2 / 3 ≤ S.κ
    rw [w977435, w973163]
    linarith [hN.w927159.1, hN.w927159.2.1]
  · change S.κ ≤ 2 / 5 * (S.lam : ℝ) ^ 2
    rw [w977435, w973163]
    exact hN.w927159.2.2.2
  · change U ^ 15 * ⌈(U : ℝ) ^ 9 * S.lam⌉₊ ≤ S.w392597
    have hx : 1 ≤ (U : ℝ) ^ 9 * S.lam := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu1) w239942
    have hc : (⌈(U : ℝ) ^ 9 * S.lam⌉₊ : ℝ) ≤ 2 * ((U : ℝ) ^ 9 * S.lam) := by
      linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ (U : ℝ) ^ 9 * S.lam)]
    have w777271 : 2 * (U : ℝ) ^ 24 ≤ t ^ 29 :=
      calc 2 * (U : ℝ) ^ 24 ≤ U * (U : ℝ) ^ 24 := by gcongr; linarith
        _ = (U : ℝ) ^ 25 := by ring
        _ ≤ t := w483340 25 (by norm_num)
        _ ≤ t ^ 29 := le_self_pow₀ w038255 (by norm_num)
    have : (U : ℝ) ^ 15 * ⌈(U : ℝ) ^ 9 * S.lam⌉₊ ≤ S.w392597 :=
      calc (U : ℝ) ^ 15 * ⌈(U : ℝ) ^ 9 * S.lam⌉₊ ≤ (U : ℝ) ^ 15 * (2 * ((U : ℝ) ^ 9 * S.lam)) := by
            gcongr
        _ = 2 * (U : ℝ) ^ 24 * S.lam := by ring
        _ ≤ t ^ 29 * S.lam := by gcongr
        _ ≤ w ^ 2 := by linarith
        _ ≤ w ^ 4 := pow_le_pow_right₀ hw1 (by norm_num)
        _ ≤ S.w392597 := w381003
    exact_mod_cast this
  · change (U : ℝ) ^ 16 * (U * (S.lam : ℝ) ^ 2 * (V * J)) ≤ S.w806956
    rw [w726778, hN.w806956, ← w638318]
    have w299581 := w611656 1 17 (by norm_num) (by norm_num) (by norm_num)
    calc (U : ℝ) ^ 16 * (U * (S.lam : ℝ) ^ 2 * (V * w ^ 20))
        = (1 * U ^ 17 * V) * (S.lam : ℝ) ^ 2 * w ^ 20 := by ring
      _ ≤ w * (w ^ 2) ^ 2 * w ^ 20 := by gcongr
      _ = w ^ 25 := by ring
      _ ≤ w ^ 60 := pow_le_pow_right₀ hw1 (by norm_num)
      _ = (w ^ 20) ^ 3 := by ring
  · change S.v159054 ≤ 1
    exact w592256.trans ((div_le_one (by linarith)).2 w038255)
  · change 2 * U ^ 13 < S.pmin
    rw [w436986]
    have hp := hN.pmin
    rw [← w638318] at hp
    have : (2 * U ^ 13 : ℝ) < S₀.pmin :=
      calc (2 * U ^ 13 : ℝ) < U * U ^ 13 := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = (U : ℝ) ^ 14 := by ring
        _ ≤ w := huw 14 (by norm_num)
        _ ≤ (w ^ 20) ^ 10 := by rw [← pow_mul]; exact le_self_pow₀ hw1 (by norm_num)
        _ ≤ S₀.pmin := hp
    exact_mod_cast this
  · change (U : ℝ) ^ 60 * (S.c₀ * (S.w392597 : ℝ) ^ 3) ≤ V * J
    rw [w382967]
    have w264636 := w483340 60 le_rfl
    refine le_trans ?_ w014727
    calc (U : ℝ) ^ 60 * (2000 * (S.w392597 : ℝ) ^ 3) = ((U : ℝ) ^ 60 * 2000) * (S.w392597 : ℝ) ^ 3 := by ring
      _ ≤ (t * t) * (w ^ 5) ^ 3 := by gcongr
      _ ≤ (w * w) * (w ^ 5) ^ 3 := by gcongr
      _ = w ^ 17 := by ring
      _ ≤ w ^ 20 := pow_le_pow_right₀ hw1 (by norm_num)
      _ = J := w638318
  · change (U : ℝ) ^ 15 * S.w456622 ≤ J ^ (11 / 2 : ℝ)
    rw [w260827]
    have hl' : S.w456622 ≤ 24 * (w ^ 20) ^ 5 := by rw [w638318]; exact w275207
    have w777271 := hmul 24 15 (by norm_num) (by norm_num)
    calc (U : ℝ) ^ 15 * S.w456622 ≤ (U : ℝ) ^ 15 * (24 * (w ^ 20) ^ 5) := by gcongr
      _ = (24 * (U : ℝ) ^ 15) * w ^ 100 := by ring
      _ ≤ w * w ^ 100 := by gcongr
      _ = w ^ 101 := by ring
      _ ≤ w ^ 110 := pow_le_pow_right₀ hw1 (by norm_num)
  · change 40 * S.w392597 * ((U : ℝ) ^ 14 * (U * (S.lam : ℝ) ^ 2 * (V * J))) / S.η ≤ J ^ (11 / 2 : ℝ)
    rw [eη, hN.η, inv_pow, div_inv_eq_mul, w260827, ← w638318]
    have w560937 := w611656 40 15 (by norm_num) (by norm_num) (by norm_num)
    calc 40 * S.w392597 * ((U : ℝ) ^ 14 * (U * (S.lam : ℝ) ^ 2 * (V * w ^ 20))) * (w ^ 20) ^ 2
        = (40 * (U : ℝ) ^ 15 * V) * S.w392597 * (S.lam : ℝ) ^ 2 * w ^ 60 := by ring
      _ ≤ w * w ^ 5 * (w ^ 2) ^ 2 * w ^ 60 := by gcongr
      _ = w ^ 70 := by ring
      _ ≤ w ^ 110 := pow_le_pow_right₀ hw1 (by norm_num)
  · change (U : ℝ) ^ 15 * (V * J) ^ 2 ≤ J ^ (11 / 2 : ℝ)
    rw [w260827, ← w638318]
    have w147580 := w611656 1 15 (by norm_num) (by norm_num) (by norm_num)
    have hV2 : (V : ℝ) ^ 2 ≤ (U : ℝ) * V := by rw [sq]; gcongr
    calc (U : ℝ) ^ 15 * (V * w ^ 20) ^ 2 = (U : ℝ) ^ 15 * V ^ 2 * (w ^ 20) ^ 2 := by ring
      _ ≤ (U : ℝ) ^ 15 * (U * V) * (w ^ 20) ^ 2 := by gcongr
      _ = (1 * (U : ℝ) ^ 16 * V) * (w ^ 20) ^ 2 := by ring
      _ ≤ w * (w ^ 20) ^ 2 := by gcongr; exact w611656 1 16 (by norm_num) (by norm_num) (by norm_num)
      _ = w ^ 41 := by ring
      _ ≤ w ^ 110 := pow_le_pow_right₀ hw1 (by norm_num)
  · change (U : ℝ) ^ 2 * J ^ (11 / 2 : ℝ) < S.card
    rw [w260827]
    have hc' : (w ^ 20) ^ 8 ≤ S.card := by rw [w638318]; exact hcard
    calc (U : ℝ) ^ 2 * w ^ 110 < (U : ℝ) ^ 3 * w ^ 110 :=
          mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by linarith) (by norm_num)) (by positivity)
      _ ≤ w * w ^ 110 := by gcongr; exact huw 3 (by norm_num)
      _ = w ^ 111 := by ring
      _ ≤ w ^ 160 := pow_le_pow_right₀ hw1 (by norm_num)
      _ = (w ^ 20) ^ 8 := by ring
      _ ≤ S.card := hc'
  · change Real.exp (-10 * t) ≤ 1 / 1000
    rw [show -10 * t = -(10 * t) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) w603626
  · change (U : ℝ) ^ 20 * ((2 ^ (U + 2) : ℕ) : ℝ) * Real.exp (n * S.w794754 - t ^ 2) ≤
      Real.exp (-10 * t)
    rw [w651459, hN.w794754]
    have w734427 : n * (11 * t) - t ^ 2 ≤ -20 * t := by linarith
    have hA : (U : ℝ) ^ 20 * ((2 ^ (U + 2) : ℕ) : ℝ) ≤ Real.exp (10 * t) :=
      calc (U : ℝ) ^ 20 * ((2 ^ (U + 2) : ℕ) : ℝ) ≤ t * Real.exp U := by
            gcongr; exact w483340 20 (by norm_num)
        _ ≤ Real.exp t * Real.exp t := by
            gcongr
        _ = Real.exp (2 * t) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (10 * t) := Real.exp_le_exp.2 (by linarith)
    calc (U : ℝ) ^ 20 * ((2 ^ (U + 2) : ℕ) : ℝ) * Real.exp (n * (11 * t) - t ^ 2)
        ≤ Real.exp (10 * t) * Real.exp (-20 * t) := by gcongr
      _ = Real.exp (-10 * t) := by rw [← Real.exp_add]; ring_nf
  · change 0 ≤ S.w794754
    rw [w651459, hN.w794754]
    linarith
  · change 1 ≤ 2 ^ (U + 2)
    exact Nat.one_le_two_pow
  · change ∀ q, 0 ≤ q → q ≤ 300 * Real.exp (-10 * t) →
      (U : ℝ) * ((2 ^ (U + 2) : ℕ) : ℝ) * S.w176568 q ≤ (S.lam : ℝ) / (U : ℝ) ^ 5 / 10
    intro q w190203 hq
    have hxt : 2 + 11 * (n : ℝ) * t ≤ t ^ 2 := by linarith
    have h2u : 2 * (U : ℝ) ≤ t := by
      have := mul_le_mul_of_nonneg_right hu hu0.le
      linarith [w483340 2 (by norm_num)]
    have hs := w821778 hu hN1 hNe hn1 w247376 (w483340 20 (by norm_num)) h2u hxt w190203 hq
    rw [← hN.w794754, ← w651459] at hs
    have hc0 : (0 : ℝ) < 40 * (U : ℝ) ^ 6 * ((2 ^ (U + 2) : ℕ) : ℝ) * n := by positivity
    unfold v501792.w176568
    calc (U : ℝ) * ((2 ^ (U + 2) : ℕ) : ℝ) *
          (4 * ((S.lam : ℝ) * n) * √(Real.binEntropy q + q * (n * S.w794754)))
        ≤ (U : ℝ) * ((2 ^ (U + 2) : ℕ) : ℝ) *
          (4 * ((S.lam : ℝ) * n) * (1 / (40 * (U : ℝ) ^ 6 * ((2 ^ (U + 2) : ℕ) : ℝ) * n))) := by
          gcongr
      _ = (S.lam : ℝ) / (U : ℝ) ^ 5 / 10 := by
          field_simp
          ring
  · change (U : ℝ) ^ 36 * (t + t ^ 2) ≤ V * J
    refine le_trans ?_ w014727
    have w859713 := hmul 2 36 (by norm_num) (by norm_num)
    calc (U : ℝ) ^ 36 * (t + t ^ 2) ≤ (U : ℝ) ^ 36 * (t ^ 2 + t ^ 2) := by
          gcongr
          exact le_self_pow₀ w038255 (by norm_num)
      _ = (2 * (U : ℝ) ^ 36) * t ^ 2 := by ring
      _ ≤ w * w ^ 2 := by gcongr
      _ = w ^ 3 := by ring
      _ ≤ w ^ 20 := pow_le_pow_right₀ hw1 (by norm_num)
      _ = J := w638318
  · change w848556 A.F ≤ V * J
    refine le_trans ?_ w014727
    have w431676 : 0 ≤ w213190 A.F n := by unfold w213190; positivity
    have hdiff := hP.par.size.2.1
    have w146387 : (1 : ℝ) ≤ (Q : ℝ) ^ 100 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ Q))
    rcases le_or_gt 0 (w848556 A.F) with h0 | h0
    · calc w848556 A.F ≤ (Q : ℝ) ^ 100 * w848556 A.F := le_mul_of_one_le_left h0 w146387
        _ ≤ (Q : ℝ) ^ 100 * (w740804 A.F + w848556 A.F + w213190 A.F n) := by
            gcongr
            linarith
        _ ≤ J := w240261
    · linarith
  · change (U : ℝ) ≤ t ^ 2
    exact hut.trans (le_self_pow₀ w038255 (by norm_num))
  · change w995773 A S.c₀
    rw [w382967]
    exact hP.w771921
  · change (U : ℝ) ^ 50 * (U * (S.lam : ℝ) ^ 2 * (V * J)) ≤ S.w806956
    rw [w726778, hN.w806956, ← w638318]
    have w899229 := w611656 1 51 (by norm_num) (by norm_num) (by norm_num)
    calc (U : ℝ) ^ 50 * (U * (S.lam : ℝ) ^ 2 * (V * w ^ 20))
        = (1 * U ^ 51 * V) * (S.lam : ℝ) ^ 2 * w ^ 20 := by ring
      _ ≤ w * (w ^ 2) ^ 2 * w ^ 20 := by gcongr
      _ = w ^ 25 := by ring
      _ ≤ w ^ 60 := pow_le_pow_right₀ hw1 (by norm_num)
      _ = (w ^ 20) ^ 3 := by ring
  · change S.η ≤ 1
    rw [eη, hN.η, inv_pow]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  · change ∃ 𝒬 : Finset Nat.Primes, (∀ q ∈ 𝒬, 2 * U ^ 13 < (q : ℕ) ∧ Real.log (q : ℕ) ≤ t ^ 2) ∧
      A.dim * J ^ (11 / 2 : ℝ) < 𝒬.card
    have w757178 : J ≤ Real.exp t := (Real.log_le_iff_le_exp (by linarith)).1 w946225
    have hdU : A.dim ≤ (2 : ℝ) ^ U := by
      have hd := Nat.le_pow_clog (by norm_num : 1 < 2) (Module.finrank ℚ A.F)
      have hc : Nat.clog 2 (Module.finrank ℚ A.F) ≤ U := by
        have := w430034
        unfold v436608 at this
        omega
      unfold v166225.dim
      exact_mod_cast hd.trans (Nat.pow_le_pow_right (by norm_num) hc)
    have hde : A.dim ≤ Real.exp t :=
      calc A.dim ≤ (2 : ℝ) ^ U := hdU
        _ ≤ ((2 ^ (U + 2) : ℕ) : ℝ) := by
            push_cast
            exact pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ Real.exp U := hNe
        _ ≤ Real.exp t := Real.exp_le_exp.2 hut
    have w494636 : (2 * U ^ 13 : ℝ) < Real.exp t :=
      calc (2 * U ^ 13 : ℝ) < U * U ^ 13 := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = (U : ℝ) ^ 14 := by ring
        _ ≤ t := w483340 14 (by norm_num)
        _ < Real.exp t := by linarith [Real.add_one_le_exp t]
    obtain ⟨𝒬, w384668, w912259⟩ := w044301 hde (by linarith) w757178 w494636 (by linarith)
    refine ⟨𝒬, w384668, lt_of_le_of_lt ?_ w912259⟩
    have h0 : 0 ≤ A.dim := by linarith [A.w943592]
    gcongr
    rw [w260827, ← w638318, ← pow_mul]
    exact pow_le_pow_right₀ hw1 (by norm_num)

end w439130.w906888.w682013.v992012
