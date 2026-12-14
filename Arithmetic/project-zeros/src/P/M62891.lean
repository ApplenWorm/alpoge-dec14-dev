module

public import P.M53687
public import P.M24607
public import P.M54296

public import P.M67358
public import P.M64007
public import P.M19526
public import P.M49071
public import P.M90103
public import P.M79177
public import P.M47371

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w153456

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400 w920300.v307400.v001542

set_option maxHeartbeats 800000 in
theorem w998421 (hS : w416668) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (w716763 : ℝ), 2 ≤ w716763 → w152899 e N 1 w716763 → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : w131897 → Box Q) (Z : w131897 → Box N), w369767 (v908891 B' Z) → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : w904492.v999155 w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = w320320 (ν u)) → (∀ u, D.R u = R) →
      (∀ u : Fin k, D.z u.castSucc = w904492.w381057 R (σ' • (w884070 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y (v908891 B' Z))) →
      D.g (Fin.last k) = w904492.w004295 OnePoint.infty →
      D.z (Fin.last k) = w904492.w381057 R (hi.toNNReal • w851296 w.A.tow058570 (w201639 e Z) ⊞₂
        hi.toNNReal • w851296 w.A.tow058570 (w201639 e B')) →
      k * σ' * w249205 sc.n st + hi * w849750 e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log w716763 / w716763) + k)) / 2 + k * σ' * (sc.T ^ c₁)⁻¹) ≤
        w530770 (D.v565840.v892529 ((s : ℚ), 1)) ((w479061 e (fun α => (J α).tow223076.tow889322) s).Y (fun o => w961946 (B' o) (Z o))) := by
  obtain ⟨w593578, hP⟩ := w037233.w019257 hS (c₁ + 8)
  obtain ⟨cS, w429428⟩ := w576089.swap hS (c₁ + 8)
  obtain ⟨cN, hN⟩ := w753601.w753587 hS
  obtain ⟨w929975, hA⟩ := w947691.w187630 hS (c₁ + 8)
  refine ⟨w593578 + cS + cN + w929975 + 3 * c₁ + 1000, ?_⟩
  intro c hc w sc g w907243 hG Pl w776805 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hsupp hhi hlh w716763 w605446 w328243 Θ w394628
    w870383 J k ν hν w809222 w602379 w198784 σ' hσ1 w733617 w293437 hΛ R hR1 w804568 w043364 B' Z hU s w944985 w109850 D w105040 w054985 hDz w279917 w530513
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w743664 : sc.T ≤ sc.G := sc.w935568
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w404670 : (0 : ℝ) < sc.T := by linarith
  set t : ℝ := (sc.T ^ (c₁ + 8))⁻¹ with w709570
  have w846707 : 0 < t := by rw [w709570]; exact inv_pos.mpr (pow_pos w404670 _)
  have w795835 : (100 : ℝ) ≤ sc.T ^ (c₁ + 8) := w879478.trans (le_self_pow₀ w857782 (by omega))
  have w284934 : t ≤ 1 / 100 := by
    rw [w709570, one_div]; exact inv_anti₀ (by norm_num) w795835
  have htc : (sc.T ^ c₁)⁻¹ = sc.T ^ 8 * t := by
    rw [w709570, pow_add]; field_simp
  have w313674 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have w752295 : (k : ℝ) ≤ sc.T := w602379.trans w313674
  have w471488 : (3 : ℝ) ≤ k := by exact_mod_cast w809222
  have w259957 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have w206306 : 1 ≤ lo := w259957.trans w733617
  have w076323 : (1 : ℝ) ≤ hi := w206306.trans hlh
  have w732630 : (0 : ℝ) ≤ σ' := by linarith
  have w800729 : (σ' : ℝ) + hi ≤ k * σ' := by
    have := mul_le_mul_of_nonneg_right w471488 w732630
    linarith
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T := hC.card_le.trans w313674
  obtain ⟨P0, hP0⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.w654244
    rw [h, Finset.sum_empty] at this
    norm_num at this
  have w180309 : (7 : ℝ) ≤ sc.Y :=
    (by exact_mod_cast sc.ω.w899016 P0 hP0 : (7 : ℝ) ≤ ((P0 : ℕ) : ℝ)).trans (sc.w694196 P0 hP0).2
  have w146394 : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans w180309
  have w143865 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have w517172 : (sc.n : ℝ) ≤ sc.T := by
    have := mul_le_mul_of_nonneg_left w146394 w143865
    linarith [sc.w746105]
  have w459353 : (m : ℝ) ≤ sc.T := (by exact_mod_cast hC.depth : (m : ℝ) ≤ sc.n).trans w517172
  have w869645 : ∀ α, Real.log (Q α) ≤ sc.T := fun α => (hC.w328857 α).trans (by linarith)
  obtain ⟨D', hg', hR', w539228, w875541, w752278, w572684, w399197⟩ :=
    w429428 c (by omega) w sc g w907243 hG e st m l L q₀ N Q H hC J ν w602379 w198784 σ' hσ1 hi (w733617.trans hlh) w293437 R hR1 w804568
      w043364 B' Z hU D w054985 hDz w530513
  have w690640 := hN c (by omega) w sc g w907243 hG e st m l L q₀ N Q H hC lo hi hsupp hhi hlh w206306 sc.T w459353 w869645 J
  have w105442 := hN c (by omega) w sc g w907243 hG e st m l L q₀ N Q H hC lo hi hsupp hhi hlh w206306 Θ w394628 w870383 J
  set Y := (w479061 e (fun α => (J α).tow223076.tow889322) s).Y (fun o => w961946 (B' o) (Z o)) with w850221
  have w306891 : 4 * (Fintype.card σ : ℝ) * (m + sc.T + 1) ≤ (4 * sc.T) ^ 2 := by
    have a : (Fintype.card σ : ℝ) * (m + sc.T + 1) ≤ sc.T * (3 * sc.T) :=
      mul_le_mul hcard (by linarith) (by have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m); linarith) (by linarith)
    have b : (4 * sc.T) ^ 2 = 16 * (sc.T * sc.T) := by ring
    have c' : 0 ≤ sc.T * sc.T := mul_nonneg w404670.le w404670.le
    linarith
  have w981415 : w225675 Y ≤ 4 * sc.T :=
    w926797.w986281 (w603083 _) (by linarith) ((w690640 s w944985 B' Z hU).1.trans w306891)
  have w274705 : ∀ u : Fin k, w225675 ((w884070 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y (v908891 B' Z)) ≤ 4 * sc.T := fun u =>
    w926797.w986281 (w603083 _) (by linarith) ((w690640 (ν u) (w198784 u) B' Z hU).2.1.trans w306891)
  have w484146 : w225675 (w851296 w.A.tow058570 (w201639 e Z) ⊞₂ w851296 w.A.tow058570 (w201639 e B')) ≤ 4 * sc.T :=
    w926797.w986281 (w603083 _) (by linarith) ((w690640 s w944985 B' Z hU).2.2.trans w306891)
  set η : ℝ := ((σ' : ℝ) + hi) * t + 4 with w978582
  set w048350 : ℝ := η + 4 * ((σ' : ℝ) + hi) * sc.T with w699802
  have w555552 : (0 : ℝ) ≤ (σ' : ℝ) + hi := by linarith
  have w458178 : 0 ≤ η := by rw [w978582]; have := mul_nonneg w555552 w846707.le; linarith
  have w038255 : t ≤ 1 := w284934.trans (by norm_num)
  have w807206 : η ≤ 5 * ((σ' : ℝ) + hi) := by
    have := mul_le_mul_of_nonneg_left w038255 w555552
    rw [w978582]; linarith
  have w513081 : w048350 ≤ 10 * ((σ' : ℝ) + hi) * sc.T := by
    have := mul_le_mul_of_nonneg_left w857782 w555552
    rw [w699802]; linarith
  have w456160 : ∀ u : Fin k, dist (D'.z u.castSucc) (σ' • (w884070 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y (v908891 B' Z)) ≤ η := fun u =>
    (w752278 u).trans (by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ hi) w846707.le
      rw [w978582]; linarith)
  have w632256 : dist (D'.z (Fin.last k)) (hi.toNNReal • w851296 w.A.tow058570 (w201639 e Z) ⊞₂ hi.toNNReal • w851296 w.A.tow058570 (w201639 e B')) ≤ η := w572684.trans (by
    have := mul_nonneg w732630 w846707.le
    rw [w978582]; linarith)
  have w051239 : ∀ u, w225675 (D'.z u) ≤ w048350 := by
    intro u
    induction u using Fin.lastCases with
    | last =>
      have h1 := w926797.w928424 (D'.z (Fin.last k)) (hi.toNNReal • w851296 w.A.tow058570 (w201639 e Z) ⊞₂ hi.toNNReal • w851296 w.A.tow058570 (w201639 e B'))
      have h2 : w225675 (hi.toNNReal • w851296 w.A.tow058570 (w201639 e Z) ⊞₂ hi.toNNReal • w851296 w.A.tow058570 (w201639 e B')) ≤ hi * (4 * sc.T) := by
        rw [← w903466.w658576, w903466.w889675, Real.coe_toNNReal _ (by linarith)]
        exact mul_le_mul_of_nonneg_left w484146 (by linarith)
      have h3 := mul_nonneg w732630 w404670.le
      rw [w699802]; linarith
    | cast u =>
      have h1 := w926797.w928424 (D'.z u.castSucc) (σ' • (w884070 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y (v908891 B' Z))
      have h2 : w225675 (σ' • (w884070 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y (v908891 B' Z)) ≤ σ' * (4 * sc.T) := by
        rw [w903466.w889675]; exact mul_le_mul_of_nonneg_left (w274705 u) (by positivity)
      have h3 := mul_nonneg (by linarith : (0 : ℝ) ≤ hi) w404670.le
      have h4 := w456160 u
      rw [w699802]; linarith
  have w235439 : ∀ u : Fin k, D'.g u.castSucc = w320320 (ν u) := fun u => by rw [hg']; exact w105040 u
  have w360881 : D'.g (Fin.last k) = w904492.w004295 OnePoint.infty := by rw [hg']; exact w279917
  have w869096 := hP c (by omega) w sc g w907243 hG e st m l L q₀ N Q H hC lo hi hsupp hhi hlh J ν hν w809222 w602379 w198784 σ'
    hσ1 w733617 w293437 hΛ B' Z hU s w944985 w109850 D' w235439 w360881 η w048350 w458178 w807206 w513081 w051239 w456160 w632256
  have w651203 : w369767 (fun o => w961946 (B' o) (Z o)) := v477383.w723595 w876560 (v908891 B' Z) hU
  have hy : w.v090508 Y (sc.G ^ 4) (sc.G ^ 20) t :=
    hA c (by omega) w sc g w907243 hG e st m l L q₀ N Q H hC J s w944985 _ w651203
  have hy0 : Y.v463997 = 0 := (w479061 e (fun α => (J α).tow223076.tow889322) s).mean _ w651203
  have w119855 : 1 ≤ H := hC.w587268
  have w701380 : ∀ x : ℝ, |x| ≤ H → Real.log (1 + |x|) ≤ sc.T ^ 2 := by
    intro x hx
    have h1 : Real.log (1 + |x|) ≤ Real.log (2 * H) := Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) (ne_of_gt (by linarith))] at h1
    have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have h3 := hC.w821431
    have h4 := mul_le_mul_of_nonneg_right w879478 w404670.le
    have h5 : sc.T ^ 2 = sc.T * sc.T := sq _
    linarith
  have w463900 : ∀ v, Real.log (1 + |(ν v : ℝ)|) ≤ sc.T ^ 2 := fun v =>
    w701380 _ (w198784 v)
  have w931515 : Real.log (1 + |(s : ℝ)|) ≤ sc.T ^ 2 := w701380 _ w944985
  set S : ℝ := 2 * (D'.w492462 : ℝ) + sc.G ^ 4 + 2 with w677583
  have w181890 : (D'.w492462 : ℝ) = (k + 1) * R := by
    unfold w904492.v999155.w492462
    simp only [hR', Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    push_cast; ring
  have w660723 : (2 : ℝ) ≤ R := by
    have : (0 : ℝ) ≤ (σ' : ℝ) * sc.G ^ 5 := mul_nonneg w732630 (pow_nonneg (by linarith) 5)
    linarith
  have w221479 : (1 : ℝ) ≤ D'.w492462 := by
    rw [w181890]
    have := mul_le_mul (by linarith : (1 : ℝ) ≤ k + 1) (by linarith : (1 : ℝ) ≤ R) zero_le_one (by linarith)
    linarith
  have w417284 : (1 : ℝ) ≤ sc.G := by linarith
  set X : ℝ := (σ' : ℝ) * sc.G * sc.T with w836095
  have w037248 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have w780815 : (D'.w492462 : ℝ) ≤ 2 * X ^ 8 := by
    rw [w181890]; exact w926797.w399750 w857782 w743664 w259957 w752295 (by linarith) w043364
  have w404943 : 0 ≤ ∑ v, w.d.D (D'.z v) := Finset.sum_nonneg fun v _ => v622112.w285291 w.d (w539228 v)
  have w886503 : ∑ v, w.d.D (D'.z v) ≤ 4 * X ^ 23 := by
    have h1 : ∑ v, w.d.D (D'.z v) ≤ ∑ _v : Fin (k + 1), ((σ' : ℝ) + hi) * sc.G ^ 20 :=
      Finset.sum_le_sum fun v _ => w875541 v
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    push_cast at h1
    exact w926797.w555205 w857782 w743664 w259957 w752295 w037248 w800729 (by linarith) h1
  have w619423 := w229260.w081858 (w492462 := (D'.w492462 : ℝ)) (w696289 := ∑ v, w.d.D (D'.z v)) (t := t) (S := S)
    w879478 w743664 w259957 w221479 w780815 w404943 w886503 hΛ (by omega) w709570 w677583
  have w459112 : w922166 w D' sc.T + (w499288 w D' sc.T + sc.G ^ 20 + 2000 * S * (2 * S / t)) =
      2 * (D'.w492462 : ℝ) * (∑ v, w.d.D (D'.z v) + 2000 * (D'.w492462 : ℝ) ^ 2 * (sc.T ^ 2 + Real.log (2 * D'.w492462))) +
        (∑ v, w.d.D (D'.z v) + (D'.w492462 : ℝ) ^ 2 * sc.T ^ 2 +
          2000 * (D'.w492462 : ℝ) ^ 2 * (sc.T ^ 2 + Real.log (2 * D'.w492462)) + sc.G ^ 20 + 2000 * S * (2 * S / t)) := by
    unfold w922166 w499288; ring
  obtain ⟨K, hK0, w763817, w825365⟩ := w229260.w565458 (ε := 2 * t)
    (A := w922166 w D' sc.T + (w499288 w D' sc.T + sc.G ^ 20 + 2000 * S * (2 * S / t))) (S := S) (τ := t)
    (by linarith) sc.ω.w077387 w846707.le (by rw [w459112]; exact w619423)
  have hε : 2 * t + w922166 w D' sc.T / (K * sc.ω.Λ) +
      (w499288 w D' sc.T + sc.G ^ 20 + 2000 * S * (2 * S / t)) / (K * sc.ω.Λ) < 1 := by
    have e : 2 * t + w922166 w D' sc.T / (K * sc.ω.Λ) +
        (w499288 w D' sc.T + sc.G ^ 20 + 2000 * S * (2 * S / t)) / (K * sc.ω.Λ) =
        2 * t + (w922166 w D' sc.T + (w499288 w D' sc.T + sc.G ^ 20 + 2000 * S * (2 * S / t))) / (K * sc.ω.Λ) := by
      rw [add_div]; ring
    rw [e]; exact w763817
  have w137697 := w551792.w132517 w sc.ω D' ν w235439 w360881 w539228 w857782 w463900 s w109850 w931515 hy hy0 w846707
    (by have := pow_nonneg (by linarith : (0 : ℝ) ≤ sc.G) 4; rw [w677583]; linarith)
    (by have : (0 : ℝ) ≤ D'.w492462 := Nat.cast_nonneg _; rw [w677583]; linarith) hK0 w869096 hε
  have hp : ((s : ℚ), (1 : ℚ)) ≠ 0 := by simp
  have w641150 : dist (D.v565840.v892529 ((s : ℚ), 1)) (D'.v565840.v892529 ((s : ℚ), 1)) ≤
      ((k : ℝ) + 1) * (3 * (((σ' : ℝ) + hi) * t) + 10) := by
    refine (w904492.w477901 D D' hg'.symm _ hp).trans ?_
    calc ∑ v, dist (D.z v) (D'.z v) ≤ ∑ _v : Fin (k + 1), (3 * (((σ' : ℝ) + hi) * t) + 10) :=
          Finset.sum_le_sum fun v _ => w399197 v
      _ = ((k : ℝ) + 1) * (3 * (((σ' : ℝ) + hi) * t) + 10) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hip := w366186 Y (D.v565840.v892529 ((s : ℚ), 1)) (D'.v565840.v892529 ((s : ℚ), 1))
  rw [w044525 Y, w044525 Y] at hip
  have w808304 := (abs_le.mp hip).1
  have w035044 : w225675 (D'.v565840.v892529 ((s : ℚ), 1)) ≤ ((k : ℝ) + 1) * w048350 := by
    refine (w920300.w477961.w610305 D' hp).trans ?_
    calc ∑ v, w225675 (D'.z v) ≤ ∑ _v : Fin (k + 1), w048350 := Finset.sum_le_sum fun v _ => w051239 v
      _ = ((k : ℝ) + 1) * w048350 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have w886000 : √(4 * (D'.w492462 : ℝ) * K) ≤ t :=
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by
      have := pow_nonneg (by linarith : (0 : ℝ) ≤ sc.G) 4; rw [w677583]; linarith) hK0.le :
      4 * (D'.w492462 : ℝ) * K ≤ 8 * S * K)).trans w825365
  set w370372 := w225675 Y with w647271
  set w824006 := w225675 (D'.v565840.v892529 ((s : ℚ), 1)) with w246873
  set w465394 := 2 * (t + 4 * t) + √(8 * S * K) with w829579
  have w005949 : 0 ≤ w370372 := w603083 _
  have w587418 : 0 ≤ w824006 := w603083 _
  have w555326 : 0 ≤ w465394 := by rw [w829579]; have := Real.sqrt_nonneg (8 * S * K); linarith
  have w076856 : w465394 ≤ 11 * t := by rw [w829579]; linarith
  have w578897 : (k : ℝ) + 1 ≤ 2 * k := by linarith
  have w532320 : (0 : ℝ) ≤ k := by linarith
  have w732630 : (0 : ℝ) ≤ σ' := by linarith
  set W : ℝ := (k : ℝ) ^ 2 * σ' * sc.T * t with w591657
  have w547309 : 0 ≤ W := by
    rw [w591657]; exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) w732630) w404670.le) w846707.le
  have hs1 : ((k : ℝ) + 1) * (5 * (((σ' : ℝ) + hi) * t)) * w370372 ≤ 40 * W := by
    have a1 : ((k : ℝ) + 1) * (5 * (((σ' : ℝ) + hi) * t)) ≤ (2 * k) * (5 * ((k * σ') * t)) := by gcongr
    calc ((k : ℝ) + 1) * (5 * (((σ' : ℝ) + hi) * t)) * w370372 ≤ (2 * k) * (5 * ((k * σ') * t)) * (4 * sc.T) :=
          mul_le_mul a1 w981415 w005949 (mul_nonneg (by linarith) (mul_nonneg (by norm_num)
            (mul_nonneg (mul_nonneg w532320 w732630) w846707.le)))
      _ = 40 * W := by rw [w591657]; ring
  have w456144 : w048350 ≤ 10 * (k * σ') * sc.T := w513081.trans (by gcongr)
  have w606940 : η ≤ 5 * (k * σ') := w807206.trans (by gcongr)
  have w344415 : t * (((k : ℝ) + 1) * (w048350 + η + ((σ' : ℝ) + hi) * t)) ≤ 32 * W := by
    have a1 : w048350 + η + ((σ' : ℝ) + hi) * t ≤ 16 * (k * σ') * sc.T := by
      have : ((σ' : ℝ) + hi) * t ≤ (k * σ') * 1 := mul_le_mul w800729 (by linarith) w846707.le (by positivity)
      have w976300 : (0 : ℝ) ≤ k * σ' := by positivity
      have := mul_le_mul_of_nonneg_left w857782 w976300
      linarith
    have a2 : ((k : ℝ) + 1) * (w048350 + η + ((σ' : ℝ) + hi) * t) ≤ (2 * k) * (16 * (k * σ') * sc.T) :=
      mul_le_mul w578897 a1 (by
        have h1 := mul_nonneg w555552 w846707.le; have h2 := mul_nonneg w555552 w404670.le
        rw [w699802]; linarith) (by linarith)
    calc t * (((k : ℝ) + 1) * (w048350 + η + ((σ' : ℝ) + hi) * t)) ≤ t * ((2 * k) * (16 * (k * σ') * sc.T)) :=
          mul_le_mul_of_nonneg_left a2 w846707.le
      _ = 32 * W := by rw [w591657]; ring
  have w313712 : (1 : ℝ) ≤ (k : ℝ) ^ 2 * σ' :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith : (1 : ℝ) ≤ k)) w259957
  have w874173 : t * w370372 ≤ 4 * W := by
    calc t * w370372 ≤ t * (4 * sc.T) := mul_le_mul_of_nonneg_left w981415 w846707.le
      _ ≤ 4 * W := by
          have := mul_le_mul_of_nonneg_right w313712 (mul_nonneg w404670.le w846707.le)
          rw [w591657]; linarith
  have w122819 : (w824006 + w370372) * w465394 ≤ 264 * W := by
    have a1 : w824006 + w370372 ≤ 24 * ((k : ℝ) ^ 2 * σ' * sc.T) := by
      have w747348 : w824006 ≤ (2 * k) * (10 * (k * σ') * sc.T) := w035044.trans (mul_le_mul w578897 w456144 (by
        have h2 := mul_nonneg w555552 w404670.le; rw [w699802]; linarith) (by linarith))
      have w583709 : w370372 ≤ 4 * ((k : ℝ) ^ 2 * σ' * sc.T) := w981415.trans (by
        have := mul_le_mul_of_nonneg_right w313712 w404670.le
        linarith)
      linarith
    calc (w824006 + w370372) * w465394 ≤ (24 * ((k : ℝ) ^ 2 * σ' * sc.T)) * (11 * t) := mul_le_mul a1 w076856 w555326 (by
          have := mul_nonneg (mul_nonneg (sq_nonneg (k : ℝ)) w732630) w404670.le; linarith)
      _ = 264 * W := by rw [w591657]; ring
  have w696009 : w465394 ^ 2 / 2 ≤ 61 * W := by
    have a1 : w465394 ^ 2 ≤ (11 * t) ^ 2 := pow_le_pow_left₀ w555326 w076856 2
    have a2 : (11 * t) ^ 2 ≤ 121 * t := by
      have := mul_le_mul_of_nonneg_left w038255 w846707.le
      have e : (11 * t) ^ 2 = 121 * (t * t) := by ring
      linarith
    have a3 : t ≤ W := by
      rw [w591657]
      have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 * σ' * sc.T := one_le_mul_of_one_le_of_one_le w313712 w857782
      have := mul_le_mul_of_nonneg_right h1 w846707.le
      linarith
    linarith
  have w940935 : √(4 * (D'.w492462 : ℝ) * K) * w370372 ≤ 4 * W := by
    calc √(4 * (D'.w492462 : ℝ) * K) * w370372 ≤ t * w370372 := mul_le_mul_of_nonneg_right w886000 w005949
      _ ≤ 4 * W := w874173
  have w970608 : 401 * W ≤ k * σ' * (sc.T ^ c₁)⁻¹ := by
    rw [htc, w591657]
    have a1 : 401 * sc.T ^ 2 ≤ sc.T ^ 8 := by
      have : sc.T ^ 8 = sc.T ^ 2 * sc.T ^ 6 := by ring
      rw [this]
      have w911673 : (401 : ℝ) ≤ sc.T ^ 6 := by
        have := pow_le_pow_left₀ (by norm_num) w879478 6
        norm_num at this; linarith
      have := mul_le_mul_of_nonneg_left w911673 (sq_nonneg sc.T)
      linarith
    have a2 : (k : ℝ) ^ 2 * σ' * sc.T * t ≤ k * σ' * sc.T ^ 2 * t := by
      have h1 : (k : ℝ) ^ 2 ≤ k * sc.T := by rw [sq]; exact mul_le_mul_of_nonneg_left w752295 w532320
      have w795788 : (0 : ℝ) ≤ σ' * sc.T * t := mul_nonneg (mul_nonneg w732630 w404670.le) w846707.le
      have := mul_le_mul_of_nonneg_right h1 w795788
      have e1 : (k : ℝ) ^ 2 * σ' * sc.T * t = (k : ℝ) ^ 2 * (σ' * sc.T * t) := by ring
      have e2 : (k : ℝ) * σ' * sc.T ^ 2 * t = (k * sc.T) * (σ' * sc.T * t) := by ring
      linarith
    have a3 : 401 * (k * σ' * sc.T ^ 2 * t) ≤ k * σ' * (sc.T ^ 8 * t) := by
      have w865358 : (0 : ℝ) ≤ k * σ' * t := mul_nonneg (mul_nonneg w532320 w732630) w846707.le
      have := mul_le_mul_of_nonneg_right a1 w865358
      have e1 : 401 * ((k : ℝ) * σ' * sc.T ^ 2 * t) = 401 * sc.T ^ 2 * (k * σ' * t) := by ring
      have e2 : (k : ℝ) * σ' * (sc.T ^ 8 * t) = sc.T ^ 8 * (k * σ' * t) := by ring
      linarith
    linarith
  have w191903 : 14 * ((k : ℝ) + 1) * w370372 + 2 * Fintype.card Pl ≤
      c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log w716763 / w716763) + k)) / 2 := by
    have w220706 : 2 * Fintype.card Pl + Fintype.card w776805 = Fintype.card σ := by
      have := Fintype.card_congr e
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at this
      omega
    have w650868 : 0 < Fintype.card σ → 1 ≤ Θ := fun hpos => by
      obtain ⟨α⟩ : Nonempty σ := Fintype.card_pos_iff.mp hpos
      have w312784 : sc.T ≤ (Q α : ℝ) := by
        have h1 := hC.w118401 α
        have h2 : (1 : ℝ) ≤ N α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (N α))
        have h3 : sc.T ≤ sc.T ^ c := le_self_pow₀ w857782 (by omega)
        have h4 := mul_le_mul h2 h3 w404670.le (by positivity)
        linarith
      have h1 : 1 ≤ Real.log (Q α) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans (w879478.trans w312784)
      exact h1.trans (w870383 α)
    exact w926797.w650610 w809222 (by omega) (by omega) (by linarith) w005949 w394628 (Nat.cast_nonneg _) w650868
      (w105442 s w944985 B' Z hU).1
  have e1 : ((k : ℝ) + 1) * (η + ((σ' : ℝ) + hi) * t) * w370372 =
      4 * (((k : ℝ) + 1) * w370372) + ((k : ℝ) + 1) * (2 * (((σ' : ℝ) + hi) * t)) * w370372 := by rw [w978582]; ring
  have e2 : w370372 * (((k : ℝ) + 1) * (3 * (((σ' : ℝ) + hi) * t) + 10)) =
      10 * (((k : ℝ) + 1) * w370372) + ((k : ℝ) + 1) * (3 * (((σ' : ℝ) + hi) * t)) * w370372 := by ring
  have w694113 : ((k : ℝ) + 1) * (2 * (((σ' : ℝ) + hi) * t)) * w370372 + ((k : ℝ) + 1) * (3 * (((σ' : ℝ) + hi) * t)) * w370372 =
      ((k : ℝ) + 1) * (5 * (((σ' : ℝ) + hi) * t)) * w370372 := by ring
  have w033666 : 14 * ((k : ℝ) + 1) * w370372 = 14 * (((k : ℝ) + 1) * w370372) := by ring
  have hdn := mul_le_mul_of_nonneg_left w641150 w005949
  linarith [w137697, w808304, hdn, e1, e2, w694113, w033666, hs1, w344415, w122819, w696009, w940935, w970608, w191903]

end w920300.v307400.w153456
