module

public import P.M07945
public import P.M01786
public import P.M01095
public import P.M24116
public import P.M61922

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v173046.w658928

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.v477383 w920300.v173046

variable {w : w883580.w178017}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}


private theorem w876296 {R : Type*} [CommRing R] {r : ℕ} (Z : Fin (r + 1) → R) : w786356 (0 : R) Z = Z := by
  have h : w846005 r (0 : R) = 1 := by
    ext i l
    simp only [w846005, Matrix.one_apply]
    by_cases w425870 : i = l
    · subst w425870; simp
    · simp only [w425870, ite_false]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne w425870) with h | h
      · rw [zero_pow (by omega), mul_zero]
      · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul]
  simp only [w786356, h, Matrix.one_mulVec]

private theorem w693545 (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {a' : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (ha : ∀ α, w849085 n (a' α)) {E : w131897 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : w369767 E) :
    (w.core P).v133105 (w720366 P n (fun φ l => a' (φ, l)) E (some 0)) =
      w381257 Finset.univ fun α => w.v439092 P n (a' α) (fun o => E o α) := by
  simp only [w178017.v439092, h7, w720366, w497057, w085783, Int.cast_zero, w876296, w883580.Cone.v896483, dite_true]
  rw [← Core.w544622]
  congr 1
  have w413653 := w684230 (E := fun α o => E o α) hE
  obtain ⟨K, hK, hmem, -⟩ := w525773 (w003893 (E := fun α o => E o α) hE)
    (x := fun α => w255659 (w.sys P h7) n (a' α) (fun o => E o α))
    fun α => ⟨(w883580.Cone.w005909 (w.sys P h7) (ha α)).w252960 _ (w413653 α),
      (w883580.Cone.w005909 (w.sys P h7) (ha α)).eqv.v062926 (w413653 α)⟩
  rw [← Finset.univ_product_univ, w883580.Cone.w231364.w886462 hK _ _ hmem]

private theorem w150109 {G k T c' N' S L H : ℝ} (hG : 100 ≤ G) (w009056 : k ≤ G) (w404670 : 0 ≤ T)
    (w743664 : T ≤ G) (hc' : c' ≤ k) (hN1 : 1 ≤ N') (hN' : N' ≤ 2 * k) (hS : S = N' * (G + 2))
    (hL : L ≤ 2 * S * T ^ 2) (w262360 : 0 ≤ L) (hH : H = N' * G + 2000 * N' * S * L) :
    c' * (2 * S) ≤ G ^ 4 ∧ c' * H ≤ G ^ 30 ∧ 8 * S * N' ^ 3 * H * T ^ 3 ≤ G ^ 20 := by
  have w736210 : 0 ≤ G := by linarith
  have w595136 : 0 ≤ N' := by linarith
  have w729139 : N' ≤ 2 * G := by linarith
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have w224482 : S ≤ 4 * G ^ 2 := by
    rw [hS]
    calc N' * (G + 2) ≤ (2 * G) * (2 * G) := mul_le_mul w729139 (by linarith) (by linarith) (by linarith)
      _ = 4 * G ^ 2 := by ring
  have w944431 : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ w404670 w743664 2
  have w688367 : L ≤ 8 * G ^ 4 := by
    calc L ≤ 2 * S * T ^ 2 := hL
      _ ≤ 2 * (4 * G ^ 2) * G ^ 2 := by gcongr
      _ = 8 * G ^ 4 := by ring
  have w688451 : G ≤ G ^ 2 := by nlinarith
  have w268925 : ∀ m : ℕ, 1 ≤ G ^ m := fun m => one_le_pow₀ (by linarith)
  have w152520 : 0 ≤ H := by rw [hH]; positivity
  have w643582 : H ≤ 128002 * G ^ 7 := by
    rw [hH]
    have h1 : N' * G ≤ 2 * G * G := mul_le_mul_of_nonneg_right w729139 w736210
    have h2 : 2000 * N' * S * L ≤ 2000 * (2 * G) * (4 * G ^ 2) * (8 * G ^ 4) := by gcongr
    have h3 : G * G ≤ G ^ 7 := by
      have : G ^ 7 = G * G * G ^ 5 := by ring
      rw [this]; exact le_mul_of_one_le_right (by positivity) (w268925 5)
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · calc c' * (2 * S) ≤ G * (2 * (4 * G ^ 2)) := mul_le_mul (hc'.trans w009056) (by linarith) (by positivity) w736210
      _ = 8 * G ^ 3 := by ring
      _ ≤ G * G ^ 3 := by gcongr; linarith
      _ = G ^ 4 := by ring
  · calc c' * H ≤ G * (128002 * G ^ 7) := mul_le_mul (hc'.trans w009056) w643582 w152520 w736210
      _ = 128002 * G ^ 8 := by ring
      _ ≤ G ^ 22 * G ^ 8 := by
          gcongr
          calc (128002 : ℝ) ≤ 100 ^ 22 := by norm_num
            _ ≤ G ^ 22 := pow_le_pow_left₀ (by norm_num) hG 22
      _ = G ^ 30 := by ring
  · have w360284 : N' ^ 3 ≤ (2 * G) ^ 3 := pow_le_pow_left₀ w595136 w729139 3
    have w828013 : T ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ w404670 w743664 3
    calc 8 * S * N' ^ 3 * H * T ^ 3 ≤ 8 * (4 * G ^ 2) * (2 * G) ^ 3 * (128002 * G ^ 7) * G ^ 3 := by gcongr
      _ = 32768512 * G ^ 15 := by ring
      _ ≤ G ^ 5 * G ^ 15 := by
          gcongr
          calc (32768512 : ℝ) ≤ 100 ^ 5 := by norm_num
            _ ≤ G ^ 5 := pow_le_pow_left₀ (by norm_num) hG 5
      _ = G ^ 20 := by ring

theorem w045134 {sc : w816080} (w890153 : w648824.w841544 sc) (q₀ : ℕ) [NeZero q₀] (c' : ℝ≥0)
    (hc' : (c' : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {a' : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst' : ∀ α, w849085 sc.n (a' α)) (ha' : ∀ α m μ, a' α m μ ≤ 1) (J' : ∀ α, w.w514595 sc q₀ (a' α))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hq₀ : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q₀) (hlq : ∀ _ : Φ × Fin (r + 1), Real.log q₀ ≤ sc.T ^ (1 / 1000 : ℝ)) :
    v359527.v922859 sc (sc.τ / sc.T) (w889322.smul c' (w889322.v361912 fun α => (J' α).tow223076.tow889322))
      (fun P E => c' • w720366 P sc.n (fun φ l => a' (φ, l)) E (some 0)) (w648824.v670591 sc 6) ∧
    v477383.v542217 (w889322.smul c' (w889322.v361912 fun α => (J' α).tow223076.tow889322)) (sc.G ^ 4) (sc.G ^ 30) (1 / sc.T) := by
  obtain ⟨w017283, -, w251178⟩ := w890153
  have w404670 : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.w487912
  have w857782 : 1 ≤ sc.T := le_trans (by norm_num) sc.w487912
  set k : ℝ := sc.T ^ (1 / 1000 : ℝ) with hk
  have w532320 : 0 ≤ k := Real.rpow_nonneg w404670.le _
  have w630199 : sc.T = k ^ 1000 := by
    rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]; norm_num
  have w879478 : sc.T ^ (1 / 100 : ℝ) = k ^ 10 := by
    rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]; norm_num
  have w810295 : (10 : ℝ) ^ 5 ≤ k := by
    have h := Real.rpow_le_rpow (by positivity) w017283 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h2] at h; exact h
  clear w017283
  have w578897 : 1 ≤ k := le_trans (by norm_num) w810295
  have w602379 : k ≤ sc.T := by rw [w630199]; exact le_self_pow₀ w578897 (by norm_num)
  have w743664 : sc.T ≤ sc.G := sc.w935568
  have w009056 : k ≤ sc.G := w602379.trans w743664
  have w005050 : (100 : ℝ) ≤ sc.G := sc.w487912.trans w743664
  have w736210 : 0 < sc.G := by linarith
  have w417284 : 1 ≤ sc.G := by linarith
  have w718094 : 50 * k ^ 11 ≤ sc.T := by
    rw [w630199]
    have h1 : (50 : ℝ) ≤ k ^ 989 := (by linarith : (50 : ℝ) ≤ k).trans (le_self_pow₀ w578897 (by norm_num))
    calc 50 * k ^ 11 ≤ k ^ 989 * k ^ 11 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = k ^ 1000 := by ring
  set u : ℝ := 1 / sc.T with hu
  have hu0 : 0 < u := by positivity
  have w000959 : sc.T * u = 1 := by rw [hu]; field_simp
  have he0 := sc.w126749
  have w152904 : sc.e ≤ u ^ 2 := by
    rw [Real.rpow_neg w404670.le, show ((20 : ℝ)) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at w251178
    rw [hu, div_pow, one_pow, one_div]
    exact w251178.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by norm_num)))
  have hku : 50 * k ^ 11 * u ≤ 1 := by
    have := mul_le_mul_of_nonneg_right w718094 hu0.le
    linarith
  have w140958 : k ≤ k ^ 11 := le_self_pow₀ w578897 (by norm_num)
  have w001068 : 50 * k * u ≤ 1 := by nlinarith
  have w053627 : k ^ 2 ≤ k ^ 11 := pow_le_pow_right₀ w578897 (by norm_num)
  have w811705 : 50 * k ^ 2 * u ≤ 1 := by nlinarith
  have hu1 : u ≤ 1 := by nlinarith
  have w032394 : (k ^ 10)⁻¹ ≤ w648824.v670591 sc 6 := by
    unfold w648824.v670591
    rw [← w879478, ← Real.rpow_neg w404670.le]
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w176761 : 2 * k * u ≤ (k ^ 10)⁻¹ := by
    have w409520 : 0 < k ^ 10 := by positivity
    rw [le_inv_comm₀ (by positivity) w409520]
    · rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
      nlinarith
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with w902749
  have hN1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hN2 : ((N + 1 : ℕ) : ℝ) ≤ 2 * k := by push_cast; linarith
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ((N + 1 : ℕ) : ℝ) * (sc.G + 2) := ⟨_, rfl⟩
  have hS0 : 0 < S := by rw [hS]; positivity
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = ((N + 1 : ℕ) : ℝ) * sc.G +
      2000 * ((N + 1 : ℕ) : ℝ) * S * Real.log (2 * S / u ^ 2) := ⟨_, rfl⟩
  have w262360 : 0 ≤ Real.log (2 * S / u ^ 2) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    have : u ^ 2 ≤ 1 := pow_le_one₀ hu0.le hu1
    have : 1 ≤ S := by rw [hS]; nlinarith
    linarith
  have hL : Real.log (2 * S / u ^ 2) ≤ 2 * S * sc.T ^ 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * S / u ^ 2)
    have h2 : 2 * S / u ^ 2 = 2 * S * sc.T ^ 2 := by rw [hu]; field_simp
    linarith
  obtain ⟨w751008, w055025, w218144⟩ := w150109 w005050 w009056 w404670.le w743664 hc' hN1 hN2 hS hL w262360 hH
  have hΛ : 8 * S * ((N + 1 : ℕ) : ℝ) ^ 3 * (((N + 1 : ℕ) : ℝ) * sc.G +
      2000 * ((N + 1 : ℕ) : ℝ) * S * Real.log (2 * S / u ^ 2)) / u ^ 3 ≤ sc.ω.Λ := by
    rw [← hH]
    refine le_trans ?_ sc.w659948
    have h3 : 8 * S * ((N + 1 : ℕ) : ℝ) ^ 3 * H / u ^ 3 = 8 * S * ((N + 1 : ℕ) : ℝ) ^ 3 * H * sc.T ^ 3 := by
      rw [hu]; field_simp
    rw [h3]
    refine w218144.trans (pow_le_pow_left₀ w736210.le ?_ 20)
    rw [le_div_iff₀ he0]
    have : sc.e ≤ 1 := w152904.trans (pow_le_one₀ hu0.le hu1)
    exact (mul_le_mul_of_nonneg_left this w736210.le).trans (le_of_eq (mul_one _))
  have key : ∀ X : w131897 → Φ × Fin (r + 1) → ZMod q₀, w369767 X →
      w.v090508 (w381257 Finset.univ fun α => (J' α).Y fun o => X o α) (2 * S) H (20 * ((N + 1 : ℕ) : ℝ) * u ^ 2) ∧
      sc.ω.w953472 u fun P => dist (w.A.w420401 P (w381257 Finset.univ fun α => (J' α).Y fun o => X o α))
        (w381257 Finset.univ fun α => w.A.w420401 P ((J' α).Y fun o => X o α)) ≤ 20 * ((N + 1 : ℕ) : ℝ) * u ^ 2 + u := by
    intro X hX
    have w111153 : ∀ α, w369767 fun o => X o α := fun α => w684230 (E := fun α o => X o α) hX α
    have hx : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), w.v090508 ((J' α).Y fun o => X o α) sc.G sc.G (u ^ 2) :=
      fun α _ => w178017.v090508.mono (w := w) ((J' α).approx _ (w111153 α)) le_rfl le_rfl w152904
    obtain ⟨w626069, w008207⟩ := w.w250156 Finset.univ (N := N + 1) (by rw [Finset.card_univ]; omega) (by omega)
      (fun α => (J' α).Y fun o => X o α) (fun _ => 1) sc.ω (fun α _ => (J' α).mean _ (w111153 α)) hx
      (fun _ _ => le_rfl) w417284 w736210.le (by positivity) (pow_le_one₀ hu0.le hu1) hu0 hS hΛ
    simp only [one_smul] at w626069 w008207
    rw [← hH] at w626069
    exact ⟨w626069, w008207⟩
  refine ⟨?_, ?_⟩
  · intro X hX
    have w111153 : ∀ α, w369767 fun o => X o α := fun α => w684230 (E := fun α o => X o α) hX α
    obtain ⟨-, w008207⟩ := key X hX
    have w599502 := v052466.w600634 sc.ω (Finset.univ : Finset (Φ × Fin (r + 1))) (fun _ => sc.e)
      (fun α P => ∀ E : w131897 → ZMod ((P : ℕ) ^ sc.n), w239044 sc.τ E (w136914 fun o => X o α) →
        dist (w.A.w420401 P ((J' α).Y fun o => X o α)) (w.v439092 P sc.n (a' α) E) ≤ sc.e)
      fun α _ => (J' α).names _ (w111153 α)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at w599502
    have w624311 : (N : ℝ) ≤ k := hnm
    have w531659 : (N : ℝ) * sc.e + u ≤ w648824.v670591 sc 6 := by
      refine le_trans ?_ (w176761.trans w032394)
      have h1 : (N : ℝ) * sc.e ≤ k * u ^ 2 := mul_le_mul w624311 w152904 he0.le w532320
      have h2 : u ^ 2 ≤ u := pow_le_of_le_one hu0.le hu1 (by norm_num)
      have h3 : k * u ^ 2 ≤ k * u := mul_le_mul_of_nonneg_left h2 w532320
      have h4 : u ≤ k * u := le_mul_of_one_le_left hu0.le w578897
      linarith
    refine v052466.w953472.mono sc.ω (v052466.w953472.v873474 sc.ω w599502 w008207) w531659 ?_
    rintro P hP ⟨hn, hm⟩ E hE w669738
    have h7 : 7 ≤ (P : ℕ) := sc.ω.w899016 P hP
    have w413653 := w684230 (E := fun α o => E o α) hE
    change dist (w.A.w420401 P (c' • w381257 Finset.univ fun α => (J' α).Y fun o => X o α))
      ((w.core P).v133105 (c' • w720366 P sc.n (fun φ l => a' (φ, l)) E (some 0))) ≤ w648824.v670591 sc 6
    rw [v746865.w817772, Core.w460046, w693545 P h7 sc.n hst' hE, w903466.v039638]
    have hd : dist (w.A.w420401 P (w381257 Finset.univ fun α => (J' α).Y fun o => X o α))
        (w381257 Finset.univ fun α => w.v439092 P sc.n (a' α) (fun o => E o α)) ≤
        (20 * ((N + 1 : ℕ) : ℝ) * u ^ 2 + u) + N * sc.e := by
      refine (dist_triangle _ (w381257 Finset.univ fun α => w.A.w420401 P ((J' α).Y fun o => X o α)) _).trans
        (add_le_add hm ((w121177 _ _ _).trans ?_))
      calc ∑ α ∈ Finset.univ, dist (w.A.w420401 P ((J' α).Y fun o => X o α)) (w.v439092 P sc.n (a' α) (fun o => E o α))
          ≤ ∑ _α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), sc.e := by
            gcongr with α hα
            exact hn α (Finset.mem_univ α) _ ⟨w413653 α, (w669738 α).trans (div_le_self sc.w282656.le w857782)⟩
        _ = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hX2 : (20 * ((N + 1 : ℕ) : ℝ) * u ^ 2 + u) + N * sc.e ≤ 2 * u := by
      have h1 : 20 * ((N + 1 : ℕ) : ℝ) * u ^ 2 ≤ 20 * (2 * k) * u ^ 2 := by gcongr
      have h2 : (N : ℝ) * sc.e ≤ k * u ^ 2 := mul_le_mul w624311 w152904 he0.le w532320
      have h5 : 50 * (k * u ^ 2) ≤ u := by
        calc 50 * (k * u ^ 2) = (50 * k * u) * u := by ring
          _ ≤ 1 * u := mul_le_mul_of_nonneg_right w001068 hu0.le
          _ = u := one_mul u
      have w911673 : 20 * (2 * k) * u ^ 2 = 40 * (k * u ^ 2) := by ring
      linarith
    calc (c' : ℝ) * dist _ _ ≤ k * (2 * u) :=
          mul_le_mul hc' (hd.trans hX2) dist_nonneg w532320
      _ = 2 * k * u := by ring
      _ ≤ w648824.v670591 sc 6 := w176761.trans w032394
  · intro X hX
    obtain ⟨w626069, -⟩ := key X hX
    have h := w178017.v090508.smul w w626069 c'
    change w.v090508 (c' • w381257 Finset.univ fun α => (J' α).Y fun o => X o α) (sc.G ^ 4) (sc.G ^ 30) (1 / sc.T)
    refine w178017.v090508.mono (w := w) h w751008 w055025 ?_
    rw [← hu]
    calc (c' : ℝ) * (20 * ((N + 1 : ℕ) : ℝ) * u ^ 2) ≤ k * (20 * (2 * k) * u ^ 2) := by gcongr
      _ = 40 * k ^ 2 * u * u := by ring
      _ ≤ 1 * u := by
          apply mul_le_mul_of_nonneg_right _ hu0.le
          linarith
      _ = u := one_mul u

end w920300.v173046.w658928
