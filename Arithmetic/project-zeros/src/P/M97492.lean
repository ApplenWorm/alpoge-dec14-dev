module

public import P.M09698
public import P.M54702
public import P.M15549
public import P.M38689
public import P.M71475
public import P.M62066
public import P.M54249

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w702336

theorem w743045 {T x : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hx : 1 / 1000 ≤ x) : 400 ≤ T ^ x := by
  have w857782 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have h1 : T ^ (1 / 1000 : ℝ) ≤ T ^ x := Real.rpow_le_rpow_of_exponent_le w857782 hx
  have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) ≤ T ^ (1 / 1000 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hT (by norm_num)
  have h3 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h3] at h2
  linarith

theorem w590363 {T Θ e b : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hΘ : 100 ≤ Θ) (w731313 : Θ ^ 6000 ≤ T)
    (he0 : 0 ≤ e) (he : e ≤ T ^ (-20 : ℝ)) (w055743 : 0 ≤ b)
    (hb : b ^ 2 ≤ Θ ^ 8 + Θ * (Θ + 1) * T ^ (1 / 1000 : ℝ) + 2) :
    T ^ (-((1 / 3 : ℝ) ^ 5)) * (2 * b + 3) + Θ * (Θ + 1) * (100 * e * T) ≤ T ^ (-((1 / 3 : ℝ) ^ 6)) := by
  have w857782 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have w404670 : (0 : ℝ) < T := lt_of_lt_of_le one_pos w857782
  have w589757 : ∀ k : ℕ, (T ^ (1 / 6000 : ℝ)) ^ k = T ^ ((k : ℝ) / 6000) := by
    intro k
    rw [← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
    congr 1
    ring
  set u := T ^ (1 / 6000 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos w404670 _
  have w573712 : Θ ≤ u := by
    have h := Real.rpow_le_rpow (by positivity) w731313 (by norm_num : (0 : ℝ) ≤ 1 / 6000)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
      show ((6000 : ℕ) : ℝ) * (1 / 6000) = 1 by norm_num, Real.rpow_one] at h
  have w850548 : 100 ≤ u := le_trans hΘ w573712
  have w911673 : T ^ (1 / 1000 : ℝ) = u ^ 6 := by
    rw [w589757]
    norm_num
  have a1 : Θ ^ 8 ≤ u ^ 8 := pow_le_pow_left₀ (by linarith) w573712 8
  have a2 : Θ * (Θ + 1) ≤ 2 * u ^ 2 := by nlinarith
  have a3 : Θ * (Θ + 1) * u ^ 6 ≤ 2 * u ^ 8 := by
    have := mul_le_mul_of_nonneg_right a2 (by positivity : (0 : ℝ) ≤ u ^ 6)
    calc Θ * (Θ + 1) * u ^ 6 ≤ 2 * u ^ 2 * u ^ 6 := this
      _ = 2 * u ^ 8 := by ring
  have w560602 : (100 : ℝ) ^ 8 ≤ u ^ 8 := pow_le_pow_left₀ (by norm_num) w850548 8
  have hb' : b ^ 2 ≤ (2 * u ^ 4) ^ 2 := by
    rw [w911673] at hb
    nlinarith
  have hb2 : b ≤ 2 * u ^ 4 := (pow_le_pow_iff_left₀ w055743 (by positivity) (by norm_num)).1 hb'
  have w531508 : (100 : ℝ) ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ (by norm_num) w850548 4
  have w924906 : 2 * b + 3 ≤ u ^ 5 := by
    have : u ^ 5 = u * u ^ 4 := by ring
    rw [this]
    nlinarith
  have h5 : u ^ 5 = T ^ ((5 : ℝ) / 6000) := by
    rw [w589757]
    norm_num
  have w574061 : -((1 / 3 : ℝ) ^ 5) = -(1 / 243) := by norm_num
  have w727708 : -((1 / 3 : ℝ) ^ 6) = -(1 / 729) := by norm_num
  rw [w574061, w727708]
  have t1 : T ^ (-(1 / 243) : ℝ) * (2 * b + 3) ≤ T ^ (-(1 / 729) : ℝ) / 400 := by
    have hsplit : T ^ (-(1 / 729) : ℝ) = T ^ (-(1 / 243) + 5 / 6000 : ℝ) * T ^ ((2 / 729 - 1 / 1200) : ℝ) := by
      rw [← Real.rpow_add w404670]
      congr 1
      ring
    have w347544 : 400 ≤ T ^ ((2 / 729 - 1 / 1200) : ℝ) := w743045 hT (by norm_num)
    have hpos : 0 ≤ T ^ (-(1 / 243) + 5 / 6000 : ℝ) := (Real.rpow_pos_of_pos w404670 _).le
    calc T ^ (-(1 / 243) : ℝ) * (2 * b + 3) ≤ T ^ (-(1 / 243) : ℝ) * u ^ 5 :=
          mul_le_mul_of_nonneg_left w924906 (Real.rpow_pos_of_pos w404670 _).le
      _ = T ^ (-(1 / 243) + 5 / 6000 : ℝ) := by rw [h5, ← Real.rpow_add w404670]
      _ ≤ T ^ (-(1 / 729) : ℝ) / 400 := by
          rw [hsplit, le_div_iff₀ (by norm_num)]
          nlinarith
  have t2 : Θ * (Θ + 1) * (100 * e * T) ≤ T ^ (-(1 / 729) : ℝ) / 2 := by
    have hu2 : u ^ 2 ≤ T := by
      rw [w589757]
      calc T ^ ((2 : ℕ) / 6000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
        _ = T := Real.rpow_one T
    have w166399 : e * T ^ 3 ≤ 1 := by
      have h1 : T ^ (-20 : ℝ) ≤ T ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      have h2 : T ^ (-3 : ℝ) * T ^ 3 = 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add w404670]
        norm_num
      have h3 : e * T ^ 3 ≤ T ^ (-3 : ℝ) * T ^ 3 :=
        mul_le_mul_of_nonneg_right (he.trans h1) (by positivity)
      linarith
    have hsplit : T ^ (-(1 / 729) : ℝ) = T ^ (-1 : ℝ) * T ^ ((728 / 729) : ℝ) := by
      rw [← Real.rpow_add w404670]
      congr 1
      ring
    have w347544 : 400 ≤ T ^ ((728 / 729) : ℝ) := w743045 hT (by norm_num)
    have hinv : T ^ (-1 : ℝ) * T = 1 := by
      rw [Real.rpow_neg_one]
      exact inv_mul_cancel₀ w404670.ne'
    have hm1 : 0 ≤ T ^ (-1 : ℝ) := (Real.rpow_pos_of_pos w404670 _).le
    have w456038 : Θ * (Θ + 1) * (100 * e * T) ≤ 2 * T * (100 * e * T) :=
      mul_le_mul_of_nonneg_right (a2.trans (by linarith)) (by positivity)
    have w475049 : 2 * T * (100 * e * T) * T = 200 * (e * T ^ 3) := by ring
    have w303567 : 2 * T * (100 * e * T) ≤ 200 * T ^ (-1 : ℝ) := by
      have : 2 * T * (100 * e * T) * T ≤ 200 * T ^ (-1 : ℝ) * T := by
        rw [w475049, mul_assoc, hinv]
        linarith
      exact le_of_mul_le_mul_right this w404670
    calc Θ * (Θ + 1) * (100 * e * T) ≤ 200 * T ^ (-1 : ℝ) := w456038.trans w303567
      _ ≤ T ^ (-(1 / 729) : ℝ) / 2 := by
          rw [hsplit]
          have := mul_le_mul_of_nonneg_left w347544 hm1
          linarith
  have hpos : 0 ≤ T ^ (-(1 / 729) : ℝ) := (Real.rpow_pos_of_pos w404670 _).le
  calc _ ≤ T ^ (-(1 / 729) : ℝ) / 400 + T ^ (-(1 / 729) : ℝ) / 2 := add_le_add t1 t2
    _ ≤ _ := by linarith

end w920300.Filter.w702336

namespace w920300.Filter

open w883580 w357961 w357961.w080701 w903466 w920300.w047857

theorem w931694 (hH : w416668) : ∃ C c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ),
      w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795 →
    ∀ 𝓔 : Finset (w536022 κ m → ℤ), 𝓔.Nonempty → Function.Injective (w877402 𝓔 N) →
    ∀ w223642 : ℝ, (∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) → Real.log w223642 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, w223642 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : w536022 κ m, w.w514595 sc (Q α.2) (w437361 g i₀ kl w202795 α),
      |v477383.w117493 (w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322) ^ 2 -
          ∑ α : w536022 κ m, w081091 sc.n (w437361 g i₀ kl w202795 α) (w437361 g i₀ kl w202795 α)| ≤ w648824.v670591 sc 6 := by
  classical
  obtain ⟨w779472, cs, hs⟩ := w998115 hH
  obtain ⟨w201609, cf, hf⟩ := w702336.w357046 hH
  refine ⟨w779472 + w201609, cs + cf + 6000, ?_⟩
  intro w sc g hE ε Θ r κ m N w595136 ϖ i₀ kl w202795 hS 𝓔 w713276 hinj w223642 w526254 w594416 Q w307765 w146387 w376242 J
  have w961691 := hS.mono (C' := w779472) (c' := cs) (by omega) (by omega)
  have w430589 := hS.mono (C' := w201609) (c' := cf) (by omega) (by omega)
  have w845739 := hE.mono (c' := cs) (by omega)
  have w754727 := hE.mono (c' := cf) (by omega)
  have hQs : ∀ i, w223642 * sc.T ^ cs ≤ Q i := fun i => w371727 sc (Nat.cast_nonneg _) (by omega) (w146387 i)
  have hQf : ∀ i, w223642 * sc.T ^ cf ≤ Q i := fun i => w371727 sc (Nat.cast_nonneg _) (by omega) (w146387 i)
  obtain ⟨e0, he0⟩ := w713276
  haveI : Nonempty (w799124 𝓔 N) := ⟨(⟨e0, he0⟩, 0)⟩
  obtain ⟨U, hU, -⟩ := w264918 (w231710 (κ := κ) Q × w799124 𝓔 N) (v724198.w307206 ())
  set B' : w131897 → w231710 (κ := κ) Q := fun o => (U o).1 with w575167
  set X : w131897 → w799124 𝓔 N := fun o => (U o).2 with w799787
  have hBX : w369767 (v908891 B' X) := hU
  have hB' : w369767 B' := (w250976.1 hBX).1
  have hX : w369767 X := (w250976.1 hBX).2.1
  have hind : Indep B' X := (w250976.1 hBX).2.2
  set y := w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322 with w665761
  set a := y.Y X with w364042
  set f := w851296 w.A.tow058570 B' with w595115
  set w720778 : w131897 → w231710 (κ := κ) Q := fun o => w345773 1 (B' o) (X o) with w299877
  set b := (w889322.v361912 fun α => (J α).tow223076.tow889322).Y w720778 with w762669
  have w254702 : v477383.w117493 y = w225675 a := v477383.w865476 y X hX
  have w434634 : w369767 w720778 := v477383.w723595 w889345 (v908891 B' X) hBX
  have w772130 : w530770 a f = 0 :=
    w648824.w523470.w993020 hind.symm (w518011 (y.mean X hX)) (y.fix X hX) (w866599 hB'.1)
  have w237077 := hs w sc g w845739 ε Θ r κ m N ϖ i₀ kl w202795 w961691 𝓔 hinj w223642 w526254 w594416 Q hQs w376242 J B' X hBX
  have w346592 := hf w sc g w754727 ε Θ r κ m N ϖ i₀ kl w202795 w430589 𝓔 hinj w223642 w526254 w594416 Q hQf w376242 J B' X hBX
  have hBc := (w834876 (E := fun α ω => w720778 ω α)).1 w434634
  have w359042 : ∀ α, (J α).Y (fun o => w720778 o α) ∈ w816920 w.A (fun o => w720778 o α) :=
    fun α => ⟨(J α).fix _ (hBc.1 α), (J α).mean _ (hBc.1 α)⟩
  have P : w225675 b ^ 2 = ∑ α, w225675 ((J α).Y fun o => w720778 o α) ^ 2 := by
    rw [← w206583]
    simp only [← w206583]
    exact w648824.w662499.w448256 hBc.2 w359042 w359042
  have w798747 : (10 : ℝ) ^ 5000 ≤ sc.T := hE.w350050.1
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) w798747
  have hΘ := hS.w076532
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.w340158) hS.r_le
  have w428159 : (κ * (m + 1) : ℝ) ≤ Θ * (Θ + 1) :=
    mul_le_mul hS.w823281 (by linarith) (by positivity) (by linarith)
  have w251178 : 0 ≤ 100 * sc.e * sc.T := mul_nonneg (mul_nonneg (by norm_num) sc.w126749.le) w404670.le
  set G := ∑ α : w536022 κ m, w081091 sc.n (w437361 g i₀ kl w202795 α) (w437361 g i₀ kl w202795 α) with w383544
  have w991220 : |w225675 b ^ 2 - G| ≤ Θ * (Θ + 1) * (100 * sc.e * sc.T) := by
    rw [P, w383544, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun α _ => (J α).w099495 w (hBc.1 α)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_le_mul_of_nonneg_right w428159 w251178
  have w073020 : w225675 b ≤ Θ ^ 4 := w482768.w062719 hE.w350050 hS J w720778 w434634
  have hf2 : w225675 f ^ 2 ≤ Θ * (Θ + 1) * sc.T ^ (1 / 1000 : ℝ) := by
    have h1 := w761826 (W := w.A.tow058570) hB'.1
    rw [w369767.H hB', Fintype.card_pi] at h1
    simp only [ZMod.card] at h1
    rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Q α.2))] at h1
    rw [h1]
    have ht : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg w404670.le _
    calc ∑ α : w536022 κ m, Real.log (Q α.2) ≤ ∑ _α : w536022 κ m, sc.T ^ (1 / 1000 : ℝ) / 2 :=
          Finset.sum_le_sum fun α _ => w376242 α.2
      _ = (κ * (m + 1) : ℝ) * (sc.T ^ (1 / 1000 : ℝ) / 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast
          ring
      _ ≤ Θ * (Θ + 1) * sc.T ^ (1 / 1000 : ℝ) := by
          have h2 := mul_le_mul_of_nonneg_right w428159 ht
          have h3 : (0 : ℝ) ≤ κ * (m + 1) := by positivity
          nlinarith
  have w093970 : w648824.v670591 sc 5 ≤ 1 := w909758 sc 5
  have w782788 : 0 ≤ w648824.v670591 sc 5 := w354834 sc 5
  have hA2 : w225675 (a ⊞₂ f) ^ 2 = w225675 a ^ 2 + w225675 f ^ 2 := by
    rw [w909958, w772130]
    ring
  have w347809 : w225675 (b ⊞₂ f) ^ 2 = w225675 b ^ 2 + w225675 f ^ 2 + 2 * w530770 b f := w909958 b f
  have hd : |w225675 (a ⊞₂ f) - w225675 (b ⊞₂ f)| ≤ w648824.v670591 sc 5 := by
    show |dist (a ⊞₂ f) 0 - dist (b ⊞₂ f) 0| ≤ w648824.v670591 sc 5
    exact (abs_dist_sub_le _ _ 0).trans w237077
  set A := w225675 (a ⊞₂ f) with w688148
  set w732326 := w225675 (b ⊞₂ f) with w911177
  have w671926 : 0 ≤ A := w603083 _
  have w300596 : 0 ≤ w732326 := w603083 _
  have hAB : |A ^ 2 - w732326 ^ 2| ≤ w648824.v670591 sc 5 * (2 * w732326 + 1) := by
    have h1 : A ^ 2 - w732326 ^ 2 = (A - w732326) * (A + w732326) := by ring
    have w010422 : A ≤ w732326 + w648824.v670591 sc 5 := by linarith [(abs_le.1 hd).2]
    rw [h1, abs_mul, abs_of_nonneg (by linarith : 0 ≤ A + w732326)]
    calc |A - w732326| * (A + w732326) ≤ w648824.v670591 sc 5 * (A + w732326) := mul_le_mul_of_nonneg_right hd (by linarith)
      _ ≤ w648824.v670591 sc 5 * (2 * w732326 + 1) := mul_le_mul_of_nonneg_left (by linarith) w782788
  have w549489 : w732326 ^ 2 ≤ Θ ^ 8 + Θ * (Θ + 1) * sc.T ^ (1 / 1000 : ℝ) + 2 := by
    rw [w347809]
    have h1 : w225675 b ^ 2 ≤ Θ ^ 8 :=
      calc w225675 b ^ 2 ≤ (Θ ^ 4) ^ 2 := pow_le_pow_left₀ (w603083 b) w073020 2
        _ = Θ ^ 8 := by ring
    have h2 : w530770 b f ≤ 1 := le_trans (le_abs_self _) (w346592.trans w093970)
    linarith
  have w731313 : Θ ^ 6000 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by linarith) (by omega : 6000 ≤ cs + cf + 6000)) hS.w241964
  have w482615 := w702336.w590363 w798747 hΘ w731313 sc.w126749.le hE.w350050.2.2 w300596 w549489
  have key : w225675 a ^ 2 - G = (A ^ 2 - w732326 ^ 2) + 2 * w530770 b f + (w225675 b ^ 2 - G) := by
    rw [hA2, w347809]
    ring
  rw [w254702, key]
  have h3 := abs_add_three (A ^ 2 - w732326 ^ 2) (2 * w530770 b f) (w225675 b ^ 2 - G)
  rw [abs_mul, abs_two] at h3
  have h4 : w648824.v670591 sc 6 = sc.T ^ (-((1 / 3 : ℝ) ^ 6)) := rfl
  have h5 : w648824.v670591 sc 5 = sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := rfl
  rw [h4]
  rw [h5] at hAB w346592
  nlinarith

end w920300.Filter
