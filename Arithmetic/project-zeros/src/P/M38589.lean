module
public import P.M91130
public import P.M72078
public import P.M09247
public import P.M23067
public import P.M00916
public import P.M33598
public import P.M37621
public import P.M19419
public import P.M05341
public import P.M27595
public import P.M69813
public import P.M94480
public import P.M59365
public import P.M67785
public import P.M85740
public import P.M68584
public import P.M36576

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Base.w919776

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w648824 w920300.v599355 w920300.Filter w920300.Base

set_option maxHeartbeats 800000 in
theorem w050165 (hH : w883580.w416668) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (B x : ℝ) (w : w883580.w178017) (sc : w816080) (h η ε Θ : ℝ) (m κ kl w202795 N R : ℕ) [NeZero N],
    w437033 ce C c B x sc h η ε Θ m κ kl w202795 N R →
    ∀ (W : ℕ) [NeZero W], (W : ℝ) * sc.T ^ 10 ≤ N → (16 / ε) ^ m * sc.T ^ c ≤ W →
    ∀ (y : w889322 w (w502244.Box fun _ : w536022 κ m => N)) (R' D o U δ e₁ S Λ e : ℝ),
      1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → S ≤ sc.T ^ (1 / 1000 : ℝ) →
      sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      v542217 y R' D o → v974137 y S Λ e →
      w974681 sc (fun α : w536022 κ m => (w240087 η m α.2).w321324 h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : w536022 κ m, w551197 w sc W ((w144721 kl w202795 m α.2).w321324 h η), (∀ α, w464626 (ζ α)) →
        Le w961946 y (w889322.v361912 fun α => (ζ α).tow889322) e₁) →
      ∀ ζ : ∀ α : w536022 κ m, w551197 w sc W ((w929785 m η (-(kl : ℤ)) α.2).w321324 h η), (∀ α, w464626 (ζ α)) →
        Le w961946 (w889322.smul 5 (w792382 (1 / 5) (fun _ : w536022 κ m => W) y)) (w889322.v361912 fun α => (ζ α).tow889322) (5 * e₁ + 5 * e + v670591 sc 9) := by
  obtain ⟨w833587, hC⟩ := w206736.w091508 hH
  refine ⟨w833587, fun ce hce => ?_⟩
  obtain ⟨cS, c₁, hSup⟩ := hC ce hce
  refine ⟨cS + 30, c₁ + cS + 3000, fun C c w491196 hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl w202795 N R _ hSt W _ w556780 w212454 y R' D o U δ e₁ S Λ e w774736 w807176 w380859 w715594 _ho w840034 w873393
    w413410 w437587 hΛ hS w345705 w615157 w000443 w245098 w021189 hle ζ w977047
  classical
  have hT := hSt.w350050
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w404670 : 0 < sc.T := by linarith
  have w285456 : 100 ≤ Θ := hSt.w076532
  have w423507 : 0 ≤ Θ := by linarith
  have w134156 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ 3) ^ 1000 ≤ sc.T := by
      rw [← pow_mul]
      exact le_trans (pow_le_pow_right₀ (by linarith) (by omega)) hSt.w817031
    simpa using w588219.w339015 (pow_nonneg w423507 3) w404670.le (N := 1000) (by norm_num) h1
  set X := sc.T ^ (1 / 1000 : ℝ) with hX
  have w966046 : 0 ≤ X := Real.rpow_nonneg w404670.le _
  have w416621 : Θ ≤ Θ ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have w635376 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have w699294 : Θ ≤ X := by linarith
  have w599529 : 100 ≤ X := by linarith
  have w029736 : X * X ≤ sc.T := by
    rw [hX, ← Real.rpow_add w404670]
    calc sc.T ^ ((1 / 1000 : ℝ) + 1 / 1000) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have w284504 : X ≤ sc.T / 4 := by
    have := mul_le_mul_of_nonneg_right w599529 w966046
    linarith
  have w671688 : Θ ≤ sc.T / 4 := by linarith
  have w154330 : Real.log sc.T ≤ Θ := by
    have w420040 : 1 ≤ h := le_trans (one_le_pow₀ w857782) hSt.w370779.w712866
    have h2 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log w404670 (le_mul_of_one_le_left w404670.le w420040)
    linarith [hSt.w198321]
  have w565757 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have hε0 : 0 < ε := hSt.ε_pos
  have w547309 : (0 : ℝ) < W := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne W)
  have w957931 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ w857782
  have w958089 : (0 : ℝ) < sc.T ^ 10 := pow_pos w404670 10
  have w552859 : (W : ℝ) ≤ N := le_trans (le_mul_of_one_le_right w547309.le w957931) w556780
  have w124252 : Real.log W ≤ Θ := le_trans (Real.log_le_log w547309 w552859) hSt.w880545
  have w601769 : Real.log W ≤ sc.T / 4 := by linarith
  have hσ : (Fintype.card (w536022 κ m) : ℝ) ≤ X := by
    have hcard : (Fintype.card (w536022 κ m) : ℝ) = κ * (m + 1) := by simp [w536022]
    rw [hcard]
    have hm1 : (m : ℝ) + 1 ≤ Θ * Θ := by
      have := mul_le_mul_of_nonneg_right w285456 w423507
      linarith [hSt.w937904]
    have := mul_le_mul hSt.w592938 hm1 (by positivity) w423507
    linarith
  have hs : Real.sqrt (Fintype.card (w536022 κ m) : ℝ) ≤ X := by
    calc Real.sqrt (Fintype.card (w536022 κ m) : ℝ) ≤ Real.sqrt (X ^ 2) := Real.sqrt_le_sqrt (by
          have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ X by linarith) w966046
          linarith)
      _ = X := Real.sqrt_sq w966046
  have w306891 : (1 : ℝ) ≤ 16 / ε := by rw [le_div_iff₀ hε0]; linarith [hSt.w421817]
  have hM1 : (1 : ℝ) ≤ (16 / ε) ^ m * sc.T ^ cS := one_le_mul_of_one_le_of_one_le (one_le_pow₀ w306891) (one_le_pow₀ w857782)
  have w646646 : (0 : ℝ) ≤ (16 / ε) ^ m := pow_nonneg (by linarith) _
  have w920630 : (16 / ε) ^ m * sc.T ^ cS ≤ W :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 (by omega)) w646646) w212454
  have hsplit : sc.T ^ c = sc.T ^ cS * sc.T ^ 10 * sc.T ^ (c - cS - 10) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have w318966 : sc.T ≤ sc.T ^ (c - cS - 10) := le_self_pow₀ w857782 (by omega)
  have w944431 : (2 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w157548 : 2 * ((16 / ε) ^ m * sc.T ^ cS) ≤ (W : ℝ) / sc.T ^ 10 := by
    rw [le_div_iff₀ w958089]
    have hn : 0 ≤ (16 / ε) ^ m * sc.T ^ cS * sc.T ^ 10 :=
      mul_nonneg (mul_nonneg w646646 (pow_nonneg w404670.le _)) w958089.le
    have := mul_le_mul_of_nonneg_left (le_trans w944431 w318966) hn
    calc 2 * ((16 / ε) ^ m * sc.T ^ cS) * sc.T ^ 10
        ≤ (16 / ε) ^ m * (sc.T ^ cS * sc.T ^ 10 * sc.T ^ (c - cS - 10)) := by linarith
      _ = (16 / ε) ^ m * sc.T ^ c := by rw [hsplit]
      _ ≤ W := w212454
  set W₁ := ⌊(W : ℝ) / sc.T ^ 10⌋₊ with hW₁
  have w502948 : (16 / ε) ^ m * sc.T ^ cS ≤ W₁ := by
    have := Nat.sub_one_lt_floor ((W : ℝ) / sc.T ^ 10)
    linarith
  have w224181 : 0 < W₁ := by
    have : (0 : ℝ) < W₁ := by linarith
    exact_mod_cast this
  have : NeZero W₁ := ⟨w224181.ne'⟩
  have w582846 : (W₁ : ℝ) * sc.T ^ 10 ≤ W := by
    have := Nat.floor_le (div_nonneg w547309.le w958089.le)
    rwa [le_div_iff₀ w958089] at this
  have w137225 : (W₁ : ℝ) ≤ W := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) w957931) w582846
  have w204307 : Real.log W₁ ≤ sc.T / 4 := le_trans (Real.log_le_log (by exact_mod_cast w224181) w137225) w601769
  have w539330 : (W₁ : ℝ) * sc.T ^ 4 ≤ W :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 (by norm_num)) (Nat.cast_nonneg _)) w582846
  set lo : ℝ := ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T with hlo
  have w702422 : (0 : ℝ) ≤ cS := Nat.cast_nonneg _
  have w282018 : lo ≤ (cS + 3) * Θ := by
    have h3 : (cS : ℝ) * Real.log sc.T ≤ cS * Θ := mul_le_mul_of_nonneg_left w154330 w702422
    have h1 := hSt.w551161
    have h2 := hSt.w713143
    rw [hlo]
    linarith
  have w584268 : (cS : ℝ) + 30 ≤ Θ := by
    have h1 := hSt.w589959
    have h2 : ((cS + 30 : ℕ) : ℝ) ≤ C := by exact_mod_cast w491196
    push_cast at h2
    linarith
  have w085399 : 0 ≤ Real.log (W : ℝ) := Real.log_natCast_nonneg W
  obtain ⟨Q, w332728, w328297, w109546⟩ :=
    w588219.w525386 (max (max lo (Real.log W + 10 * Real.log sc.T)) 0) (le_max_right _ _)
  have : NeZero Q := ⟨w332728.ne'⟩
  have w307765 : (0 : ℝ) < Q := by exact_mod_cast w332728
  have w824960 : lo ≤ Real.log Q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) w328297
  have w438776 : Real.log W + 10 * Real.log sc.T ≤ Real.log Q :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) w328297
  have w447747 : (W : ℝ) * sc.T ^ 10 ≤ Q := by
    rw [← Real.log_le_log_iff (mul_pos w547309 w958089) w307765, Real.log_mul w547309.ne' w958089.ne', Real.log_pow]
    push_cast
    linarith
  have w815902 : 0 ≤ (cS : ℝ) * Θ := mul_nonneg w702422 w423507
  have w963039 : ((cS : ℝ) + 30) * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right w584268 w423507
  have hA : max (max lo (Real.log W + 10 * Real.log sc.T)) 0 ≤ (cS + 14) * Θ := by
    refine max_le (max_le ?_ ?_) ?_ <;> linarith
  have w869645 : Real.log Q ≤ X := by linarith
  have w353729 : Real.log Q ≤ sc.T / 4 := le_trans w869645 w284504
  have w062244 : 0 ≤ Real.log (Q : ℝ) := Real.log_natCast_nonneg Q
  obtain ⟨Q₂, w173544, w900818, w941211⟩ :=
    w588219.w525386 (Real.log Q + 10 * Real.log sc.T) (add_nonneg w062244 (mul_nonneg (by norm_num) w565757))
  have : NeZero Q₂ := ⟨w173544.ne'⟩
  have w201064 : (0 : ℝ) < Q₂ := by exact_mod_cast w173544
  have w829011 : (Q : ℝ) * sc.T ^ 10 ≤ Q₂ := by
    rw [← Real.log_le_log_iff (mul_pos w307765 w958089) w201064, Real.log_mul w307765.ne' w958089.ne', Real.log_pow]
    push_cast
    linarith
  have w435889 : Real.log Q₂ ≤ X := by linarith
  have w879622 : lo ≤ Real.log Q₂ := by linarith
  have w979973 : Real.log Q₂ ≤ sc.T / 4 := le_trans w435889 w284504
  have supp : ∀ (f : ℝ≥0 → ℝ≥0), f 0 = 0 → Monotone f → (∀ t, t ≤ 1 → f t ≤ 1) → ∀ (α : w536022 κ m)
      (b : ℕ → ℝ → ℝ≥0), b = (fun j μ => f ((w144721 kl w202795 m α.2).w321324 h η j μ)) →
      (∀ (Q' : ℕ) [NeZero Q'], lo ≤ Real.log Q' → Real.log Q' ≤ sc.T / 4 → Nonempty (w.w514595 sc Q' b)) ∧
      ∀ (q : ℕ) [NeZero q], (16 / ε) ^ m * sc.T ^ cS ≤ q → Real.log q ≤ sc.T / 4 →
        ∃ ζ' : w551197 w sc q b, w464626 ζ' := by
    intro f w029106 hmono w399561 α b hb
    subst hb
    have hP := hSup C c (by omega) B x w sc h η ε Θ m κ kl w202795 N R hSt _
      (w920300.v599355.w457763.w668840.w615915 (w588219.w221972 kl w202795 m α.2) f w029106 hmono w399561)
    rw [w920300.v599355.w457763.w668840.w749018 _ f w029106] at hP
    exact hP
  have w789637 : ∀ {a b : ℝ≥0}, a ≤ b → ∀ c : ℝ≥0, c * a ≤ c * b := fun h c => mul_le_mul_of_nonneg_left h zero_le
  have w117673 : (1 / 2 : ℝ≥0) * 1 ≤ 1 := NNReal.coe_le_coe.1 (by push_cast; norm_num)
  have w399917 : (1 / 2 : ℝ≥0) * (1 + 1) ≤ 1 := NNReal.coe_le_coe.1 (by push_cast; norm_num)
  have w899229 : (5 : ℝ≥0) * (1 / 5) ≤ 1 := le_of_eq (mul_one_div_cancel (by norm_num))
  have w329684 : (1 / 2 : ℝ≥0) * (1 / 5 + 5 * (1 / 5)) ≤ 1 := NNReal.coe_le_coe.1 (by push_cast; norm_num)
  have w975141 := fun α : w536022 κ m => supp (fun t => t) rfl monotone_id (fun t ht => ht) α
    ((w144721 kl w202795 m α.2).w321324 h η) rfl
  have w181891 := fun α : w536022 κ m => supp (fun t => min t (1 / 5)) (by simp) (fun a b hab => min_le_min_right _ hab)
    (fun t ht => (min_le_left _ _).trans ht) α (fun m' μ => min ((w144721 kl w202795 m α.2).w321324 h η m' μ) (1 / 5)) rfl
  have w674732 := fun α : w536022 κ m => supp (fun t => t - 1 / 5) (by simp) (fun a b hab => tsub_le_tsub_right hab _)
    (fun t ht => tsub_le_self.trans ht) α (fun m' μ => (w144721 kl w202795 m α.2).w321324 h η m' μ - 1 / 5) rfl
  have w698750 := fun α : w536022 κ m => supp (fun t => 1 / 2 * t) (by simp) (fun a b hab => w789637 hab _)
    (fun t ht => le_trans (w789637 ht _) w117673) α ((1 / 2 : ℝ≥0) • (w144721 kl w202795 m α.2).w321324 h η)
    (by funext j μ; rfl)
  have w332981 := fun α : w536022 κ m => supp (fun t => 1 / 2 * (t + min t (1 / 5))) (by simp)
    (fun a b hab => w789637 (add_le_add hab (min_le_min_right _ hab)) _)
    (fun t ht => le_trans (w789637 (add_le_add ht ((min_le_left _ _).trans ht)) _) w399917) α
    ((1 / 2 : ℝ≥0) • ((w144721 kl w202795 m α.2).w321324 h η +
      fun m' μ => min ((w144721 kl w202795 m α.2).w321324 h η m' μ) (1 / 5))) (by funext j μ; rfl)
  have w218924 := fun α : w536022 κ m => supp (fun t => 1 / 2 * (t + (t - 1 / 5))) (by simp)
    (fun a b hab => w789637 (add_le_add hab (tsub_le_tsub_right hab _)) _)
    (fun t ht => le_trans (w789637 (add_le_add ht (tsub_le_self.trans ht)) _) w399917) α
    ((1 / 2 : ℝ≥0) • ((w144721 kl w202795 m α.2).w321324 h η +
      fun m' μ => (w144721 kl w202795 m α.2).w321324 h η m' μ - 1 / 5)) (by funext j μ; rfl)
  have w407511 := fun α : w536022 κ m => supp (fun t => 5 * min t (1 / 5)) (by simp)
    (fun a b hab => w789637 (min_le_min_right _ hab) _)
    (fun t _ => le_trans (w789637 (min_le_right _ _) _) w899229) α
    ((5 : ℝ≥0) • fun m' μ => min ((w144721 kl w202795 m α.2).w321324 h η m' μ) (1 / 5)) (by funext j μ; rfl)
  have w103059 := fun α : w536022 κ m => supp (fun t => 1 / 2 * (min t (1 / 5) + 5 * min t (1 / 5))) (by simp)
    (fun a b hab => w789637 (add_le_add (min_le_min_right _ hab)
      (w789637 (min_le_min_right _ hab) _)) _)
    (fun t _ => le_trans (w789637 (add_le_add (min_le_right _ _)
      (w789637 (min_le_right _ _) _)) _) w329684) α
    ((1 / 2 : ℝ≥0) • ((fun m' μ => min ((w144721 kl w202795 m α.2).w321324 h η m' μ) (1 / 5)) +
      (5 : ℝ≥0) • fun m' μ => min ((w144721 kl w202795 m α.2).w321324 h η m' μ) (1 / 5))) (by funext j μ; rfl)
  choose w724875 w718756 using fun α : w536022 κ m => (w975141 α).2 W w920630 w601769
  choose w872185 w124710 using fun α : w536022 κ m => (w181891 α).2 W w920630 w601769
  choose w791017 w446229 using fun α : w536022 κ m => (w674732 α).2 W₁ w502948 w204307
  choose w595952 w681382 using fun α : w536022 κ m => (w674732 α).2 W w920630 w601769
  choose w704485 w400598 using fun α : w536022 κ m => (w698750 α).2 W w920630 w601769
  choose w262807 w765011 using fun α : w536022 κ m => (w332981 α).2 W w920630 w601769
  choose w772550 w809160 using fun α : w536022 κ m => (w218924 α).2 W w920630 w601769
  choose w059313 w873588 using fun α : w536022 κ m => (w103059 α).2 W w920630 w601769
  choose w403583 w649205 using fun α : w536022 κ m => (w407511 α).2 W w920630 w601769
  have w965683 : (sc.T)⁻¹ ≤ ((1 / 5 : ℝ≥0) : ℝ) := by
    have h5 : ((1 / 5 : ℝ≥0) : ℝ) = 5⁻¹ := by norm_num
    rw [h5]
    exact inv_anti₀ (by norm_num) (by linarith [sc.w487912])
  have hθ : (1 / 5 : ℝ≥0) ≤ 1 := NNReal.coe_le_coe.1 (by push_cast; norm_num)
  have h1 : Le w961946 y (w889322.v361912 fun α => (w724875 α).tow889322) e₁ := hle w724875 w718756
  have h2 := w648824.w103970 (q' := fun _ : w536022 κ m => W) (q₁' := fun _ : w536022 κ m => W₁) (1 / 5) y
    (w889322.v361912 fun α => (w724875 α).tow889322) h1 w245098 hT hσ (fun _ => w556780) (fun _ => w582846) (fun _ => w582846)
  have h3 := w648824.w453285 (q := fun _ : w536022 κ m => W) (q' := fun _ : w536022 κ m => W₁) (Q := fun _ : w536022 κ m => Q)
    (a := fun α => (w144721 kl w202795 m α.2).w321324 h η) (θ := 1 / 5) w965683 hθ hT hσ w724875 w872185 w791017 w595952 w718756 w124710 w446229 w681382
    w704485 w262807 w772550 w400598 w765011 w809160 (fun _ => w539330) (fun _ => w447747) (fun _ => w869645)
    (fun α => ⟨(w975141 α).1 Q w824960 w353729, (w181891 α).1 Q w824960 w353729, (w674732 α).1 Q w824960 w353729⟩)
    (fun α => ⟨(w698750 α).1 Q w824960 w353729, (w332981 α).1 Q w824960 w353729, (w218924 α).1 Q w824960 w353729⟩)
    (fun _ => Q₂) (fun _ => w829011) (fun _ => w435889) (fun α => (w181891 α).1 Q₂ w879622 w979973)
  have h4 := v477383.w958393 h2 h3
  have h5 := v477383.w196144 h4 5
  have w911673 : w623087 (w889322.smul 5 (w889322.v361912 fun α => (w872185 α).tow889322)) (w889322.v361912 fun α => (w403583 α).tow889322)
      (Real.sqrt (∑ _α : w536022 κ m, ((1 + ((5 : ℝ≥0) : ℝ)) * v670591 sc 2) ^ 2)) :=
    w920300.v599355.w457763.w668840.w249509 5 fun α =>
      w648824.w276882 5 w447747 w869645 hT ((w181891 α).1 Q w824960 w353729).some ((w407511 α).1 Q w824960 w353729).some
        ((w103059 α).1 Q w824960 w353729).some (w873588 α) (w124710 α) (w649205 α)
  have h7 := v477383.w958393 h5 w911673
  have w132373 : ∀ α : w536022 κ m, (w929785 m η (-(kl : ℤ)) α.2).w321324 h η =
      (5 : ℝ≥0) • fun m' μ => min ((w144721 kl w202795 m α.2).w321324 h η m' μ) (1 / 5) := by
    intro α
    funext j μ
    show w189047.w321324 _ h η j μ = 5 * min (w189047.w321324 _ h η j μ) (1 / 5)
    unfold w189047.w321324
    split_ifs
    · rw [w588219.w735806, (w461116 kl w202795 hSt.m_pos hSt.w510850 α.2 j _).2]
    · simp
  have key : ∀ (b : w536022 κ m → ℕ → ℝ → ℝ≥0),
      (∀ α, b α = (5 : ℝ≥0) • fun m' μ => min ((w144721 kl w202795 m α.2).w321324 h η m' μ) (1 / 5)) →
      ∀ w232030 : ∀ α, w551197 w sc W (b α),
      Le w961946 (w889322.smul 5 (w792382 (1 / 5) (fun _ : w536022 κ m => W) y)) (w889322.v361912 fun α => (w232030 α).tow889322)
        (5 * e₁ + 5 * e + v670591 sc 9) := by
    intro b hb w232030
    obtain rfl : b = fun α => (5 : ℝ≥0) • fun m' μ => min ((w144721 kl w202795 m α.2).w321324 h η m' μ) (1 / 5) :=
      funext hb
    have w376869 : w623087 (w889322.v361912 fun α => (w403583 α).tow889322) (w889322.v361912 fun α => (w232030 α).tow889322)
        (Real.sqrt (∑ _α : w536022 κ m, (2 / sc.T) ^ 2)) :=
      w623087.v361912 fun α => w648824.w831460 w447747 w869645 ((w407511 α).1 Q w824960 w353729).some (w403583 α) (w232030 α)
    have w004267 := v477383.w958393 h7 w376869
    refine v477383.w879698 w004267 ?_
    have w138878 : 0 ≤ v670591 sc 2 := Real.rpow_nonneg w404670.le _
    rw [w920300.v599355.w457763.w668840.w347968 (mul_nonneg (by positivity) w138878),
      w920300.v599355.w457763.w668840.w347968 (div_nonneg (by norm_num) w404670.le)]
    have hr := w588219.w809245 w857782 w599529 (Real.sqrt_nonneg _) hs hΛ hS
    have w363163 : ((5 : ℝ≥0) : ℝ) = 5 := by norm_num
    rw [w363163]
    unfold v670591
    linarith
  exact key _ w132373 ζ

end w920300.Base.w919776
