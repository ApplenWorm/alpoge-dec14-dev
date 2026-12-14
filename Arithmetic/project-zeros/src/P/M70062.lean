module
public import P.M91130
public import P.M95805
public import P.M33401
public import P.M19419
public import P.M67785
public import P.M89178
public import P.M23119
public import P.M70208
public import P.M73919

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Base.w265753

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.Filter w920300.v193216

theorem w965272 (hH : w883580.w416668) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∀ w779472 cs : ℕ, ∃ C c : ℕ, ∀ (B x : ℝ) (w : w883580.w178017) (sc : w816080)
    (h η ε Θ : ℝ) (m κ kl w202795 N R : ℕ) [NeZero N], ∀ hS : w437033 ce C c B x sc h η ε Θ m κ kl w202795 N R,
    ∀ 𝓔 : Finset (w536022 κ m → ℤ), w604850 w779472 𝓔 N →
    ∀ (U δ e₁ S Λ e R' D o : ℝ),
      (N : ℝ) * (w779472 : ℝ) ^ m * ((κ : ℝ) * m) ^ w779472 * (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      S ≤ sc.T ^ (1 / 1000 : ℝ) → Real.log 𝓔.card + Fintype.card (w536022 κ m) * Real.log N ≤ S →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) →
      0 ≤ δ → 0 ≤ e₁ → 0 ≤ e → 0 ≤ o →
      (∀ (Q : ℕ) [NeZero Q], (∃ k : ℕ, Q = 2 ^ k) → (N : ℝ) * (w779472 : ℝ) ^ m * ((κ : ℝ) * m) ^ w779472 * (h * sc.T) ^ c ≤ Q → (3 * sc.n * Real.log sc.Y) ≤ Real.log Q → Real.log Q ≤ U →
        ∀ J : ∀ α : w536022 κ m, w.w514595 sc Q ((w891380 η m α.2).w321324 h η),
          Le (w870006 𝓔 N Q) (w889322.smul (m : ℝ≥0) (w889322.v361912 fun α => (J α).tow223076.tow889322)) (w204465 (w := w) 𝓔 N (w964453 h) R)
            (δ * Real.sqrt (Fintype.card (w536022 κ m)))) →
      (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (w779472 : ℝ) ^ m * ((κ : ℝ) * m) ^ w779472 * sc.T ^ cs ≤ N →
          ((w779472 : ℝ) / ε) ^ m * sc.T ^ cs ≤ N₁ →
          ∀ ζ : ∀ α : w536022 κ m, w551197 w sc N₁ (w715442 hS.w623496 kl kl w202795 α), (∀ α, w648824.w464626 (ζ α)) →
          Le (w137588 (𝓔 := 𝓔) (N₁ := N₁)) (w204465 (w := w) 𝓔 N (w964453 h) R) (w889322.smul (5 * m : ℝ≥0) (w889322.v361912 fun α => (ζ α).tow889322)) e₁) →
      v974137 (w204465 (w := w) 𝓔 N (w964453 h) R) S Λ e → v542217 (w204465 (w := w) 𝓔 N (w964453 h) R) R' D o →
      w648824.w974681 sc (fun α : w536022 κ m => (w240087 η m α.2).w321324 h η) (w257361 (w := w) 𝓔 N (w964453 h) R) (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) (C * δ + w648824.v670591 sc 9) := by
  classical
  refine ⟨0, fun ce _ w779472 cs => ?_⟩
  obtain ⟨w879939, hE⟩ := w527624.w227747 hH ce
  refine ⟨1, max w879939 20000, ?_⟩
  intro B x w sc h η ε Θ m κ kl w202795 N R _ hS 𝓔 w965514 U δ e₁ S Λ e R' D o w381300 w721042 w315701 hS1 hS2 w437587 w453616 hD0 hD1
    hR1 w043364 hδ he₁ he ho w285542 w985555 w751843 w545969
  set c : ℕ := max w879939 20000 with w839225
  have w613851 : w879939 ≤ c := le_max_left _ _
  have hc : 20000 ≤ c := le_max_right _ _
  have w285456 : (100 : ℝ) ≤ Θ := hS.w076532
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w423507 : (0 : ℝ) ≤ Θ := by linarith
  have w462571 : Θ ^ c ≤ sc.T := hS.w817031
  have hTi : w648824.w841544 sc := hS.w350050
  have w828013 : (3 : ℝ) ≤ sc.T :=
    le_trans (by norm_num : (3 : ℝ) ≤ 10) (le_trans (le_self_pow₀ (by norm_num) (by norm_num)) hTi.1)
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) w828013
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos w857782
  have w154330 : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le w404670]
    have := Real.exp_one_lt_d9
    linarith
  have w141207 : ∀ k : ℕ, k ≤ c → Θ ^ k ≤ sc.T := fun k hk => le_trans (pow_le_pow_right₀ w650868 hk) w462571
  have w722886 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := w109470.w339015 (a := Θ ^ 3) (T := sc.T) 1000 (by norm_num) (by positivity)
      (by rw [← pow_mul]; exact w141207 _ (by omega))
    rwa [show ((1000 : ℕ) : ℝ)⁻¹ = (1 / 1000 : ℝ) by norm_num] at this
  have w563695 : Θ ^ 10 ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have := w109470.w339015 (a := Θ ^ 10) (T := sc.T) 2000 (by norm_num) (by positivity)
      (by rw [← pow_mul]; exact w141207 _ (by omega))
    rwa [show ((2000 : ℕ) : ℝ)⁻¹ = (1 / 2000 : ℝ) by norm_num] at this
  have w714430 : (80000 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) :=
    le_trans (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) w285456 10)) w563695
  have hyz : sc.T ^ (1 / 1000 : ℝ) = (sc.T ^ (1 / 2000 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
    norm_num
  have w205120 : Real.log sc.T ≤ 2000 * sc.T ^ (1 / 2000 : ℝ) := by
    have h1 : Real.log (sc.T ^ (1 / 2000 : ℝ)) = (1 / 2000) * Real.log sc.T := Real.log_rpow w404670 _
    have h2 := Real.log_le_sub_one_of_pos (show 0 < sc.T ^ (1 / 2000 : ℝ) by linarith)
    linarith
  have w289965 : 40 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [hyz, sq]
    have h1 := mul_le_mul_of_nonneg_right w714430 (by linarith : (0 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ))
    linarith
  have hy0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg w404670.le _
  have he1 : 0 ≤ w648824.v670591 sc 1 := Real.rpow_nonneg w404670.le _
  have w622682 : w648824.v670591 sc 1 ≤ w648824.v670591 sc 6 := by
    simp only [w648824.v670591]
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w063540 : 2 * w648824.v670591 sc 6 ≤ w648824.v670591 sc 9 := by
    simp only [w648824.v670591]
    have hsplit : sc.T ^ (-((1 / 3 : ℝ) ^ 9)) =
        sc.T ^ ((1 / 3 : ℝ) ^ 6 - (1 / 3 : ℝ) ^ 9) * sc.T ^ (-((1 / 3 : ℝ) ^ 6)) := by
      rw [← Real.rpow_add w404670]
      congr 1
      ring
    have w112245 : sc.T ^ (1 / 2000 : ℝ) ≤ sc.T ^ ((1 / 3 : ℝ) ^ 6 - (1 / 3 : ℝ) ^ 9) :=
      Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    have hp0 : 0 ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 6)) := Real.rpow_nonneg w404670.le _
    rw [hsplit]
    have h1 := mul_le_mul_of_nonneg_right (le_trans (by linarith : (2 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ)) w112245) hp0
    linarith
  have hε0 : 0 < ε := hS.ε_pos
  have w169478 : 0 < κ := by
    rw [hS.w219194]
    exact Nat.ceil_pos.2 (pow_pos (inv_pos.2 hε0) 2)
  haveI : Nonempty (w536022 κ m) := ⟨(⟨0, w169478⟩, 0)⟩
  have hσ : (Fintype.card (w536022 κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hcard : (Fintype.card (w536022 κ m) : ℝ) = κ * (m + 1) := by
      simp only [w536022, Fintype.card_prod, Fintype.card_fin]
      push_cast
      ring
    rw [hcard]
    have hk := hS.w592938
    have hm := hS.w937904
    have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul hk (by linarith) (by positivity) w423507
    have w911673 : Θ + 1 ≤ Θ * Θ := by linarith [mul_le_mul_of_nonneg_right w285456 w423507]
    have h2 : Θ * (Θ + 1) ≤ Θ ^ 3 :=
      le_trans (mul_le_mul_of_nonneg_left w911673 w423507) (le_of_eq (by ring))
    linarith
  have hM1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card (w536022 κ m)) := by
    rw [Real.one_le_sqrt]
    have : 0 < Fintype.card (w536022 κ m) := Fintype.card_pos
    exact_mod_cast this
  have hN2 : (2 : ℝ) ≤ N := by
    have h1 := hS.w265841
    have ha : (1 : ℝ) ≤ (((1 : ℕ) : ℝ) / ε) ^ (2 * m) := by
      apply one_le_pow₀
      rw [Nat.cast_one, one_div]
      exact (one_le_inv₀ hε0).2 (by linarith [hS.w421817])
    have hb : (1 : ℝ) ≤ ((κ : ℝ) * m) ^ (1 : ℕ) := by
      rw [pow_one]
      have h3 : (1 : ℝ) ≤ κ := by exact_mod_cast w169478
      have h4 : (1 : ℝ) ≤ m := by exact_mod_cast hS.m_pos
      exact one_le_mul_of_one_le_of_one_le h3 h4
    have w009678 : (2 : ℝ) ≤ sc.T ^ c := le_trans (by linarith) (le_self_pow₀ w857782 (by omega))
    have hab : (1 : ℝ) ≤ (((1 : ℕ) : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ (1 : ℕ) :=
      one_le_mul_of_one_le_of_one_le ha hb
    calc (2 : ℝ) ≤ sc.T ^ c := w009678
      _ ≤ (((1 : ℕ) : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ (1 : ℕ) * sc.T ^ c :=
          le_mul_of_one_le_left (pow_nonneg w404670.le c) hab
      _ ≤ N := h1
  have hA1 : (1 : ℝ) ≤ (N : ℝ) * (w779472 : ℝ) ^ m * ((κ : ℝ) * m) ^ w779472 := by
    obtain ⟨e0, he0⟩ := w965514.1
    have hb := w965514.2.2 (⟨e0, he0⟩, fun _ => 1) (⟨0, w169478⟩, 0)
    have w193780 : 2 ≤ N := by exact_mod_cast hN2
    haveI : Fact (1 < N) := ⟨by omega⟩
    have w713276 : w877402 𝓔 N (⟨e0, he0⟩, fun _ => 1) (⟨0, w169478⟩, 0) ≠ 0 := by
      show (N : ℤ) * e0 (⟨0, w169478⟩, 0) + (((1 : ZMod N).val : ℕ) : ℤ) ≠ 0
      rw [ZMod.val_one]
      intro h0
      have hd : (N : ℤ) ∣ 1 := ⟨-(e0 (⟨0, w169478⟩, 0)), by push_cast at h0; linear_combination h0⟩
      have := Int.eq_one_of_dvd_one (by positivity) hd
      omega
    have h1 : (1 : ℝ) ≤ |((w877402 𝓔 N (⟨e0, he0⟩, fun _ => 1) (⟨0, w169478⟩, 0) : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs w713276
    linarith
  have w420040 : 1 ≤ h := le_trans (one_le_pow₀ w857782) hS.w370779.w712866
  have w646872 : sc.T ≤ h * sc.T := le_mul_of_one_le_left w404670.le w420040
  have w839483 : sc.T ^ 4 ≤ (h * sc.T) ^ c :=
    le_trans (pow_le_pow_left₀ w404670.le w646872 4) (pow_le_pow_right₀ (by linarith) (by omega))
  have w732201 : 0 ≤ (h * sc.T) ^ c := le_trans (by positivity) w839483
  have hlo : (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) :=
    le_trans (le_mul_of_one_le_left w732201 hA1) w381300
  have hΓ : Real.log (Fintype.card (w799124 𝓔 N)) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hc1 : (Fintype.card (w799124 𝓔 N) : ℝ) = (𝓔.card : ℝ) * (N : ℝ) ^ Fintype.card (w536022 κ m) := by
      simp [w799124, Fintype.card_prod, Fintype.card_fun, ZMod.card]
    have w076856 : (0 : ℝ) < 𝓔.card := by exact_mod_cast w965514.1.card_pos
    have w595136 : (0 : ℝ) < N := by linarith
    rw [hc1, Real.log_mul w076856.ne' (by positivity), Real.log_pow]
    linarith
  have hU' : U - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have w365556 : ∀ (Q : ℕ) [NeZero Q], (h * sc.T) ^ c ≤ Q → 3 * sc.n * Real.log sc.Y ≤ Real.log Q →
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → ∀ i : ℕ, Nonempty (w.w514595 sc Q ((w891380 η m i).w321324 h η)) :=
    fun Q _ => hE c w613851 1 B x w sc h η ε Θ m κ kl w202795 N R hS Q
  haveI : Nonempty ↥𝓔 := w965514.1.to_subtype
  obtain ⟨y₀, hy₀⟩ : ∃ y : w889322 w (w536022 κ m → ZMod N), y = push (v663963 (Equiv.prodComm (w536022 κ m → ZMod N) ↥𝓔)
      (v477383.w546029 _) (w062687 (5 * m : ℝ≥0) Prod.fst (w204465 (w := w) 𝓔 N (w964453 h) R))) := ⟨_, rfl⟩
  have w831980 : w648824.w974681 sc (fun α : w536022 κ m => (w891380 η m α.2).w321324 h η) (w889322.smul ((m : ℝ≥0)⁻¹) y₀)
      (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) (δ + w648824.v670591 sc 6 + 2 * w648824.v670591 sc 1) := by
    intro Q _ hQq w669174 J
    obtain ⟨e₀, he₀⟩ : ∃ k : ℕ, k = ⌊U / Real.log 2⌋₊ := ⟨_, rfl⟩
    obtain ⟨Q₀, w686030⟩ : ∃ Q' : ℕ, Q' = 2 ^ e₀ := ⟨_, rfl⟩
    haveI : NeZero Q₀ := ⟨by rw [w686030]; exact pow_ne_zero _ two_ne_zero⟩
    have w667311 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have w437485 : Real.log 2 < 1 := by
      have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
      linarith
    have w416294 : 0 ≤ U := le_trans (by positivity) w721042
    have w938919 : Real.log (Q₀ : ℝ) = e₀ * Real.log 2 := by
      rw [w686030, Nat.cast_pow, Real.log_pow]
      norm_num
    have w977650 : Real.log (Q₀ : ℝ) ≤ U := by
      rw [w938919]
      have h1 : (e₀ : ℝ) ≤ U / Real.log 2 := by
        rw [he₀]
        exact Nat.floor_le (div_nonneg w416294 w667311.le)
      calc (e₀ : ℝ) * Real.log 2 ≤ U / Real.log 2 * Real.log 2 := mul_le_mul_of_nonneg_right h1 w667311.le
        _ = U := div_mul_cancel₀ U w667311.ne'
    have w836770 : U - 1 ≤ Real.log (Q₀ : ℝ) := by
      rw [w938919]
      have h1 : U / Real.log 2 < e₀ + 1 := by
        rw [he₀]
        exact Nat.lt_floor_add_one _
      rw [div_lt_iff₀ w667311] at h1
      linarith
    have w197184 := w669174 (⟨0, w169478⟩, 0)
    have w787671 : 3 * sc.n * Real.log sc.Y ≤ Real.log (Q₀ : ℝ) := by linarith [w197184.1, w197184.2]
    have w359129 : (0 : ℝ) < Q₀ := by
      rw [w686030]
      positivity
    have w620741 : Real.exp (3 * sc.n * Real.log sc.Y) ≤ Q₀ := w109470.w732377 w359129 w787671
    have w233202 : (N : ℝ) * (w779472 : ℝ) ^ m * ((κ : ℝ) * m) ^ w779472 * (h * sc.T) ^ c ≤ Q₀ := le_trans w381300 w620741
    have w573360 : (h * sc.T) ^ c ≤ Q₀ := le_trans hlo w620741
    have w339282 : Real.log (Q₀ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
    have J₀ : ∀ α : w536022 κ m, w.w514595 sc Q₀ ((w891380 η m α.2).w321324 h η) :=
      fun α => Classical.choice (w365556 Q₀ w573360 w787671 w339282 α.2)
    have H1 := w285542 Q₀ ⟨e₀, w686030⟩ w233202 w787671 w977650 J₀
    have hex₀ : ∀ (Q' : ℕ) [NeZero Q'], Q₀ ≤ Q' → Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) →
        ∀ α : w536022 κ m, Nonempty (w.w514595 sc Q' ((w891380 η m α.2).w321324 h η)) := by
      intro Q' _ hQQ' w786840 α
      have h1 : (Q₀ : ℝ) ≤ Q' := by exact_mod_cast hQQ'
      exact w365556 Q' (le_trans w573360 h1) (le_trans w787671 (Real.log_le_log w359129 h1)) w786840 α.2
    have ht : ∀ (γ : w799124 𝓔 N) (α : w536022 κ m), (|((-((N : ℤ) * γ.1.1 α) : ℤ) : ℝ)|) * sc.T ^ 4 ≤ Q₀ := by
      intro γ α
      have hb := w965514.2.2 (γ.1, 0) α
      have hr : w877402 𝓔 N (γ.1, 0) α = (N : ℤ) * γ.1.1 α := by simp [w877402]
      rw [hr] at hb
      have h1 : |((-((N : ℤ) * γ.1.1 α) : ℤ) : ℝ)| = |(((N : ℤ) * γ.1.1 α : ℤ) : ℝ)| := by
        push_cast
        exact abs_neg _
      rw [h1]
      calc |(((N : ℤ) * γ.1.1 α : ℤ) : ℝ)| * sc.T ^ 4
          ≤ (N : ℝ) * (w779472 : ℝ) ^ m * ((κ : ℝ) * m) ^ w779472 * sc.T ^ 4 :=
            mul_le_mul_of_nonneg_right hb (by positivity)
        _ ≤ (N : ℝ) * (w779472 : ℝ) ^ m * ((κ : ℝ) * m) ^ w779472 * (h * sc.T) ^ c :=
            mul_le_mul_of_nonneg_left w839483 (by linarith)
        _ ≤ Q₀ := w233202
    have H2 := w906649.w609272 (p := fun α : w536022 κ m => (w891380 η m α.2).w321324 h η) hTi hσ hΓ Q₀
      (by linarith) (by linarith) hex₀ J₀ (fun (γ : w799124 𝓔 N) (α : w536022 κ m) => -((N : ℤ) * γ.1.1 α)) ht 5
      (by norm_num)
    have w267225 := w196144 H2 (m : ℝ≥0)
    have hiff : ∀ a a' : w799124 𝓔 N, (fun (γ : w799124 𝓔 N) (α : w536022 κ m) => -((N : ℤ) * γ.1.1 α)) a =
        (fun (γ : w799124 𝓔 N) (α : w536022 κ m) => -((N : ℤ) * γ.1.1 α)) a' ↔ a.1 = a'.1 := by
      intro a a'
      have w595136 : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
      constructor
      · intro hh
        apply Subtype.ext
        funext α
        have h1 := congrFun hh α
        simp only [neg_inj] at h1
        exact mul_left_cancel₀ w595136 h1
      · intro hh
        funext α
        simp only [hh]
    have w367080 : w062687 (5 * m : ℝ≥0) Prod.fst (w204465 (w := w) 𝓔 N (w964453 h) R) =
        add (w204465 (w := w) 𝓔 N (w964453 h) R) (v173046.w968287 (5 * m : ℝ≥0) (Prod.fst : w799124 𝓔 N → ↥𝓔)) :=
      w467935.w547256 rfl
    have w558071 : w062687 (5 * m : ℝ≥0) Prod.fst (w204465 (w := w) 𝓔 N (w964453 h) R) =
        add (w889322.smul (m : ℝ≥0) (v173046.w968287 (w := w) 5
          (fun (γ : w799124 𝓔 N) (α : w536022 κ m) => -((N : ℤ) * γ.1.1 α)))) (w204465 (w := w) 𝓔 N (w964453 h) R) := by
      apply w467935.w547256
      funext X
      show (w204465 (w := w) 𝓔 N (w964453 h) R).Y X ⊞₂ (5 * m : ℝ≥0) • w851296 w.A.tow058570 (fun o => (X o).1) =
        (m : ℝ≥0) • ((5 : ℝ≥0) • w851296 w.A.tow058570
          (fun o => (fun (γ : w799124 𝓔 N) (α : w536022 κ m) => -((N : ℤ) * γ.1.1 α)) (X o))) ⊞₂
          (w204465 (w := w) 𝓔 N (w964453 h) R).Y X
      rw [w903466.w661912, smul_smul, mul_comm (m : ℝ≥0) 5]
      congr 2
      exact (w109470.w919878 X _ (Prod.fst : w799124 𝓔 N → ↥𝓔) hiff).symm
    have h₁ : Le (w870006 𝓔 N Q₀) (w889322.smul (m : ℝ≥0) (w889322.v361912 fun α => (J₀ α).tow223076.tow889322))
        (w062687 (5 * m : ℝ≥0) Prod.fst (w204465 (w := w) 𝓔 N (w964453 h) R))
        (δ * Real.sqrt (Fintype.card (w536022 κ m))) := by
      rw [w367080]
      exact v455543 H1 _
    have h₂ : Le (fun (B : w536022 κ m → ZMod Q₀) (γ : w799124 𝓔 N) α => B α + (((-((N : ℤ) * γ.1.1 α)) : ℤ) : ZMod Q₀))
        (w889322.smul (m : ℝ≥0) (w889322.v361912 fun α => (J₀ α).tow223076.tow889322))
        (w062687 (5 * m : ℝ≥0) Prod.fst (w204465 (w := w) 𝓔 N (w964453 h) R)) ((m : ℝ≥0) * w648824.v670591 sc 6) := by
      rw [w558071]
      exact v455543 w267225 _
    have h₃ := w172352 h₁ h₂
    have h₄ := w854150 h₃ (v477383.w546029 (Equiv.prodComm (w536022 κ m → ZMod N) ↥𝓔))
    have h₅ : Le w961946 (w889322.smul (m : ℝ≥0) (w889322.v361912 fun α => (J₀ α).tow223076.tow889322)) y₀
        (δ * Real.sqrt (Fintype.card (w536022 κ m)) + (m : ℝ≥0) * w648824.v670591 sc 6) := by
      rw [hy₀]
      refine w892136 (fun a p => ?_) h₄
      funext α
      simp only [w870006, w877402, w961946, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
      push_cast
      ring
    have h₆ := w196144 h₅ ((m : ℝ≥0)⁻¹)
    have hm0 : (m : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (by have := hS.m_pos; omega)
    have w387345 : w889322.smul ((m : ℝ≥0)⁻¹) (w889322.smul (m : ℝ≥0) (w889322.v361912 fun α => (J₀ α).tow223076.tow889322)) =
        w889322.v361912 fun α => (J₀ α).tow223076.tow889322 := by
      apply w467935.w547256
      funext X
      show (m : ℝ≥0)⁻¹ • (m : ℝ≥0) • _ = _
      rw [smul_smul, inv_mul_cancel₀ hm0, one_smul]
    rw [w387345] at h₆
    have h₇ : Le w961946 (w889322.v361912 fun α => (J₀ α).tow223076.tow889322) (w889322.smul ((m : ℝ≥0)⁻¹) y₀)
        ((δ + w648824.v670591 sc 6) * Real.sqrt (Fintype.card (w536022 κ m))) := by
      refine w879698 h₆ ?_
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hS.m_pos
      have w960645 : (m : ℝ) ≠ 0 := by positivity
      have w439291 : 0 ≤ w648824.v670591 sc 6 := Real.rpow_nonneg w404670.le _
      have hs0 : 0 ≤ Real.sqrt (Fintype.card (w536022 κ m)) := Real.sqrt_nonneg _
      have hmi : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1
      have w163815 : 0 ≤ (m : ℝ)⁻¹ := by positivity
      have hds : 0 ≤ δ * Real.sqrt (Fintype.card (w536022 κ m)) := mul_nonneg hδ hs0
      simp only [NNReal.coe_inv, NNReal.coe_natCast]
      calc (m : ℝ)⁻¹ * (δ * Real.sqrt (Fintype.card (w536022 κ m)) + m * w648824.v670591 sc 6)
          = (m : ℝ)⁻¹ * (δ * Real.sqrt (Fintype.card (w536022 κ m))) + w648824.v670591 sc 6 := by
            rw [mul_add, ← mul_assoc (m : ℝ)⁻¹ (m : ℝ), inv_mul_cancel₀ w960645, one_mul]
        _ ≤ δ * Real.sqrt (Fintype.card (w536022 κ m)) + w648824.v670591 sc 6 * Real.sqrt (Fintype.card (w536022 κ m)) := by
            have h1 := mul_le_of_le_one_left hds hmi
            have h2 := le_mul_of_one_le_right w439291 hM1
            linarith
        _ = (δ + w648824.v670591 sc 6) * Real.sqrt (Fintype.card (w536022 κ m)) := by ring
    have hq4 : ∀ α : w536022 κ m, ((fun _ : w536022 κ m => N) α : ℝ) * sc.T ^ 4 ≤ Q α := by
      intro α
      have h1 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ w857782 (by norm_num)
      exact le_trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) (hQq α)
    have w227398 : ∀ α : w536022 κ m, (Q α : ℝ) * sc.T ^ 4 ≤ ((fun _ : w536022 κ m => Q₀) α : ℝ) := by
      intro α
      have w312784 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
      have hpos : (0 : ℝ) < Q α * sc.T ^ 4 := by positivity
      show (Q α : ℝ) * sc.T ^ 4 ≤ Q₀
      rw [← Real.log_le_log_iff hpos w359129, Real.log_mul w312784.ne' (by positivity), Real.log_pow]
      have := (w669174 α).2
      push_cast
      linarith
    exact w648824.w975252 (Q₀ := fun _ : w536022 κ m => Q₀) (Q := Q) hTi hσ (w889322.smul ((m : ℝ≥0)⁻¹) y₀)
      (fun _ => w339282) J₀ h₇ hq4 w227398 J
  have hA2 := w648824.w946291 hTi hσ hU' ((5 : ℝ≥0)⁻¹) (w889322.smul ((m : ℝ≥0)⁻¹) y₀)
    (fun Q _ _ w669174 α => by
      have w307765 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
      exact w365556 (Q α) (le_trans hlo (w109470.w732377 w307765 (w669174 α).1)) (w669174 α).1
        (le_trans (w669174 α).2 hU') α.2) w831980
  have hp : (fun α : w536022 κ m => (5 : ℝ≥0)⁻¹ • (w891380 η m α.2).w321324 h η) =
      fun α => (w240087 η m α.2).w321324 h η := by
    funext α j μ
    simp only [Pi.smul_apply, smul_eq_mul, w189047.w321324, w240087]
    split_ifs <;> simp [div_eq_inv_mul]
  have hy : w889322.smul ((5 : ℝ≥0)⁻¹) (w889322.smul ((m : ℝ≥0)⁻¹) y₀) = w257361 (w := w) 𝓔 N (w964453 h) R := by
    apply w467935.w547256
    funext X
    rw [hy₀]
    show (5 : ℝ≥0)⁻¹ • (m : ℝ≥0)⁻¹ • _ = ((5 * m : ℝ≥0))⁻¹ • _
    rw [smul_smul, mul_inv]
  rw [hp, hy] at hA2
  unfold w648824.w974681 at hA2 ⊢
  intro Q _ hQq w669174 J
  refine w879698 (hA2 Q hQq w669174 J) ?_
  have hs0 : 0 ≤ Real.sqrt (Fintype.card (w536022 κ m)) := Real.sqrt_nonneg _
  apply mul_le_mul_of_nonneg_right _ hs0
  simp only [NNReal.coe_inv, NNReal.coe_ofNat, Nat.cast_one, one_mul]
  linarith

end w920300.Base.w265753
