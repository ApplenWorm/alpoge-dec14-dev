module

public import P.M91130
public import P.M09247
public import P.M34069
public import P.M43701
public import P.M23067
public import P.M00916
public import P.M11926
public import P.M05341
public import P.M10658
public import P.M34013
public import P.M68584

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Base.v476997

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w648824 w920300.v599355 w920300.Filter

private theorem w252810 {n w369714 w864910 w900349 w082622 c cS : ℝ} (hn : 2 ≤ n) (hT : 0 ≤ w864910) (w234599 : 0 ≤ cS) (hc : 3 * cS ≤ c)
    (w133564 : c * w864910 ≤ w900349) (w068227 : w900349 ≤ w082622) (hlo : 3 * n * w369714 ≤ w082622) : (n + 2) * w369714 + cS * w864910 ≤ w082622 := by
  have h1 : 3 * cS * w864910 ≤ c * w864910 := mul_le_mul_of_nonneg_right hc hT
  have h2 : 0 ≤ cS * w864910 := mul_nonneg w234599 hT
  rcases le_or_gt 0 w369714 with hY | hY
  · have h3 : (n + 2) * w369714 ≤ 2 * n * w369714 := by nlinarith
    nlinarith
  · have h3 : (n + 2) * w369714 ≤ 0 := by nlinarith
    nlinarith

private theorem w746573 {η : ℝ} (hη : 0 < η) {m i kl w202795 : ℕ} (hm : 1 ≤ m) (w407437 : w202795 = ⌈Real.log 2 / η⌉₊) :
    (w891380 η m i).v364617 m (-(kl : ℤ)) w202795 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨fun k => ?_, fun j k => ?_, fun j k hj => ?_, fun j k w713276 => ?_⟩
  · intro j j' hjj'
    simp only [w891380]
    split_ifs
    · simp only [v599355.v407895]
      apply Real.toNNReal_le_toNNReal
      have : (j : ℝ) ≤ j' := by exact_mod_cast hjj'
      have : ((i : ℝ) + j) / m ≤ ((i : ℝ) + j') / m := by gcongr
      linarith
    · exact le_rfl
  · simp only [w891380]
    split_ifs
    · simp only [v599355.v407895]
      apply Real.toNNReal_le_one.mpr
      have : (0 : ℝ) ≤ ((i : ℝ) + j) / m := by positivity
      linarith
    · exact zero_le_one
  · simp only [w891380]
    split_ifs
    · simp only [v599355.v407895]
      apply Real.toNNReal_eq_zero.mpr
      have : (m : ℝ) ≤ (i : ℝ) + j := by
        have : (m : ℝ) ≤ j := by exact_mod_cast hj
        have : (0 : ℝ) ≤ i := Nat.cast_nonneg _
        linarith
      have : (1 : ℝ) ≤ ((i : ℝ) + j) / m := by rw [le_div_iff₀ hm0]; linarith
      linarith
    · rfl
  · have hb : v599355.w864605 η k := by
      by_contra hk
      exact w713276 (by simp [w891380, hk])
    obtain ⟨h1, h2⟩ := hb
    have w532320 : (0 : ℤ) ≤ k := by
      by_contra hk
      have w578897 : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      have : Real.exp (k * η) < 1 := by
        have h0 : Real.exp (k * η) < Real.exp 0 := Real.exp_lt_exp.mpr (by nlinarith)
        rwa [Real.exp_zero] at h0
      linarith
    refine ⟨le_trans (by simp) w532320, ?_⟩
    have h3 : ((k : ℝ) + 1) * η ≤ Real.log (8 / 5) := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      exact h2
    have h4 : Real.log (8 / 5) < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
    have h5 : (k : ℝ) + 1 < Real.log 2 / η := by
      rw [lt_div_iff₀ hη]
      linarith
    have w911673 : Real.log 2 / η ≤ (w202795 : ℝ) := by rw [w407437]; exact Nat.le_ceil _
    have h7 : (k : ℝ) < (w202795 : ℝ) := by linarith
    exact_mod_cast h7


theorem w923053 (hH : w883580.w416668) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (B x : ℝ) (w : w883580.w178017) (sc : w816080) (h η ε Θ : ℝ) (m κ kl w202795 N R : ℕ) [NeZero N],
    w437033 ce C c B x sc h η ε Θ m κ kl w202795 N R →
    ∀ (W q q₁ : ℕ) [NeZero W] [NeZero q] [NeZero q₁], (W : ℝ) * sc.T ^ 10 ≤ N → (q : ℝ) * sc.T ^ 10 ≤ W →
      (q₁ : ℝ) * sc.T ^ 10 ≤ q → (16 / ε) ^ m * sc.T ^ c ≤ q₁ →
    ∀ (y : w889322 w (w502244.Box fun _ : w536022 κ m => N)) (R' D o U δ e₁ Λ e : ℝ),
      0 ≤ R' → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → R' + o ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      v542217 y R' D o → v974137 y (sc.T ^ (1 / 1000 : ℝ)) Λ e →
      w974681 sc (fun α : w536022 κ m => (w891380 η m α.2).w321324 h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : w536022 κ m, w551197 w sc W ((w929785 m η (-(kl : ℤ)) α.2).w321324 h η), (∀ α, w464626 (ζ α)) →
        Le w961946 y (w889322.v361912 fun α => (ζ α).tow889322) e₁) →
      w974681 sc (fun α : w536022 κ m => (w891380 η m α.2).w321324 h η) (v243971 1 (fun _ : w536022 κ m => q) y)
        (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) (δ + v670591 sc 2) := by
  obtain ⟨w634582, hS⟩ := w919776.w206736.w091508 hH
  refine ⟨w634582, fun ce hce => ?_⟩
  obtain ⟨cS, w156657, hsup⟩ := hS ce hce
  refine ⟨1, max (max w156657 (3 * cS)) 3000, fun C c hC hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl w202795 N R _ hSt W q q₁ _ _ _ w556780 hqW w181936 _ y R' D o U δ e₁ Λ e _ _ _ _ _ _ _ _ _ _
    w721042 w315701 _ _ w726839 _
  have w309750 := hsup C c (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc) B x w sc h η ε Θ m κ kl w202795
    N R hSt
  clear hsup hS
  have hc3 : 3000 ≤ c := le_trans (le_max_right _ _) hc
  have w234599 : 3 * cS ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have w285456 : (100 : ℝ) ≤ Θ := hSt.w076532
  have w650868 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) w285456
  have w462571 : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ w650868 hc3) hSt.w817031
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ w650868) w462571
  have w404670 : (0 : ℝ) < sc.T := by linarith
  set s : ℝ := sc.T ^ (1 / 1000 : ℝ) with hs
  have w874173 : Θ ^ 3 ≤ s := by
    have h0 : (0 : ℝ) ≤ Θ ^ 3 := by positivity
    rw [hs, show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 w404670.le (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact w462571
  have hs1 : (1 : ℝ) ≤ s := le_trans (one_le_pow₀ w650868) w874173
  have w941848 : s ≤ sc.T / 4 := by
    have hTs : sc.T = s ^ 1000 := by
      rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
      norm_num
    have h4 : (4 : ℝ) ≤ s :=
      le_trans (le_trans (by linarith : (4 : ℝ) ≤ Θ) (le_self_pow₀ w650868 (by norm_num))) w874173
    have : s * 4 ≤ s ^ 1000 := by
      calc s * 4 ≤ s * s ^ 999 := mul_le_mul_of_nonneg_left (le_trans h4 (le_self_pow₀ hs1 (by norm_num)))
            (by linarith)
        _ = s ^ 1000 := by ring
    rw [hTs]
    linarith
  have w420040 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ w857782) hSt.w370779.w712866
  have w154330 : Real.log sc.T ≤ Θ := by
    exact le_trans (Real.log_le_log w404670 (le_mul_of_one_le_left w404670.le w420040)) hSt.w198321
  have w565757 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w134156 : 620 * Θ ≤ Θ ^ 3 := by
    have h2 : (620 : ℝ) ≤ Θ ^ 2 := by nlinarith
    calc 620 * Θ ≤ Θ ^ 2 * Θ := mul_le_mul_of_nonneg_right h2 (by linarith)
      _ = Θ ^ 3 := by ring
  have hσ : (Fintype.card (w536022 κ m) : ℝ) ≤ s := by
    have hcard : (Fintype.card (w536022 κ m) : ℝ) = κ * (m + 1) := by
      simp [w536022, Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    have hκ : (κ : ℝ) ≤ Θ := hSt.w592938
    have hm : (m : ℝ) + 1 ≤ 2 * Θ := by have := hSt.w937904; linarith
    have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (2 * Θ) := mul_le_mul hκ hm (by positivity) (by linarith)
    have h2 : Θ * (2 * Θ) ≤ Θ ^ 3 := by
      calc Θ * (2 * Θ) = 2 * Θ ^ 2 := by ring
        _ ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = Θ ^ 3 := by ring
    linarith
  have hUT : U + 30 * Real.log sc.T ≤ s := by linarith
  have w908310 : Real.log N + 30 * Real.log sc.T ≤ U := by
    have := hSt.w880545
    linarith
  have w216720 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ w857782
  have w957931 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ w857782
  have w190203 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have w419551 : (q : ℝ) * sc.T ^ 4 ≤ N := by
    have h1 : (q : ℝ) * sc.T ^ 4 ≤ q * sc.T ^ 10 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 (by norm_num)) w190203
    have h2 : (W : ℝ) ≤ W * sc.T ^ 10 := le_mul_of_one_le_right (Nat.cast_nonneg _) w957931
    linarith
  have w291209 : sc.T ^ c ≤ (N : ℝ) := by
    have hε : (1 : ℝ) ≤ (C : ℝ) / ε := by
      rw [le_div_iff₀ hSt.ε_pos]
      have : (1 : ℝ) ≤ C := by exact_mod_cast hC
      have := hSt.w421817
      linarith
    have w169478 : (1 : ℝ) ≤ κ := by
      have : 1 ≤ κ := by
        rw [hSt.w219194]
        apply Nat.one_le_iff_ne_zero.mpr
        intro h0
        rw [Nat.ceil_eq_zero] at h0
        have : (0 : ℝ) < ε⁻¹ ^ 2 := by have := hSt.ε_pos; positivity
        linarith
      exact_mod_cast this
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hSt.m_pos
    have h1 : (1 : ℝ) ≤ ((C : ℝ) / ε) ^ (2 * m) := one_le_pow₀ hε
    have h2 : (1 : ℝ) ≤ ((κ : ℝ) * m) ^ C := one_le_pow₀ (one_le_mul_of_one_le_of_one_le w169478 hm1)
    have h3 : (1 : ℝ) ≤ ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C := one_le_mul_of_one_le_of_one_le h1 h2
    have h4 : (0 : ℝ) ≤ sc.T ^ c := by positivity
    calc sc.T ^ c = 1 * sc.T ^ c := (one_mul _).symm
      _ ≤ ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c := mul_le_mul_of_nonneg_right h3 h4
      _ ≤ N := hSt.w265841
  have w587115 : (c : ℝ) * Real.log sc.T ≤ Real.log N := by
    have w595136 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) w291209
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) w291209
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hSt.w069231
  refine w648824.w584892 hSt.w350050 hσ hUT (fun _ => w419551) (fun _ => w908310) y ?_ w726839
  intro Q _ hQ w669174 α
  have w312784 := hQ α
  obtain ⟨hlo, hhi⟩ := w669174 α
  have w307765 : (0 : ℝ) < Q α := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (Q α)))
  have w068227 : (N : ℝ) ≤ Q α := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) w957931) w312784
  have w119461 : Real.log N ≤ Real.log (Q α) :=
    Real.log_le_log (lt_of_lt_of_le (by positivity) w291209) w068227
  have w338353 : (3 * cS : ℝ) ≤ c := by exact_mod_cast w234599
  refine (w309750 (w891380 η m α.2) (w746573 hSt.hη hSt.m_pos hSt.w510850)).1 (Q α) ?_ (by linarith)
  exact w252810 hn2 w565757 (Nat.cast_nonneg _) w338353 w587115 w119461 hlo

end w920300.Base.v476997
