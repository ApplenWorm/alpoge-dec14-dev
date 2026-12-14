module
public import P.M09698
public import P.M88786

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w426691

open w883580 w357961 w357961.w080701 w357961.w080701.w063112 w903466 w920300.w047857 w920300.Filter

theorem w357639 {ι : Type} [Fintype ι] (A : ι → w131897 → Prop) :
    v780494 (fun o => ∃ i, A i o) ≤ ∑ i, v780494 (A i) := by
  unfold v780494
  have e : {o : w131897 | ∃ i, A i o} = ⋃ i, {o | A i o} := by ext; simp
  rw [e]
  exact measureReal_iUnion_fintype_le _

theorem w068157 {A B : w131897 → Prop} (h : ∀ o, A o → B o) : v780494 A ≤ v780494 B := by
  unfold v780494
  exact measureReal_mono (fun o ho => h o ho) (measure_ne_top _ _)

theorem w605858 (N N₁ : ℕ) [NeZero N] :
    (Finset.univ.filter fun a : ZMod N => N ≤ a.val + N₁).card ≤ N₁ := by
  calc (Finset.univ.filter fun a : ZMod N => N ≤ a.val + N₁).card
      ≤ (Finset.Ico (N - N₁) N).card := by
        refine Finset.card_le_card_of_injOn (fun a => a.val) ?_ ?_
        · intro a ha
          have ha' : N ≤ a.val + N₁ := by simpa using ha
          have hl := ZMod.val_lt a
          simp only [Finset.mem_coe, Finset.mem_Ico, Finset.coe_Ico, Set.mem_Ico]
          omega
        · intro a _ b _ h
          exact ZMod.val_injective N h
    _ = N - (N - N₁) := Nat.card_Ico _ _
    _ ≤ N₁ := by omega

theorem w299895 {N N₁ : ℕ} [NeZero N] {ξ : w131897 → ZMod N} (hξ : w369767 ξ) :
    v780494 (fun o => N ≤ (ξ o).val + N₁) ≤ (N₁ : ℝ) / N := by
  rw [w134808 hξ (fun a : ZMod N => N ≤ a.val + N₁)]
  unfold w932335.v780494
  rw [ZMod.card]
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have h' : ((Finset.univ.filter fun a : ZMod N => N ≤ a.val + N₁).card : ℝ) ≤ N₁ := by
    exact_mod_cast w605858 N N₁
  convert div_le_div_of_nonneg_right h' hN.le using 3
  congr 1
  ext a
  simp

theorem w615567 {T a : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ha : 1 / 1000 ≤ a) : 16 ≤ T ^ a := by
  have h0 : (16 : ℝ) ^ (1000 : ℕ) ≤ (10 : ℝ) ^ 5000 := by
    calc (16 : ℝ) ^ (1000 : ℕ) ≤ ((10 : ℝ) ^ 5) ^ (1000 : ℕ) :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) 1000
      _ = (10 : ℝ) ^ 5000 := by rw [← pow_mul]
  have h1 : (16 : ℝ) ^ (1000 : ℕ) ≤ T := le_trans h0 hT
  have w857782 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) h1
  calc (16 : ℝ) = ((16 : ℝ) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
        rw [← Real.rpow_natCast (16 : ℝ) 1000, ← Real.rpow_mul (by norm_num)]; norm_num
    _ ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    _ ≤ T ^ a := Real.rpow_le_rpow_of_exponent_le w857782 ha

theorem w721220 {Θ T : ℝ} {κ m r : ℕ} (hΘ : 100 ≤ Θ) (hκ : (κ : ℝ) ≤ Θ) (hm : m ≤ r)
    (hr : (r : ℝ) ≤ Θ) (w671688 : Θ ^ 3000 ≤ T) : ((κ * (m + 1) : ℕ) : ℝ) ≤ T ^ (1 / 1000 : ℝ) := by
  have w423507 : 0 ≤ Θ := by linarith
  have w134156 : Θ ^ 3 ≤ T ^ (1 / 1000 : ℝ) := by
    calc Θ ^ 3 = ((Θ ^ 3) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
          rw [← Real.rpow_natCast (Θ ^ 3) 1000, ← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ T ^ (1 / 1000 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by rw [← pow_mul]; exact w671688) (by norm_num)
  have hm' : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hm) hr
  have w336326 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  have h2 : (m : ℝ) + 1 ≤ Θ ^ 2 := by nlinarith
  have h3 : (κ : ℝ) * ((m : ℝ) + 1) ≤ Θ * Θ ^ 2 :=
    mul_le_mul hκ h2 (by positivity) w423507
  have e : Θ * Θ ^ 2 = Θ ^ 3 := by ring
  push_cast
  linarith

theorem v764192 {T k τ S : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hk : k ≤ T ^ (1 / 1000 : ℝ))
    (w551961 : 0 ≤ τ) (hτ : τ ≤ T ^ (-2 : ℝ)) (hS0 : 0 ≤ S) (hST : S ≤ T) :
    T ^ (-((1 / 3 : ℝ) ^ 1)) * √k + 8 * w001460 τ S ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) := by
  have w857782 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have w306891 : 16 ≤ T ^ (1 / 4 : ℝ) := w615567 hT (by norm_num)
  have h2' : 2 ≤ T ^ (5 / 36 : ℝ) := le_trans (by norm_num) (w615567 hT (by norm_num))
  clear hT
  have w404670 : (0 : ℝ) < T := lt_of_lt_of_le one_pos w857782
  have hsk : √k ≤ T ^ (1 / 2000 : ℝ) := by
    calc √k ≤ √(T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt hk
      _ = T ^ (1 / 2000 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul w404670.le]; norm_num
  have ha : T ^ (-((1 / 3 : ℝ) ^ 1)) * √k ≤ T ^ (-(1 / 4 : ℝ)) := by
    calc T ^ (-((1 / 3 : ℝ) ^ 1)) * √k ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) * T ^ (1 / 2000 : ℝ) :=
          mul_le_mul_of_nonneg_left hsk (by positivity)
      _ = T ^ (-((1 / 3 : ℝ) ^ 1) + 1 / 2000) := by rw [Real.rpow_add w404670]
      _ ≤ T ^ (-(1 / 4 : ℝ)) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have h1 : τ ^ ((3 : ℝ) / 4) ≤ T ^ (-(3 : ℝ) / 2) := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (T ^ (-2 : ℝ)) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow w551961 hτ (by norm_num)
      _ = T ^ (-(3 : ℝ) / 2) := by rw [← Real.rpow_mul w404670.le]; norm_num
  have h2 : τ * S ≤ T ^ (-2 : ℝ) * T := mul_le_mul hτ hST hS0 (by positivity)
  have h3 : T ^ (-2 : ℝ) * T = T ^ (-1 : ℝ) := by
    rw [← Real.rpow_add_one w404670.ne']; norm_num
  have h4 : T ^ (-(3 : ℝ) / 2) ≤ T ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have h5 : 3 * τ ^ ((3 : ℝ) / 4) + τ * S ≤ 4 * T ^ (-1 : ℝ) := by linarith
  have w911673 : w001460 τ S ≤ 2 * T ^ (-(1 / 2 : ℝ)) := by
    unfold w001460
    calc √(3 * τ ^ ((3 : ℝ) / 4) + τ * S) ≤ √(4 * T ^ (-1 : ℝ)) := Real.sqrt_le_sqrt h5
      _ = 2 * T ^ (-(1 / 2 : ℝ)) := by
        have w033666 : √(4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
        rw [Real.sqrt_mul (by norm_num), w033666, Real.sqrt_eq_rpow (T ^ (-1 : ℝ)), ← Real.rpow_mul w404670.le]
        norm_num
  have h7 : 16 * T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-(1 / 4 : ℝ)) := by
    have e : T ^ (-(1 / 4 : ℝ)) = T ^ (1 / 4 : ℝ) * T ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add w404670]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right w306891 (by positivity)
  have w376869 : 2 * T ^ (-(1 / 4 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) := by
    have e : T ^ (-((1 / 3 : ℝ) ^ 2)) = T ^ (5 / 36 : ℝ) * T ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_add w404670]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right h2' (by positivity)
  linarith

theorem w811460 {κ m N N₁ : ℕ} [NeZero N] [NeZero N₁] {𝓔 : Finset (w536022 κ m → ℤ)}
    {Q : Fin (m + 1) → ℕ} (x : w799124 𝓔 N) (d : w536022 κ m → ZMod N₁) (b : w231710 (κ := κ) Q)
    (h : ∀ α, (x.2 α).val + N₁ < N) :
    w345773 1 b (w137588 x d) = w961946 (Q := fun α : w536022 κ m => Q α.2) (q := fun _ => N₁) (w345773 1 b x) d := by
  funext α
  have hlt := h α
  have hd : (d α).val < N₁ := ZMod.val_lt _
  have w573381 : (((d α).val : ℕ) : ZMod N).val = (d α).val := ZMod.val_natCast_of_lt (by omega)
  have hsum : (x.2 α + (((d α).val : ℕ) : ZMod N)).val = (x.2 α).val + (d α).val := by
    rw [ZMod.val_add, w573381, Nat.mod_eq_of_lt (by omega)]
  simp only [w345773, w137588, w961946, w877402, hsum]
  push_cast
  ring

theorem w810685 (hH : w416668) : ∃ C c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ),
      w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795 →
    ∀ 𝓔 : Finset (w536022 κ m → ℤ), Function.Injective (w877402 𝓔 N) →
    ∀ w223642 : ℝ, (∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) → Real.log w223642 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, w223642 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : w536022 κ m, w.w514595 sc (Q α.2) (w437361 g i₀ kl w202795 α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → (N : ℝ) ≤ 2 * N₁ * sc.T ^ 10 →
    ∀ (X₀ : w131897 → w799124 𝓔 N) (D : w131897 → (w536022 κ m → ZMod N₁)) (B' : w131897 → w231710 (κ := κ) Q),
      w369767 (fun o => (X₀ o, D o, B' o)) →
      dist ((w889322.v361912 fun α => (J α).tow223076.tow889322).Y (fun o => w345773 1 (B' o) (w137588 (X₀ o) (D o))) ⊞₂ w851296 w.A.tow058570 B')
        ((w889322.v361912 fun α => (J α).tow223076.tow889322).Y
            (fun o => w961946 (Q := fun α : w536022 κ m => Q α.2) (q := fun _ => N₁) (w345773 1 (B' o) (X₀ o)) (D o)) ⊞₂ w851296 w.A.tow058570 B') ≤ w648824.v670591 sc 2 := by
  refine ⟨1, 3000, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl w202795 hS 𝓔 _ w223642 _ _ Q _ _ w869645 J N₁ _ hN₁ _ X₀ D B' hU
  have hT := hE.w350050
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos w857782
  have hc : Fintype.card (w536022 κ m) = κ * (m + 1) := by simp [w536022]
  have hcard : (Fintype.card (w536022 κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [hc]; exact w721220 hS.w076532 hS.w823281 hS.w340158 hS.r_le hS.w241964
  have w846707 : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
  set S : ℝ := ∑ α : w536022 κ m, Real.log (Q α.2) with w677583
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Q α.2)))
  have hST : S ≤ sc.T := by
    have h1 : S ≤ (Fintype.card (w536022 κ m) : ℝ) * (sc.T ^ (1 / 1000 : ℝ) / 2) := by
      calc S ≤ ∑ _α : w536022 κ m, sc.T ^ (1 / 1000 : ℝ) / 2 := Finset.sum_le_sum fun α _ => w869645 α.2
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h2 := mul_le_mul_of_nonneg_right hcard (by positivity : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) / 2)
    have e : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) = sc.T ^ (1 / 500 : ℝ) := by
      rw [← Real.rpow_add w404670]; norm_num
    have w128692 : sc.T ^ (1 / 500 : ℝ) ≤ sc.T := by
      simpa using Real.rpow_le_rpow_of_exponent_le w857782 (show (1 / 500 : ℝ) ≤ 1 by norm_num)
    nlinarith
  set τ : ℝ := (Fintype.card (w536022 κ m) : ℝ) * ((N₁ : ℝ) / N) with w357142
  have w595136 : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have w762077 : (N₁ : ℝ) / N ≤ (sc.T ^ 10)⁻¹ := by
    rw [div_le_iff₀ w595136, inv_mul_eq_div, le_div_iff₀ (pow_pos w404670 10)]
    exact hN₁
  have w551961 : 0 ≤ τ := by positivity
  have hτ2 : τ ≤ sc.T ^ (-2 : ℝ) := by
    have hle : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      simpa using Real.rpow_le_rpow_of_exponent_le w857782 (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    have w089285 : sc.T * (sc.T ^ 10)⁻¹ = (sc.T ^ 9)⁻¹ := by field_simp
    have e2 : sc.T ^ (-2 : ℝ) = (sc.T ^ 2)⁻¹ := by rw [Real.rpow_neg w404670.le, Real.rpow_two]
    calc τ ≤ sc.T ^ (1 / 1000 : ℝ) * (sc.T ^ 10)⁻¹ := mul_le_mul hcard w762077 (by positivity) w846707
      _ ≤ sc.T * (sc.T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = (sc.T ^ 9)⁻¹ := w089285
      _ ≤ (sc.T ^ 2)⁻¹ := inv_anti₀ (pow_pos w404670 2) (pow_le_pow_right₀ w857782 (by norm_num))
      _ = sc.T ^ (-2 : ℝ) := e2.symm
  have hτ1 : τ ≤ 1 := hτ2.trans (Real.rpow_le_one_of_one_le_of_nonpos w857782 (by norm_num))
  have w245098 := w648824.w992261 hT hcard (Q := fun α : w536022 κ m => Q α.2)
    (fun α => by linarith [w869645 α.2]) J (S := S) le_rfl
  have hξ : ∀ α : w536022 κ m, w369767 (fun o => (X₀ o).2 α) := by
    intro α
    have h1 := v477383.w723595 v477383.w668252 _ hU
    have h2 := v477383.w723595 v477383.w650351 _ h1
    have h3 := v477383.w723595
      (v477383.w546029 (Equiv.piSplitAt α fun _ : w536022 κ m => ZMod N)) _ h2
    exact v477383.w723595 v477383.w668252 _ h3
  have w061053 : Function.Injective fun p : w799124 𝓔 N × (w536022 κ m → ZMod N₁) × w231710 (κ := κ) Q =>
      (p.1, p.2.1, w345773 1 p.2.2 (w137588 p.1 p.2.1)) := by
    rintro ⟨x, d, b⟩ ⟨x', d', b'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, h3⟩ := h
    have hb : b = b' := by
      funext α
      simpa [w345773] using congrFun h3 α
    rw [hb]
  have w642015 : Function.Injective fun p : w799124 𝓔 N × (w536022 κ m → ZMod N₁) × w231710 (κ := κ) Q =>
      (p.1, p.2.1, w961946 (Q := fun α : w536022 κ m => Q α.2) (q := fun _ => N₁) (w345773 1 p.2.2 p.1) p.2.1) := by
    rintro ⟨x, d, b⟩ ⟨x', d', b'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, h3⟩ := h
    have hb : b = b' := by
      funext α
      simpa [w961946, w345773] using congrFun h3 α
    rw [hb]
  have w721042 : w369767 (fun o => w345773 1 (B' o) (w137588 (X₀ o) (D o))) := by
    have h1 := v477383.w723595
      (w322240 (Finite.injective_iff_bijective.mp w061053)) _ hU
    have h2 := v477383.w723595 v477383.w650351 _ h1
    exact v477383.w723595 v477383.w650351 _ h2
  have w315701 : w369767 (fun o =>
      w961946 (Q := fun α : w536022 κ m => Q α.2) (q := fun _ => N₁) (w345773 1 (B' o) (X₀ o)) (D o)) := by
    have h1 := v477383.w723595
      (w322240 (Finite.injective_iff_bijective.mp w642015)) _ hU
    have h2 := v477383.w723595 v477383.w650351 _ h1
    exact v477383.w723595 v477383.w650351 _ h2
  have himp : ∀ o, w345773 1 (B' o) (w137588 (X₀ o) (D o)) ≠
      w961946 (Q := fun α : w536022 κ m => Q α.2) (q := fun _ => N₁) (w345773 1 (B' o) (X₀ o)) (D o) →
      ∃ α : w536022 κ m, N ≤ ((X₀ o).2 α).val + N₁ := by
    intro o ho
    by_contra hc
    push_neg at hc
    exact ho (w811460 (X₀ o) (D o) (B' o) hc)
  have hpr : v780494 (fun o => w345773 1 (B' o) (w137588 (X₀ o) (D o)) ≠
      w961946 (Q := fun α : w536022 κ m => Q α.2) (q := fun _ => N₁) (w345773 1 (B' o) (X₀ o)) (D o)) ≤ τ := by
    calc _ ≤ v780494 (fun o => ∃ α : w536022 κ m, N ≤ ((X₀ o).2 α).val + N₁) := w068157 himp
      _ ≤ ∑ α : w536022 κ m, v780494 (fun o => N ≤ ((X₀ o).2 α).val + N₁) := w357639 _
      _ ≤ ∑ _α : w536022 κ m, (N₁ : ℝ) / N := Finset.sum_le_sum fun α _ => w299895 (hξ α)
      _ = τ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hd := w245098 _ _ w721042 w315701 τ w551961 hτ1 hpr
  refine (w933315 _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  exact hd.trans (v764192 hT.1 hcard w551961 hτ2 hS0 hST)

end w920300.Filter.w426691
