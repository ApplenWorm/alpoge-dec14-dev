module

public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769
public import P.M83958
public import P.M00426
public import P.M73062
public import P.M85740
public import P.M05341
public import P.M27595
public import P.M69813
public import P.M67785
public import P.M76403

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w457763

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498

open Classical

set_option maxHeartbeats 800000 in
theorem w382649 (hH : w416668) : ∃ (w269188 : ℕ) (C : ℝ), ∀ ce : ℕ, w269188 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : w178017) (sc : w816080) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ w943200 w801927 em : ℝ),
    v724991 ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ w943200 w801927 em →
    ∀ Y : w682268 w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => w620148 (w476590 r (g α.1) α.2) (1 / 2))
      (fun α => w684653 r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ w943200 w801927 em,
    ∀ ζ₁ : ∀ α : σ₀ × Fin (r + 1), w551197 w sc q₁ ((w929785 r η k₀ α.2).w321324 h η), (∀ α, w648824.w464626 (ζ₁ α)) →
      Le w961946 (w308241 q₁ Y.y) (w889322.v361912 fun α => (ζ₁ α).tow889322)
        ((C * δ₁ + C * em + w648824.v670591 sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨w269188, w351557⟩ := w857529.w055770 hH
  refine ⟨w269188, 10, fun ce hce => ?_⟩
  obtain ⟨c₁, hc₁⟩ := w351557 ce hce
  refine ⟨c₁ + 2500, fun c hc => ?_⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ w943200 w801927 em H Y w789397 w064410
  obtain ⟨hT, hcell⟩ := hc₁ c (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ w943200 w801927 em H
  have w650868 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) H.step.ge
  have w285456 : (100 : ℝ) ≤ Θ := H.step.ge
  have w462571 : Θ ^ 2000 ≤ sc.T := le_trans (pow_le_pow_right₀ w650868 (by omega)) H.step.pow_le
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ w650868) w462571
  have w404670 : (0 : ℝ) ≤ sc.T := by linarith
  have w735590 : (0 : ℝ) < sc.T := by linarith
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have key : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 2 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 w404670 (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact w462571
  have w332945 : Θ ^ 20 ≤ sc.T ^ (1 / 100 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 20 := by positivity
    rw [show (1 / 100 : ℝ) = (100 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 w404670 (by norm_num),
      show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact w462571
  have w671688 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans (by nlinarith) key
  have hσ : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans H.step.names w671688
  have w190203 : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have w775272 : (0 : ℝ) < q₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₁))
  have w181936 : (q₁ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right w775272.le (one_le_pow₀ w857782)) H.w639505
  have w142431 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans H.w221366 w671688
  have w360148 : Real.log q₁ ≤ Θ := le_trans (Real.log_le_log w775272 w181936) H.w221366
  have w465483 : (q₁ : ℝ) ≤ q₁ * sc.T ^ 11 := le_mul_of_one_le_right w775272.le (one_le_pow₀ w857782)
  have w463930 : (q₁ : ℝ) ≤ q * sc.T ^ 11 := le_trans w181936 (le_mul_of_one_le_right (by linarith) (one_le_pow₀ w857782))
  have w420040 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ w857782) H.w370779.w712866
  have w154330 : Real.log sc.T ≤ Θ :=
    le_trans (Real.log_le_log w735590 (le_mul_of_one_le_left w404670 w420040)) H.step.hT
  have hY : (1 : ℝ) ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      have := sc.ω.w654244
      rw [h0, Finset.sum_empty] at this
      norm_num at this
    have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.w899016 P hP
    have w768970 := (sc.w694196 P hP).2
    linarith
  have w271935 : sc.T ^ 20 ≤ (q₁ : ℝ) := by
    have a1 : sc.T ^ 20 ≤ sc.T ^ c := pow_le_pow_right₀ w857782 (by omega)
    have a2 : sc.T ^ c ≤ (h * sc.T) ^ c := pow_le_pow_left₀ w404670 (le_mul_of_one_le_left w404670 w420040) c
    have a3 : (h * sc.T) ^ c ≤ sc.Y ^ sc.n * (h * sc.T) ^ c :=
      le_mul_of_one_le_left (pow_nonneg (mul_nonneg (by linarith) w404670) _) (one_le_pow₀ hY)
    linarith [H.w530112]
  have w690640 : sc.T ≤ (⌈sc.T⌉₊ : ℝ) := Nat.le_ceil _
  have hN2 : (⌈sc.T⌉₊ : ℝ) ≤ 2 * sc.T := by have := Nat.ceil_lt_add_one w404670; linarith
  have w532790 : (0 : ℝ) < (⌈sc.T⌉₊ : ℝ) := by linarith
  have w128625 : 0 < ⌈sc.T⌉₊ ^ 10 := pow_pos (Nat.cast_pos.mp w532790) 10
  have w439030 : (2048 : ℝ) ≤ sc.T := le_trans (by nlinarith) (le_trans (pow_le_pow_right₀ w650868 (by norm_num : 2 ≤ 2000)) w462571)
  have w854262 : ⌈sc.T⌉₊ ^ 10 ≤ q₁ := by
    have : ((⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) ≤ q₁ := by
      push_cast
      calc (⌈sc.T⌉₊ : ℝ) ^ 10 ≤ (2 * sc.T) ^ 10 := pow_le_pow_left₀ w532790.le hN2 10
        _ = 1024 * sc.T ^ 10 := by ring
        _ ≤ sc.T ^ 10 * sc.T ^ 10 := by
          gcongr
          exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) w879478 10)
        _ = sc.T ^ 20 := by ring
        _ ≤ q₁ := w271935
    exact_mod_cast this
  have w651868 : 1 ≤ q₁ / ⌈sc.T⌉₊ ^ 10 := Nat.div_pos w854262 w128625
  haveI : NeZero (q₁ / ⌈sc.T⌉₊ ^ 10) := ⟨by omega⟩
  have w692450 : (1 : ℝ) ≤ ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := by exact_mod_cast w651868
  have w860464 : ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * sc.T ^ 10 ≤ q₁ := by
    have hm : q₁ / ⌈sc.T⌉₊ ^ 10 * ⌈sc.T⌉₊ ^ 10 ≤ q₁ := Nat.div_mul_le_self q₁ _
    calc ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * sc.T ^ 10 ≤ ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * (⌈sc.T⌉₊ : ℝ) ^ 10 := by
          gcongr
      _ = ((q₁ / ⌈sc.T⌉₊ ^ 10 * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ q₁ := by exact_mod_cast hm
  have h2' : (q₁ : ℝ) ≤ ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * sc.T ^ 11 := by
    have hlt := Nat.lt_div_mul_add (a := q₁) w128625
    have hlt' : (q₁ : ℝ) ≤ ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * (⌈sc.T⌉₊ : ℝ) ^ 10 + (⌈sc.T⌉₊ : ℝ) ^ 10 := by
      have := (Nat.cast_le (α := ℝ)).mpr hlt.le
      push_cast at this
      exact this
    have w298972 : (0 : ℝ) ≤ (⌈sc.T⌉₊ : ℝ) ^ 10 := by positivity
    have w300891 : (⌈sc.T⌉₊ : ℝ) ^ 10 ≤ (2 * sc.T) ^ 10 := pow_le_pow_left₀ w532790.le hN2 10
    have w957931 : (0 : ℝ) ≤ sc.T ^ 10 := by positivity
    calc (q₁ : ℝ) ≤ 2 * ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * (⌈sc.T⌉₊ : ℝ) ^ 10 := by nlinarith
      _ ≤ 2 * ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * (2 * sc.T) ^ 10 := by gcongr
      _ = ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * (2048 * sc.T ^ 10) := by ring
      _ ≤ ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * (sc.T * sc.T ^ 10) := by gcongr
      _ = ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * sc.T ^ 11 := by ring
  have w977972 : ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * sc.T ^ 4 ≤ q₁ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 (by norm_num)) (by positivity)) w860464
  have w054927 : Real.log ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) ≤ Θ :=
    le_trans (Real.log_le_log (by linarith) (le_trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ w857782)) w860464))
      w360148
  haveI : NeZero (q * ⌈sc.T⌉₊ ^ 10) := ⟨Nat.mul_ne_zero (NeZero.ne q) w128625.ne'⟩
  have hQ₂ : (q : ℝ) * sc.T ^ 10 ≤ ((q * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := by
    push_cast
    gcongr
  have w797581 : Real.log ((q * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have w587115 : Real.log (⌈sc.T⌉₊ : ℝ) ≤ 1 + Θ := by
      calc Real.log (⌈sc.T⌉₊ : ℝ) ≤ Real.log (2 * sc.T) := Real.log_le_log w532790 hN2
        _ = Real.log 2 + Real.log sc.T := Real.log_mul (by norm_num) (by linarith)
        _ ≤ 1 + Θ := add_le_add (le_trans Real.log_two_lt_d9.le (by norm_num)) w154330
    push_cast
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
    have := H.w221366
    push_cast
    nlinarith
  have w817724 : (q₁ : ℝ) ≤ ((q * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * sc.T ^ 11 := by
    refine le_trans w463930 ?_
    gcongr
    exact_mod_cast Nat.le_mul_of_pos_right q w128625
  set q₁' := q₁ / ⌈sc.T⌉₊ ^ 10 with w490506
  set Q₂ := q * ⌈sc.T⌉₊ ^ 10 with w129966
  have w112801 : ∀ i : ℕ, (w684653 r η k₀ i).v364617 r k₀ ⌈Real.log 2 / η⌉ :=
    fun i => w668840.w647256 r H.w879364 H.w890138 H.w721048 i
  have w994360 : ∀ (i : ℕ) (f : ℝ≥0 → ℝ≥0), f 0 = 0 → Monotone f → f 1 ≤ 1 →
      ∀ (Q : ℕ) [NeZero Q], (q₁ : ℝ) ≤ Q * sc.T ^ 11 → Real.log Q ≤ Θ →
      ∃ ζ : w551197 w sc Q (fun j μ => f ((w684653 r η k₀ i).w321324 h η j μ)), w648824.w464626 ζ := by
    intro i f w029106 hfm hf1 Q _ hQ w497336
    have := (hcell _ (w668840.w615915 (w112801 i) f w029106 hfm fun x hx => le_trans (hfm hx) hf1)).1 Q hQ w497336
    rwa [w668840.w749018 _ f w029106] at this
  have w841407 : ∀ (i : ℕ) (f : ℝ≥0 → ℝ≥0), f 0 = 0 → Monotone f → f 1 ≤ 1 →
      ∀ (Q : ℕ) [NeZero Q], (q₁ : ℝ) ≤ Q * sc.T ^ 11 → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
      Nonempty (w.w514595 sc Q (fun j μ => f ((w684653 r η k₀ i).w321324 h η j μ))) := by
    intro i f w029106 hfm hf1 Q _ hQ w497336
    have := (hcell _ (w668840.w615915 (w112801 i) f w029106 hfm fun x hx => le_trans (hfm hx) hf1)).2 Q hQ w497336
    rwa [w668840.w749018 _ f w029106] at this
  have nn : ∀ {a b : ℝ≥0}, (a : ℝ) ≤ b → a ≤ b := fun h => NNReal.coe_le_coe.mp h
  have w552650 : Monotone fun x : ℝ≥0 => x := monotone_id
  have w636913 : Monotone fun x : ℝ≥0 => 1 / 2 * x := fun a b hab => by dsimp only; gcongr
  have mM : Monotone fun x : ℝ≥0 => min (1 / 2 * x) (1 / 10) := fun a b hab => by dsimp only; gcongr
  have w542968 : Monotone fun x : ℝ≥0 => 1 / 2 * x - 1 / 10 := fun a b hab => by dsimp only; gcongr
  have w815849 : Monotone fun x : ℝ≥0 => 1 / 2 * (1 / 2 * x) := fun a b hab => by dsimp only; gcongr
  have w907265 : Monotone fun x : ℝ≥0 => 1 / 2 * (1 / 2 * x + min (1 / 2 * x) (1 / 10)) :=
    fun a b hab => by dsimp only; gcongr
  have w242798 : Monotone fun x : ℝ≥0 => 1 / 2 * (1 / 2 * x + (1 / 2 * x - 1 / 10)) :=
    fun a b hab => by dsimp only; gcongr
  have w036691 : Monotone fun x : ℝ≥0 => 1 / 2 * (x + 1 / 2 * x) := fun a b hab => by dsimp only; gcongr
  have w958869 : Monotone fun x : ℝ≥0 => 10 * min (1 / 2 * x) (1 / 10) := fun a b hab => by dsimp only; gcongr
  have w599003 : Monotone fun x : ℝ≥0 => 1 / 2 * (min (1 / 2 * x) (1 / 10) + 10 * min (1 / 2 * x) (1 / 10)) :=
    fun a b hab => by dsimp only; gcongr
  have w427540 : (1 / 2 * 1 : ℝ≥0) ≤ 1 := nn (by norm_num)
  have bM : min (1 / 2 * 1 : ℝ≥0) (1 / 10) ≤ 1 := le_trans (min_le_right _ _) (nn (by norm_num))
  have w826752 : (1 / 2 * 1 - 1 / 10 : ℝ≥0) ≤ 1 := le_trans tsub_le_self w427540
  have w034077 : (1 / 2 * (1 / 2 * 1) : ℝ≥0) ≤ 1 := nn (by norm_num)
  have w051587 : (1 / 2 * (1 / 2 * 1 + min (1 / 2 * 1) (1 / 10)) : ℝ≥0) ≤ 1 :=
    le_trans (by gcongr <;> exact min_le_right _ _) (nn (by norm_num : ((1 / 2 * (1 / 2 * 1 + 1 / 10) : ℝ≥0) : ℝ) ≤ 1))
  have w181418 : (1 / 2 * (1 / 2 * 1 + (1 / 2 * 1 - 1 / 10)) : ℝ≥0) ≤ 1 :=
    le_trans (by gcongr <;> exact tsub_le_self) (nn (by norm_num : ((1 / 2 * (1 / 2 * 1 + 1 / 2 * 1) : ℝ≥0) : ℝ) ≤ 1))
  have w637879 : (1 / 2 * (1 + 1 / 2 * 1) : ℝ≥0) ≤ 1 := nn (by norm_num)
  have w635820 : (10 * min (1 / 2 * 1) (1 / 10) : ℝ≥0) ≤ 1 :=
    le_trans (by gcongr <;> exact min_le_right _ _) (nn (by norm_num : ((10 * (1 / 10) : ℝ≥0) : ℝ) ≤ 1))
  have w928256 : (1 / 2 * (min (1 / 2 * 1) (1 / 10) + 10 * min (1 / 2 * 1) (1 / 10)) : ℝ≥0) ≤ 1 :=
    le_trans (by gcongr <;> exact min_le_right _ _)
      (nn (by norm_num : ((1 / 2 * (1 / 10 + 10 * (1 / 10)) : ℝ≥0) : ℝ) ≤ 1))
  choose ζ₁ hζ₁ using fun α : σ₀ × Fin (r + 1) =>
    (w994360 α.2 _ rfl w552650 (le_refl _) q₁ w465483 w360148 :
      ∃ ζ : w551197 w sc q₁ ((w684653 r η k₀ α.2).w321324 h η), w648824.w464626 ζ)
  choose w349479 w536121 using fun α : σ₀ × Fin (r + 1) =>
    (w994360 α.2 _ (by simp) w636913 w427540 q₁ w465483 w360148 :
      ∃ ζ : w551197 w sc q₁ ((1 / 2 : ℝ≥0) • (w684653 r η k₀ α.2).w321324 h η), w648824.w464626 ζ)
  choose w253694 w597569 using fun α : σ₀ × Fin (r + 1) =>
    (w994360 α.2 _ (by simp) w036691 w637879 q₁ w465483 w360148 :
      ∃ ζ : w551197 w sc q₁ ((1 / 2 : ℝ≥0) • ((w684653 r η k₀ α.2).w321324 h η +
        (1 / 2 : ℝ≥0) • (w684653 r η k₀ α.2).w321324 h η)), w648824.w464626 ζ)
  choose w805999 w875972 using fun α : σ₀ × Fin (r + 1) =>
    (w994360 α.2 _ (by simp) mM bM q₁ w465483 w360148 :
      ∃ ζ : w551197 w sc q₁ (fun m μ => min (((1 / 2 : ℝ≥0) • (w684653 r η k₀ α.2).w321324 h η) m μ) (1 / 10 : ℝ≥0)),
        w648824.w464626 ζ)
  choose w535416 w130827 using fun α : σ₀ × Fin (r + 1) =>
    (w994360 α.2 _ (by simp) w542968 w826752 q₁' h2' w054927 :
      ∃ ζ : w551197 w sc q₁' (fun m μ => ((1 / 2 : ℝ≥0) • (w684653 r η k₀ α.2).w321324 h η) m μ - (1 / 10 : ℝ≥0)),
        w648824.w464626 ζ)
  choose w804017 w433188 using fun α : σ₀ × Fin (r + 1) =>
    (w994360 α.2 _ (by simp) w542968 w826752 q₁ w465483 w360148 :
      ∃ ζ : w551197 w sc q₁ (fun m μ => ((1 / 2 : ℝ≥0) • (w684653 r η k₀ α.2).w321324 h η) m μ - (1 / 10 : ℝ≥0)),
        w648824.w464626 ζ)
  choose w497251 w047433 using fun α : σ₀ × Fin (r + 1) =>
    (w994360 α.2 _ (by simp) w815849 w034077 q₁ w465483 w360148 :
      ∃ ζ : w551197 w sc q₁ ((1 / 2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • (w684653 r η k₀ α.2).w321324 h η)), w648824.w464626 ζ)
  choose w698056 w637639 using fun α : σ₀ × Fin (r + 1) =>
    (w994360 α.2 _ (by simp) w907265 w051587 q₁ w465483 w360148 :
      ∃ ζ : w551197 w sc q₁ ((1 / 2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • (w684653 r η k₀ α.2).w321324 h η +
        fun m μ => min (((1 / 2 : ℝ≥0) • (w684653 r η k₀ α.2).w321324 h η) m μ) (1 / 10 : ℝ≥0))), w648824.w464626 ζ)
  choose w296681 w212674 using fun α : σ₀ × Fin (r + 1) =>
    (w994360 α.2 _ (by simp) w242798 w181418 q₁ w465483 w360148 :
      ∃ ζ : w551197 w sc q₁ ((1 / 2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • (w684653 r η k₀ α.2).w321324 h η +
        fun m μ => ((1 / 2 : ℝ≥0) • (w684653 r η k₀ α.2).w321324 h η) m μ - (1 / 10 : ℝ≥0))), w648824.w464626 ζ)
  choose w145625 w115669 using fun α : σ₀ × Fin (r + 1) =>
    (w994360 α.2 _ (by simp) w599003 w928256 q₁ w465483 w360148 :
      ∃ ζ : w551197 w sc q₁ ((1 / 2 : ℝ≥0) •
        ((fun m μ => min (((1 / 2 : ℝ≥0) • (w684653 r η k₀ α.2).w321324 h η) m μ) (1 / 10 : ℝ≥0)) +
          (10 : ℝ≥0) • fun m μ => min (((1 / 2 : ℝ≥0) • (w684653 r η k₀ α.2).w321324 h η) m μ) (1 / 10 : ℝ≥0))),
        w648824.w464626 ζ)
  have w446365 := fun α : σ₀ × Fin (r + 1) =>
    (w841407 α.2 _ rfl w552650 (le_refl _) q w463930 w142431 : Nonempty (w.w514595 sc q ((w684653 r η k₀ α.2).w321324 h η)))
  have w350316 := fun α : σ₀ × Fin (r + 1) =>
    (w841407 α.2 _ (by simp) w636913 w427540 q w463930 w142431 :
      Nonempty (w.w514595 sc q ((1 / 2 : ℝ≥0) • (w684653 r η k₀ α.2).w321324 h η)))
  have w731870 := fun α : σ₀ × Fin (r + 1) =>
    (w841407 α.2 _ (by simp) w036691 w637879 q w463930 w142431 :
      Nonempty (w.w514595 sc q ((1 / 2 : ℝ≥0) • ((w684653 r η k₀ α.2).w321324 h η +
        (1 / 2 : ℝ≥0) • (w684653 r η k₀ α.2).w321324 h η))))
  have w951723 := fun α : σ₀ × Fin (r + 1) =>
    (w841407 α.2 _ (by simp) mM bM q w463930 w142431 :
      Nonempty (w.w514595 sc q (fun m μ => min (((1 / 2 : ℝ≥0) • (w684653 r η k₀ α.2).w321324 h η) m μ) (1 / 10 : ℝ≥0))))
  have w803833 := fun α : σ₀ × Fin (r + 1) =>
    (w841407 α.2 _ (by simp) mM bM Q₂ w817724 w797581 :
      Nonempty (w.w514595 sc Q₂ (fun m μ => min (((1 / 2 : ℝ≥0) • (w684653 r η k₀ α.2).w321324 h η) m μ) (1 / 10 : ℝ≥0))))
  have FS := fun α : σ₀ × Fin (r + 1) =>
    (w841407 α.2 _ (by simp) w542968 w826752 q w463930 w142431 :
      Nonempty (w.w514595 sc q (fun m μ => ((1 / 2 : ℝ≥0) • (w684653 r η k₀ α.2).w321324 h η) m μ - (1 / 10 : ℝ≥0))))
  have w947089 := fun α : σ₀ × Fin (r + 1) =>
    (w841407 α.2 _ (by simp) w815849 w034077 q w463930 w142431 :
      Nonempty (w.w514595 sc q ((1 / 2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • (w684653 r η k₀ α.2).w321324 h η))))
  have w927636 := fun α : σ₀ × Fin (r + 1) =>
    (w841407 α.2 _ (by simp) w907265 w051587 q w463930 w142431 :
      Nonempty (w.w514595 sc q ((1 / 2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • (w684653 r η k₀ α.2).w321324 h η +
        fun m μ => min (((1 / 2 : ℝ≥0) • (w684653 r η k₀ α.2).w321324 h η) m μ) (1 / 10 : ℝ≥0)))))
  have w698876 := fun α : σ₀ × Fin (r + 1) =>
    (w841407 α.2 _ (by simp) w242798 w181418 q w463930 w142431 :
      Nonempty (w.w514595 sc q ((1 / 2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • (w684653 r η k₀ α.2).w321324 h η +
        fun m μ => ((1 / 2 : ℝ≥0) • (w684653 r η k₀ α.2).w321324 h η) m μ - (1 / 10 : ℝ≥0)))))
  have w434710 := fun α : σ₀ × Fin (r + 1) =>
    (w841407 α.2 _ (by simp) w958869 w635820 q w463930 w142431 :
      Nonempty (w.w514595 sc q ((10 : ℝ≥0) •
        fun m μ => min (((1 / 2 : ℝ≥0) • (w684653 r η k₀ α.2).w321324 h η) m μ) (1 / 10 : ℝ≥0))))
  have w717244 := fun α : σ₀ × Fin (r + 1) =>
    (w841407 α.2 _ (by simp) w599003 w928256 q w463930 w142431 :
      Nonempty (w.w514595 sc q ((1 / 2 : ℝ≥0) •
        ((fun m μ => min (((1 / 2 : ℝ≥0) • (w684653 r η k₀ α.2).w321324 h η) m μ) (1 / 10 : ℝ≥0)) +
          (10 : ℝ≥0) • fun m μ => min (((1 / 2 : ℝ≥0) • (w684653 r η k₀ α.2).w321324 h η) m μ) (1 / 10 : ℝ≥0)))))
  have L1 := Y.upper ζ₁ hζ₁
  have w812278 : Le w961946 Y.y (w889322.smul (1 / 2) (w889322.v361912 fun α => (ζ₁ α).tow889322))
      (δ₁ * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) :=
    ⟨L1.1, fun A X w611673 => by simpa only [w668840.w062269] using L1.2 A X w611673⟩
  have N2 := w668840.w249509 (1 / 2) (F := fun α => (ζ₁ α).tow889322) (G := fun α => (w349479 α).tow889322)
    (fun α => w648824.w276882 (1 / 2) (Q := q) H.w639505 w142431 hT (w446365 α).some (w350316 α).some (w731870 α).some (w597569 α)
      (hζ₁ α) (w536121 α))
  have L2 := w958393 w812278 N2
  have w556393 := w648824.w103970 (q' := fun _ => q₁) (q₁ := fun _ => q₁) (q₁' := fun _ => q₁') (1 / 10) Y.y
    (w889322.v361912 fun α => (w349479 α).tow889322) L2 Y.mod hT hσ (fun _ => H.w639505) (fun _ => w860464) (fun _ => w860464)
  have w965683 : (sc.T)⁻¹ ≤ ((1 / 10 : ℝ≥0) : ℝ) := by
    have : (sc.T)⁻¹ ≤ (1 / 10 : ℝ) := by
      rw [inv_le_comm₀ w735590 (by norm_num)]
      norm_num
      linarith
    exact_mod_cast this
  have w663229 : (1 / 10 : ℝ≥0) ≤ 1 := nn (by norm_num)
  have w677466 := w648824.w453285 (q := fun _ : σ₀ × Fin (r + 1) => q₁) (q' := fun _ => q₁') (Q := fun _ => q)
    (a := fun α => (1 / 2 : ℝ≥0) • (w684653 r η k₀ α.2).w321324 h η) (θ := 1 / 10) w965683 w663229 hT hσ
    w349479 w805999 w535416 w804017 w536121 w875972 w130827 w433188 w497251 w698056 w296681 w047433 w637639 w212674 (fun _ => w977972) (fun _ => H.w639505)
    (fun _ => w142431) (fun α => ⟨w350316 α, w951723 α, FS α⟩) (fun α => ⟨w947089 α, w927636 α, w698876 α⟩) (fun _ => Q₂)
    (fun _ => hQ₂) (fun _ => w797581) w803833
  have w129794 := w958393 w556393 w677466
  have w311857 := w196144 w129794 10
  have w596958 : ∀ α : σ₀ × Fin (r + 1), (w929785 r η k₀ α.2).w321324 h η =
      (10 : ℝ≥0) • fun m μ => min (((1 / 2 : ℝ≥0) • (w684653 r η k₀ α.2).w321324 h η) m μ) (1 / 10 : ℝ≥0) := by
    intro α
    rw [w443919 r H.w879364 η k₀ α.2]
    exact w668840.w749018 _ (fun x => 10 * min (1 / 2 * x) (1 / 10)) (by simp) h η
  have w891153 := w668840.w249509 (10 : ℝ≥0) (F := fun α => (w805999 α).tow889322)
    (G := fun α => (w668840.w596198 (w596958 α) (w789397 α)).tow889322)
    (fun α => w648824.w276882 10 (Q := q) H.w639505 w142431 hT (w951723 α).some (w434710 α).some (w717244 α).some (w115669 α) (w875972 α)
      (w668840.w793199 (w596958 α) (w064410 α)))
  have w438664 := w958393 w311857 w891153
  have hpi : (w889322.v361912 fun α => (w668840.w596198 (w596958 α) (w789397 α)).tow889322) = w889322.v361912 fun α => (w789397 α).tow889322 :=
    congrArg w889322.v361912 (funext fun α => w668840.w578773 (w596958 α) (w789397 α))
  rw [hpi] at w438664
  refine w879698 w438664 ?_
  haveI : Nonempty (σ₀ × Fin (r + 1)) := by
    haveI := H.nonempty
    infer_instance
  have hs : (1 : ℝ) ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos)
  have w089465 : 0 ≤ w648824.v670591 sc 2 := Real.rpow_nonneg w404670 _
  have w878930 : 0 ≤ w648824.v670591 sc 3 := Real.rpow_nonneg w404670 _
  have w474802 : w648824.v670591 sc 2 ≤ w648824.v670591 sc 3 := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w850987 : (1000 : ℝ) ≤ sc.T ^ ((1 : ℝ) / 27 - (1 / 3) ^ 9) := by
    have a1 : Θ ^ 2 ≤ Θ ^ 20 := pow_le_pow_right₀ w650868 (by norm_num)
    have a2 : (1000 : ℝ) ≤ Θ ^ 20 := by nlinarith
    exact le_trans a2 (le_trans w332945 (Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)))
  have w032394 : 1000 * w648824.v670591 sc 3 ≤ w648824.v670591 sc 9 := by
    unfold w648824.v670591
    have hsplit : sc.T ^ (-((1 / 3 : ℝ) ^ 9)) = sc.T ^ (-((1 / 3 : ℝ) ^ 3)) * sc.T ^ ((1 : ℝ) / 27 - (1 / 3) ^ 9) := by
      rw [← Real.rpow_add w735590]
      norm_num
    rw [hsplit, mul_comm (1000 : ℝ)]
    exact mul_le_mul_of_nonneg_left w850987 (Real.rpow_nonneg w404670 _)
  have w561511 : 0 ≤ w943200 := by rw [H.w127782]; exact Real.rpow_nonneg w404670 _
  have w060330 : w943200 ≤ sc.T ^ 2 := by
    rw [H.w127782]
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
      _ ≤ sc.T ^ 2 := le_self_pow₀ w857782 (by norm_num)
  have w336326 : w001460 ((sc.T ^ 9)⁻¹) w943200 ≤ 2 * (sc.T ^ 2)⁻¹ :=
    w712366.w332184 w879478 (by positivity) le_rfl w561511 w060330
  have w893652 : 0 ≤ w001460 ((sc.T ^ 9)⁻¹) w943200 := Real.sqrt_nonneg _
  have w609081 : w801927 ≤ sc.T := by
    refine le_trans H.w255998 ?_
    calc sc.T ^ (1 / 100 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have w637183 : sc.T⁻¹ ≤ w648824.v670591 sc 3 := by
    unfold w648824.v670591
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have hκ : w801927 * w001460 ((sc.T ^ 9)⁻¹) w943200 ≤ 2 * w648824.v670591 sc 3 := by
    calc w801927 * w001460 ((sc.T ^ 9)⁻¹) w943200 ≤ sc.T * (2 * (sc.T ^ 2)⁻¹) := mul_le_mul w609081 w336326 w893652 w404670
      _ = 2 * sc.T⁻¹ := by field_simp
      _ ≤ 2 * w648824.v670591 sc 3 := by linarith
  rw [w668840.w347968 (by positivity), w668840.w347968 (by positivity)]
  set s := Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))
  have f1 : em ≤ em * s := le_mul_of_one_le_right H.w828084 hs
  have f2 : w648824.v670591 sc 3 ≤ w648824.v670591 sc 3 * s := le_mul_of_one_le_right w878930 hs
  have w207706 : w648824.v670591 sc 2 * s ≤ w648824.v670591 sc 3 * s := mul_le_mul_of_nonneg_right w474802 (by linarith)
  have w816711 : 1000 * w648824.v670591 sc 3 * s ≤ w648824.v670591 sc 9 * s := mul_le_mul_of_nonneg_right w032394 (by linarith)
  have w337210 : 0 ≤ δ₁ * s := mul_nonneg H.w983140 (by linarith)
  push_cast
  nlinarith
end w920300.v599355.w457763
