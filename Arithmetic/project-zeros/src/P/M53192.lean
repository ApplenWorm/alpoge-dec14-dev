module
public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769
public import P.M87616
public import P.M49591
public import P.M84537
public import P.M99748
public import P.M36701
public import P.M20950
public import P.M52460
public import P.M23067
public import P.M00916
public import P.M67785

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w148757

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498

open Classical

namespace w353406

theorem w832101 {w : w178017} {sc : w816080} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {q q₁ : ℕ} [NeZero q]
    [NeZero q₁] {a b : σ → w189047} {θ c : ℝ≥0} {D R o ν e lo U δ δ₁ w943200 w801927 em : ℝ}
    (S : w682268 w sc h η σ q q₁ a b θ c D R o ν e lo U δ δ₁ w943200 w801927 em) {D' R' o' ν' e' U' δ' w584004 w956804 em' : ℝ}
    (hD : D ≤ D') (hR : R ≤ R') (ho : o ≤ o') (hν : ν ≤ ν') (he : e ≤ e') (hU : U' ≤ U) (hδ : δ ≤ δ')
    (hδ₁ : δ₁ ≤ w584004) (hΛ : w801927 ≤ w956804) (hem : em ≤ em') :
    Nonempty (w682268 w sc h η σ q q₁ a b θ c D' R' o' ν' e' lo U' δ' w584004 w943200 w956804 em') := by
  obtain ⟨ζ, hG, hN⟩ := S.w305471
  exact ⟨{ y := S.y
           rat := w920300.v477383.w975957 S.rat hR hD ho
           w847700 := S.w847700.trans hν
           w305471 := ⟨ζ, hG, fun X hX => (hN X hX).trans (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _))⟩
           abv := w920300.w502244.w004620 hU hδ S.abv
           upper := fun ζ₁ hζ₁ => w920300.v477383.w879698 (S.upper ζ₁ hζ₁)
             (mul_le_mul_of_nonneg_right hδ₁ (Real.sqrt_nonneg _))
           mod := w920300.v477383.w132258 S.mod hΛ hem }⟩

theorem w810841 (sc : w816080) : 1 ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra w713276
    rw [Finset.not_nonempty_iff_eq_empty] at w713276
    have h1 := sc.ω.w654244
    rw [w713276, Finset.sum_empty] at h1
    norm_num at h1
  have h7 := sc.ω.w899016 P hP
  have h1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (by omega : 1 ≤ (P : ℕ))
  exact h1.trans (sc.w694196 P hP).2

theorem w954683 {sc : w816080} {Θ : ℝ} {c : ℕ} (hΘ : 1 ≤ Θ) (hc : 39366 ≤ c) (hT : Θ ^ c ≤ sc.T) :
    w648824.v670591 sc 9 * Θ ^ 2 ≤ 1 := by
  have w404670 : 0 < sc.T := by linarith [sc.w487912]
  have h1 : Θ ^ 2 ≤ sc.T ^ ((1 / 3 : ℝ) ^ 9) := by
    have w462571 : (Θ ^ 2) ^ (19683 : ℕ) ≤ sc.T := by
      rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ hΘ (by omega)) hT
    have h2 := Real.rpow_le_rpow (by positivity) w462571 (by positivity : (0 : ℝ) ≤ ((19683 : ℕ) : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (by positivity) (by norm_num)] at h2
    convert h2 using 2; norm_num
  unfold w648824.v670591
  rw [Real.rpow_neg w404670.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos w404670 _)]
  linarith

theorem w350792 (sc : w816080) : 2 * sc.T ^ (-(9 / 10 : ℝ)) ≤ sc.T ^ (-(6 / 10 : ℝ)) := by
  have w404670 : 0 < sc.T := by linarith [sc.w487912]
  have e : sc.T ^ (-(6 / 10 : ℝ)) = sc.T ^ ((3 : ℝ) / 10) * sc.T ^ (-(9 / 10 : ℝ)) := by
    rw [← Real.rpow_add w404670]; norm_num
  have hy0 : 0 ≤ sc.T ^ ((3 : ℝ) / 10) := Real.rpow_nonneg w404670.le _
  have w754179 : (sc.T ^ ((3 : ℝ) / 10)) ^ (10 : ℕ) = sc.T ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast (sc.T ^ ((3 : ℝ) / 10)) 10, ← Real.rpow_mul w404670.le,
      show (3 : ℝ) / 10 * ((10 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h2 : 2 ≤ sc.T ^ ((3 : ℝ) / 10) := by
    rcases lt_or_ge (sc.T ^ ((3 : ℝ) / 10)) 2 with hlt | w112245
    · have h := pow_lt_pow_left₀ hlt hy0 (by norm_num : (10 : ℕ) ≠ 0)
      rw [w754179] at h
      have w828013 : (100 : ℝ) ^ 3 ≤ sc.T ^ 3 := pow_le_pow_left₀ (by norm_num) sc.w487912 3
      norm_num at h w828013
      linarith
    · exact w112245
  rw [e]
  have w004267 : 0 ≤ sc.T ^ (-(9 / 10 : ℝ)) := Real.rpow_nonneg w404670.le _
  nlinarith

theorem w710094 {Θ y z : ℝ} {k : ℕ} (hΘ : 1 ≤ Θ) (h : y * k ≤ z) : (Θ ^ y) ^ k ≤ Θ ^ z := by
  rw [← Real.rpow_mul_natCast (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hΘ h

theorem w928074 {Θ a C : ℝ} (hΘ : 100 ≤ Θ) (ha : 0 ≤ a) (hC : a + 1 ≤ C) : Θ ^ a + 20 ≤ Θ ^ C := by
  have w423507 : 0 < Θ := by linarith
  have h1 : 1 ≤ Θ ^ a := Real.one_le_rpow (by linarith) ha
  have h2 : Θ ^ (a + 1) ≤ Θ ^ C := Real.rpow_le_rpow_of_exponent_le (by linarith) hC
  rw [Real.rpow_add_one w423507.ne'] at h2
  nlinarith

theorem w343552 {Θ C₅ : ℝ} (hΘ : 100 ≤ Θ) (w400955 : 1 ≤ C₅) :
    Θ ≤ Θ ^ (C₅ + 1) ∧ ∀ R : ℝ, R ≤ Θ → R + Θ ^ C₅ ≤ Θ ^ (C₅ + 1) := by
  have w423507 : 0 < Θ := by linarith
  have w650868 : 1 ≤ Θ := by linarith
  have h1 : Θ ≤ Θ ^ C₅ := by simpa using Real.rpow_le_rpow_of_exponent_le w650868 w400955
  have e : Θ ^ (C₅ + 1) = Θ ^ C₅ * Θ := Real.rpow_add_one w423507.ne' C₅
  refine ⟨?_, fun R hR => ?_⟩
  · rw [e]; nlinarith
  · rw [e]; nlinarith

theorem w086554 {a : w189047} {η : ℝ} {m : ℕ} (ha : a.v364617 m 0 (w355499 η)) (hη : 0 < η) (w799847 : η ≤ 1 / 10000) :
    w189047.wt (w620148 a (1 / 2)) η m 0 (w355499 η) ≤ 2 * m := by
  have w547309 : 0 ≤ w355499 η := by
    unfold w355499; exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
  have h1 := w765526 (w620148 a (1 / 2)) (fun j k => tsub_le_self.trans (ha.2.1 j k)) hη.le m w547309
  have w354342 : Real.exp ((w355499 η : ℝ) * η) ≤ 2 := by
    have hc := Int.ceil_lt_add_one (Real.log 1.8 / η)
    have w500062 : (w355499 η : ℝ) * η ≤ Real.log 1.8 + η := by
      have h2 := mul_le_mul_of_nonneg_right hc.le hη.le
      rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at h2
      unfold w355499; exact h2
    have w463900 : η ≤ Real.log (10 / 9) := by
      have h3 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 10 / 9 by norm_num)
      norm_num at h3
      linarith
    calc Real.exp ((w355499 η : ℝ) * η) ≤ Real.exp (Real.log 1.8 + Real.log (10 / 9)) :=
          Real.exp_le_exp.2 (by linarith)
      _ = 2 := by rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]; norm_num
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  calc w189047.wt (w620148 a (1 / 2)) η m 0 (w355499 η) ≤ m * (Real.exp ((w355499 η : ℝ) * η) - 1) := h1
    _ ≤ m * (2 - 1) := mul_le_mul_of_nonneg_left (by linarith) hm0
    _ ≤ 2 * m := by linarith

end w353406

open w353406

set_option maxHeartbeats 800000 in
theorem w211609 (hH : w416668) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : w178017) (sc : w816080) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (N' eq e₁ e₁' eq₂ e₃ : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ w801927 em X : ℝ),
    w665743.w864537 ce c B x sc h → 1 ≤ x → v274379 c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) →
    c * Real.log (h * sc.T) ≤ sc.n / 100 → c * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) / 20 →
    1 ≤ r → (m : ℝ) ≤ sc.n → (r : ℝ) ≤ sc.n → w211475 η m g → Nonempty σ₀ →
    k₀ ≤ 0 → Real.exp (-(k₀ * η)) ≤ Θ →
    Θ ^ (25 * C) ≤ N' → (N' : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) →
    (2 : ℝ) ^ e₁ * sc.T ^ 10 ≤ 2 ^ eq → (2 : ℝ) ^ eq₂ * sc.T ^ 10 ≤ 2 ^ eq →
    (2 : ℝ) ^ e₁' * sc.T ^ 10 ≤ 2 ^ e₁ → (2 : ℝ) ^ e₁' * sc.T ^ 10 ≤ 2 ^ eq₂ →
    (2 : ℝ) ^ e₃ * sc.T ^ 10 ≤ 2 ^ e₁' → sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ e₃ →
    eq ≤ eq₂ + sc.n → eq * Real.log 2 ≤ Θ → η ≤ (eq * Real.log 2) ^ (-3 : ℝ) →
    1 ≤ R → R ≤ Θ → 0 ≤ D → N' * (D + sc.T ^ c) ≤ h * sc.T / 2 → 0 ≤ X →
    D ≤ h * (∑ α : σ₀ × Fin (r + 1), w189047.wt (w476590 r (g α.1) α.2) η m 0 (w355499 η)) * (eq * Real.log 2) +
      h * Fintype.card (σ₀ × Fin (r + 1)) * X →
    0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) / 2 → 0 ≤ e → e ≤ 1 / 4 → e * sc.n * (eq * Real.log 2) ^ 2 ≤ sc.n ^ 2 →
    0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 5 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    0 ≤ δ₁ → 0 ≤ em → 0 ≤ w801927 → w801927 + 20 ≤ sc.T ^ (1 / 100 : ℝ) →
    w682268 w sc h η (σ₀ × Fin (r + 1)) (2 ^ eq) (2 ^ e₁) (fun α => w476590 r (g α.1) α.2)
      (fun α => w684653 r η k₀ α.2) (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁
      (sc.T ^ (1 / 1000 : ℝ)) w801927 em →
    Nonempty (w682268 w sc h η ((σ₀ × Fin N') × Fin (r + 1)) (2 ^ eq₂) (2 ^ e₃)
      (fun α => w620148 (w476590 r (g α.1.1) α.2) (1 / 2)) (fun α => w684653 r η k₀ α.2) 0 (1 / 2)
      (h * (∑ α : (σ₀ × Fin N') × Fin (r + 1), w189047.wt (w620148 (w476590 r (g α.1.1) α.2) (1 / 2)) η m 0
          (w355499 η)) * (eq₂ * Real.log 2) +
        C * h * Fintype.card ((σ₀ × Fin N') × Fin (r + 1)) * (X + sc.n ^ 2))
      (Θ ^ C * N') (Real.sqrt N' * (o + 2 * sc.T ^ (-(9 / 10 : ℝ))))
      (C * Real.sqrt ((m + 1) * Fintype.card ((σ₀ × Fin N') × Fin (r + 1))))
      (C * (e + w648824.v670591 sc 9)) (3 * sc.n * Real.log sc.Y) (U - eq * Real.log 2 - c * Real.log sc.T)
      (C * (δ + w648824.v670591 sc 9)) (C * (δ₁ + em + w648824.v670591 sc 9)) (sc.T ^ (1 / 1000 : ℝ))
      (C * N' * (w801927 + Θ ^ C)) (C * N' * em)) := by
  obtain ⟨w071796, C₅, w400955, h₅⟩ := w062526 hH
  obtain ⟨w217276, C₆, w664067, h₆⟩ := w904067 hH
  refine ⟨max w071796 w217276, fun ce hce => ?_⟩
  obtain ⟨w319233, w000582⟩ := h₅ ce (le_of_max_le_left hce)
  obtain ⟨c₆, w183367⟩ := h₆ ce (le_of_max_le_right hce)
  refine ⟨(C₅ + 1) * C₆ + 4 * C₆ + C₅ + 6, by nlinarith [mul_nonneg (show (0 : ℝ) ≤ C₅ + 1 by linarith) (show (0 : ℝ) ≤ C₆ by linarith)], fun C hC => ?_⟩
  refine ⟨w319233 + c₆ + (⌈C₅⌉₊ + 1) * c₆ + 39367, fun c hc => ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g N' eq e₁ e₁' eq₂ e₃ k₀ D R o ν e U δ δ₁ w801927 em X hS hx hSt w555781 w154330 hr1
    hmn hrn w578199 w713276 hk₀ w354342 w445833 w769186 w094685 w423175 hq3 hq4 w055263 w029467 heq w192173 hη hR1 w199998 hD0 w393929 hX w348618 w116903 ho he0 he
    w841737 w522544 w721042 w315701 w189869 w304012 w437587 hΛ hUp
  haveI := w713276
  have hΘ : (100 : ℝ) ≤ Θ := hSt.ge
  have w650868 : (1 : ℝ) ≤ Θ := by linarith only [hΘ]
  have w423507 : (0 : ℝ) < Θ := by linarith only [hΘ]
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith only [sc.w487912]
  have w404670 : (0 : ℝ) < sc.T := by linarith only [w857782]
  have w671688 : Θ ^ c ≤ sc.T := hSt.pow_le
  have w420040 : (1 : ℝ) ≤ h := (one_le_pow₀ w857782).trans hS.w712866
  have w646872 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le w420040 w857782
  have hY : (1 : ℝ) ≤ sc.Y := w810841 sc
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.w098468
  have w117014 : 0 < η := hSt.w910063
  have w799847 : η ≤ 1 / 10000 := hSt.w536597
  have w377287 : w319233 ≤ c := by omega
  have w833170 : c₆ ≤ c := by omega
  have w136803 : sc.T ^ w319233 ≤ sc.T ^ c := pow_le_pow_right₀ w857782 w377287
  have w565757 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w313564 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg w646872
  have w491196 : (C₅ + 1) * C₆ + 4 * C₆ + C₅ + 6 ≤ C := hC
  have w694335 : 0 ≤ (C₅ + 1) * C₆ := mul_nonneg (by linarith only [w400955]) (by linarith only [w664067])
  have hN1 : (1 : ℝ) ≤ N' := le_trans (Real.one_le_rpow w650868 (by linarith only [w491196, w694335, w664067, w400955])) w445833
  have w595136 : (0 : ℝ) ≤ N' := by linarith only [hN1]
  have w816520 : 0 ≤ sc.T ^ c := pow_nonneg w404670.le c
  have w006406 : D ≤ h * sc.T := by
    have h1 : (N' : ℝ) * D ≤ N' * (D + sc.T ^ c) := mul_le_mul_of_nonneg_left (by linarith only [w816520]) w595136
    linarith only [le_mul_of_one_le_left hD0 hN1, h1, w393929, w646872]
  have w455060 : ∀ α : σ₀ × Fin (r + 1), (w476590 r (g α.1) α.2).v364617 m 0 (w355499 η) := fun α =>
    w717778 hr1 (fun k => w578199.1 α.1 k) (fun k hk => w309892 w117014 w578199 α.1 k hk) α.2
  have w255763 : ∀ α : σ₀ × Fin (r + 1), (w684653 r η k₀ α.2).v364617 r k₀ ⌈Real.log 2 / η⌉ := fun α =>
    w647256 w117014 hr1 hk₀ α.2
  have w957931 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ w857782
  have h31 : (2 : ℝ) ^ e₃ ≤ 2 ^ e₁' := le_trans (le_mul_of_one_le_right (by positivity) w957931) w055263
  have w331191 : (2 : ℝ) ^ e₁' ≤ 2 ^ eq₂ := le_trans (le_mul_of_one_le_right (by positivity) w957931) hq4
  have w597482 : (0 : ℝ) ≤ sc.Y := by linarith only [hY]
  have w776505 : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c₆ ≤ (2 : ℝ) ^ e₃ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w646872 w833170) (pow_nonneg w597482 _)) w029467
  have w384043 : sc.Y ^ sc.n * (h * sc.T) ^ w319233 ≤ (2 : ℝ) ^ e₃ :=
    le_trans (mul_le_mul (pow_le_pow_right₀ hY (by omega)) (pow_le_pow_right₀ w646872 w377287) (pow_nonneg (by linarith only [w646872]) _)
      (pow_nonneg w597482 _)) w029467
  have w683786 : w648824.v670591 sc 9 * Θ ^ 2 ≤ 1 := w954683 w650868 (by omega) w671688
  have w279393 : 0 ≤ w648824.v670591 sc 9 := Real.rpow_nonneg w404670.le _
  have w155282 : (4 : ℝ) ≤ Θ ^ 2 := by nlinarith only [hΘ]
  have w667134 : w648824.v670591 sc 9 ≤ 1 / 4 := by nlinarith only [w683786, w155282, w279393]
  have w102513 := w350792 sc
  have w222506 : 0 ≤ sc.T ^ (-(9 / 10 : ℝ)) := Real.rpow_nonneg w404670.le _
  have w973029 : 0 ≤ sc.T ^ (-(6 / 10 : ℝ)) := Real.rpow_nonneg w404670.le _
  have w616975 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg w404670.le _
  have w261855 : (w319233 : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast w377287) w565757
  have w672286 : 0 ≤ (w319233 : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) w565757
  obtain ⟨w304867, w804568⟩ := w343552 hΘ w400955
  have hcR : (C₅ + 1) * (c₆ : ℝ) ≤ (c : ℝ) := by
    have h1 : (⌈C₅⌉₊ + 1) * c₆ ≤ c := by omega
    have h2 : ((⌈C₅⌉₊ : ℝ) + 1) * c₆ ≤ c := by exact_mod_cast h1
    have h3 : C₅ ≤ (⌈C₅⌉₊ : ℝ) := Nat.le_ceil C₅
    nlinarith only [h2, h3, (Nat.cast_nonneg c₆ : (0 : ℝ) ≤ c₆)]
  have w722218 : (Θ ^ (C₅ + 1)) ^ c₆ ≤ sc.T :=
    ((w710094 w650868 hcR).trans_eq (Real.rpow_natCast Θ c)).trans w671688
  have w161466 : (Θ ^ (C₅ + 1)) ^ 25 ≤ (N' : ℝ) :=
    (w710094 w650868 (show (C₅ + 1) * ((25 : ℕ) : ℝ) ≤ 25 * C by push_cast; linarith only [w491196, w694335, w664067, w400955])).trans w445833
  have w550341 : (Θ ^ (C₅ + 1)) ^ C₆ + 20 ≤ Θ ^ C := by
    rw [← Real.rpow_mul w423507.le]; exact w928074 hΘ w694335 (by linarith only [w491196, w664067, w400955])
  have w933414 : v274379 w319233 Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) :=
    ⟨hSt.ge, (pow_le_pow_right₀ w650868 w377287).trans hSt.pow_le, hSt.names, hSt.eta, hSt.w370372, hSt.hT, hSt.w910063,
      hSt.w536597, hSt.w917391⟩
  have w733628 : v274379 c₆ (Θ ^ (C₅ + 1)) sc h η (Fintype.card (σ₀ × Fin (r + 1))) :=
    ⟨by linarith only [hΘ, w304867], w722218, hSt.names.trans w304867, hSt.eta.trans w304867, hSt.w370372.trans w304867, hSt.hT.trans w304867,
      hSt.w910063, hSt.w536597, hSt.w917391⟩
  obtain ⟨w672972⟩ := w000582 Θ B x w sc h η (σ₀ × Fin (r + 1)) (2 ^ eq) (2 ^ e₁) (2 ^ e₁') (2 ^ eq₂) (2 ^ e₃)
    (fun α => w476590 r (g α.1) α.2) (fun α => w684653 r η k₀ α.2) m r k₀ D R o ν e U δ δ₁
    (sc.T ^ (1 / 1000 : ℝ)) w801927 em (w920300.v468098.v426013.w924820 hx w377287 hS) w933414 hmn hrn w455060 w255763 hk₀ w354342
    (by exact_mod_cast w094685) (by exact_mod_cast w423175) (by exact_mod_cast hq3) (by exact_mod_cast hq4)
    (by exact_mod_cast w055263) (by exact_mod_cast w384043) (by push_cast; rw [Real.log_pow]; exact w192173) hR1 w199998
    inferInstance hD0 w006406 rfl w116903 (by linarith only [ho, w973029]) w522544 (by linarith only [w721042, w616975]) w315701 w189869 w304012
    w437587 he0 (by linarith only [he]) (by linarith only [hΛ]) hUp
  have w936255 : (N' : ℝ) * (D + sc.T ^ w319233) ≤ h * sc.T / 2 :=
    (mul_le_mul_of_nonneg_left (by linarith only [w136803]) w595136).trans w393929
  have w424907 : (c₆ : ℝ) * Real.log (h * sc.T) ≤ sc.n := by
    have h1 : (c₆ : ℝ) * Real.log (h * sc.T) ≤ c * Real.log (h * sc.T) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast w833170) w313564
    linarith only [h1, w555781, hn1]
  have w292718 : 0 ≤ D + sc.T ^ w319233 := add_nonneg hD0 (pow_nonneg w404670.le _)
  have w673097 : D + sc.T ^ w319233 ≤ h * sc.T := by
    linarith only [le_mul_of_one_le_left w292718 hN1, w936255, w646872]
  obtain ⟨w736679⟩ := w183367 (Θ ^ (C₅ + 1)) B x w sc h η sc.n m r σ₀ N' eq eq₂ (2 ^ e₃) k₀
    (fun α => w476590 r (g α.1) α.2) (fun α => w684653 r η k₀ α.2) (D + sc.T ^ w319233) (R + Θ ^ C₅)
    (o + sc.T ^ (-(9 / 10 : ℝ))) (C₅ * Real.sqrt ((m + 1) * Fintype.card (σ₀ × Fin (r + 1))))
    (e + w648824.v670591 sc 9) (U - w319233 * Real.log sc.T) (δ + w648824.v670591 sc 9) (C₅ * δ₁ + C₅ * em + w648824.v670591 sc 9)
    (sc.T ^ (1 / 1000 : ℝ)) (w801927 + 20) em (w920300.v468098.v426013.w924820 hx w833170 hS) rfl w733628 w161466 w769186 w936255 hmn
    w117014 w799847 w455060 w255763 hk₀ w424907 (w776505.trans (h31.trans w331191)) hη (w354342.trans w304867) w423175
    (by exact_mod_cast w055263.trans w331191) (by exact_mod_cast w776505) (w192173.trans w304867)
    (by linarith only [hR1, Real.rpow_nonneg w423507.le C₅]) (w804568 R w199998) w713276 hrn rfl w292718 w673097
    (by linarith only [he0, w279393]) (by linarith only [he, w667134]) (by linarith only [w116903, w222506])
    (by linarith only [ho, w102513]) (by linarith only [w522544, w279393]) (by linarith only [w721042, w261855, w154330, w616975])
    (by linarith only [w315701, w672286])
    (add_nonneg (add_nonneg (mul_nonneg (by linarith only [w400955]) w189869) (mul_nonneg (by linarith only [w400955]) w304012)) w279393)
    w304012 (by linarith only [w437587]) hΛ w672972
  have hsq : (1 : ℝ) ≤ Real.sqrt N' := Real.one_le_sqrt.mpr hN1
  have w203211 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  have w496136 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have w262360 : 0 ≤ (eq : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) w496136
  have hL : (eq : ℝ) * Real.log 2 ≤ eq₂ * Real.log 2 + sc.n := by
    have h1 : (eq : ℝ) ≤ eq₂ + sc.n := by exact_mod_cast heq
    have h2 : (sc.n : ℝ) * Real.log 2 ≤ sc.n := mul_le_of_le_one_right (by linarith only [hn1]) w203211
    nlinarith only [h1, h2, w496136]
  have w277446 : w648824.v670591 sc 9 * sc.n * ((eq : ℝ) * Real.log 2) ^ 2 ≤ (sc.n : ℝ) ^ 2 := by
    have w638520 : ((eq : ℝ) * Real.log 2) ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ w262360 w192173 2
    calc w648824.v670591 sc 9 * sc.n * ((eq : ℝ) * Real.log 2) ^ 2 ≤ w648824.v670591 sc 9 * sc.n * Θ ^ 2 :=
          mul_le_mul_of_nonneg_left w638520 (mul_nonneg w279393 (by linarith only [hn1]))
      _ = sc.n * (w648824.v670591 sc 9 * Θ ^ 2) := by ring
      _ ≤ sc.n * 1 := mul_le_mul_of_nonneg_left w683786 (by linarith only [hn1])
      _ ≤ (sc.n : ℝ) ^ 2 := by nlinarith only [hn1]
  have hX2 : 0 ≤ X + (sc.n : ℝ) ^ 2 := add_nonneg hX (sq_nonneg _)
  refine w832101 w736679 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine le_trans (w920300.v599355.w564121.v050269 (σ₀ := σ₀) (r := r) (N' := N')
      (fun α => w189047.wt (w620148 (w476590 r (g α.1) α.2) (1 / 2)) η m 0 (w355499 η))
      (fun α => w189047.wt (w134067 (w476590 r (g α.1) α.2) (1 / 2)) η m 0 (w355499 η))
      (fun α => w189047.wt (w476590 r (g α.1) α.2) η m 0 (w355499 η)) (by linarith only [w420040]) hN1 hX hL hn1 hmn he0 w841737
      w279393 w277446 (w136803.trans hS.w712866) (by linarith only [w664067]) w348618 (fun α => w245972 _ _ _ _ _ _)
      (fun α => ⟨w716387 _ w117014.le _ _ _, w086554 (w455060 α) w117014 w799847⟩)) ?_
    have h1 : (4 * C₆ + 4) * h * (Fintype.card ((σ₀ × Fin N') × Fin (r + 1)) : ℝ) * (X + (sc.n : ℝ) ^ 2) ≤
        C * h * (Fintype.card ((σ₀ × Fin N') × Fin (r + 1)) : ℝ) * (X + (sc.n : ℝ) ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ hX2
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_right (by linarith only [w491196, w694335, w400955, w664067]) (by linarith only [w420040])
    linarith only [h1]
  · exact mul_le_mul_of_nonneg_right (by linarith only [w550341]) w595136
  · nlinarith only [mul_le_mul_of_nonneg_right hsq w222506]
  · exact mul_le_mul_of_nonneg_right (by linarith only [w491196, w694335, w400955, w664067]) (Real.sqrt_nonneg _)
  · have h1 := mul_le_mul_of_nonneg_right (show C₆ + 1 ≤ C by linarith only [w491196, w694335, w400955, w664067]) (add_nonneg he0 w279393)
    linarith only [h1, he0]
  · have h1 : ((w319233 : ℝ) + c₆) * Real.log sc.T ≤ c * Real.log sc.T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : w319233 + c₆ ≤ c)) w565757
    linarith only [h1]
  · have h1 := mul_le_mul_of_nonneg_right (show C₆ + 1 ≤ C by linarith only [w491196, w694335, w400955, w664067]) (add_nonneg w522544 w279393)
    linarith only [h1, w522544]
  · have h1 := mul_le_mul_of_nonneg_right (show C₅ ≤ C by linarith only [w491196, w694335, w664067, w400955]) (add_nonneg w189869 w304012)
    have h2 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ C by linarith only [w491196, w694335, w664067, w400955]) w279393
    linarith only [h1, h2]
  · have h1 : w801927 + 20 + (Θ ^ (C₅ + 1)) ^ C₆ ≤ w801927 + Θ ^ C := by linarith only [w550341]
    have h2 : C₆ * (N' : ℝ) ≤ C * N' := mul_le_mul_of_nonneg_right        (by linarith only [w491196, w694335, w400955, w664067]) w595136
    exact mul_le_mul h2 h1 (by linarith only [w437587, Real.rpow_nonneg   (Real.rpow_nonneg w423507.le (C₅ + 1)) C₆])
      (mul_nonneg (by linarith only [w491196, w694335, w664067, w400955]) w595136)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [w491196, w694335, w400955, w664067]) w595136) w304012

end w920300.v599355.w148757
