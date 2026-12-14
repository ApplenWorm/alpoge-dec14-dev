module

public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769
public import P.M71756
public import P.M16091
public import P.M67785
public import P.M75229

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w594127.w206696

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498

theorem w615915 {P : w189047} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.v364617 m k₀ k₁) (f : ℝ≥0 → ℝ≥0) (hf : Monotone f)
    (w029106 : f 0 = 0) (hf1 : ∀ z, z ≤ 1 → f z ≤ 1) : w189047.v364617 (fun j k => f (P j k)) m k₀ k₁ := by
  obtain ⟨hanti, hle, w579418, hsupp⟩ := hP
  refine ⟨fun k i j hij => hf (hanti k hij), fun j k => hf1 _ (hle j k),
    fun j k hj => by simp only [w579418 j k hj, w029106], fun j k w713276 => hsupp j k ?_⟩
  intro h0
  apply w713276
  simp only [h0, w029106]

theorem w749018 (P : w189047) (f : ℝ≥0 → ℝ≥0) (w029106 : f 0 = 0) (h η : ℝ) :
    w189047.w321324 (fun j k => f (P j k)) h η = fun j μ => f (P.w321324 h η j μ) := by
  funext j μ
  unfold w189047.w321324
  split_ifs <;> simp [w029106]

theorem w004620 {w : w883580.w178017} {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ]
    {p : σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {y : w889322 w (∀ α, ZMod (q α))}
    {lo U U' δ δ' : ℝ} (h : w648824.w974681 sc p y lo U δ) (hU : U' ≤ U) (hδ : δ ≤ δ') :
    w648824.w974681 sc p y lo U' δ' := by
  unfold w648824.w974681 at h ⊢
  intro Q _ hQ w497336 J
  exact v477383.w879698 (h Q hQ (fun α => ⟨(w497336 α).1, (w497336 α).2.trans hU⟩) J)
    (mul_le_mul_of_nonneg_right hδ (Real.sqrt_nonneg _))

theorem w893158 {S : ℝ} (hS : (10 : ℝ) ^ 20 ≤ S) : 1000000 * Real.log S ≤ S := by
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hS
  have ht := Real.sqrt_nonneg S
  have hsq : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS0.le
  have w122504 : (10000000000 : ℝ) ≤ Real.sqrt S := by
    have := Real.sqrt_le_sqrt hS
    rwa [show ((10 : ℝ) ^ 20) = (10000000000 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have w463900 : Real.log S = 2 * Real.log (Real.sqrt S) := by
    rw [Real.log_sqrt hS0.le]; ring
  have hl := Real.log_le_sub_one_of_pos (lt_of_lt_of_le (by norm_num) w122504)
  have hm : (10000000000 : ℝ) * Real.sqrt S ≤ Real.sqrt S * Real.sqrt S :=
    mul_le_mul_of_nonneg_right w122504 ht
  linarith

theorem w813685 {z : ℝ≥0} (hz : z ≤ 2) : (1 / 2 : ℝ≥0) * z ≤ 1 := by
  rw [← NNReal.coe_le_coe] at hz ⊢
  push_cast at hz ⊢
  linarith

end w920300.v599355.w594127.w206696

namespace w920300.v599355.w594127

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498

open Classical

theorem w448606 (hH : w416668) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : w178017) (sc : w816080) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (q q₁ q₁' q₂ q₃ : ℕ) [NeZero q] [NeZero q₁] [NeZero q₁'] [NeZero q₂] [NeZero q₃] (a b : σ → w189047)
      (m r : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ w943200 w801927 em : ℝ),
    v724991 ce c Θ B x sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁ w943200 w801927 em →
    ∀ Y : w682268 w sc h η σ q q₁ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ w943200 w801927 em,
    w648824.w974681 sc (Sum.elim (fun α => (w134067 (a α) (1 / 2)).w321324 h η) fun α => (w620148 (a α) (1 / 2)).w321324 h η)
      (v663963 (Equiv.sumPiEquivProdPi fun s : σ ⊕ σ => ZMod (Sum.elim (fun _ : σ => q) (fun _ : σ => q₂) s))
        (w080701.w546029 _) (w648824.w581646 (1 / 2) (fun _ : σ => q₂) Y.y))
      (3 * sc.n * Real.log sc.Y) (U - c * Real.log sc.T) (δ + w648824.v670591 sc 9) := by
  obtain ⟨w591178, hC⟩ := w206696.w907208 hH
  refine ⟨max w591178 20, fun ce hce => ?_⟩
  have w703313 : w591178 ≤ ce := le_trans (le_max_left _ _) hce
  have w219738 : 20 ≤ ce := le_trans (le_max_right _ _) hce
  obtain ⟨c₁, hc₁⟩ := hC ce w703313
  refine ⟨c₁ + 10000, fun c hc => ?_⟩
  intro Θ B x w sc h η σ _ _ q q₁ q₁' q₂ q₃ _ _ _ _ _ a b m r k₀ D R o ν e U δ δ₁ w943200 w801927 em H Y
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w262360 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have hΘ : (100 : ℝ) ≤ Θ := H.step.ge
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w731313 : Θ ^ 10000 ≤ sc.T := le_trans (pow_le_pow_right₀ w650868 (by omega)) H.step.pow_le
  have w210513 : Θ ^ 10 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have e1 : ((Θ ^ 10) ^ 1000) ^ ((1000 : ℕ) : ℝ)⁻¹ = Θ ^ 10 :=
      Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    have e2 : (Θ ^ 10) ^ 1000 = Θ ^ 10000 := by rw [← pow_mul]
    rw [e2] at e1
    rw [← e1, show (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_le_rpow (by positivity) w731313 (by positivity)
  have w264161 : (10 : ℝ) ^ 20 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (100 : ℝ) ^ 10 ≤ Θ ^ 10 := pow_le_pow_left₀ (by norm_num) hΘ 10
    have e : (10 : ℝ) ^ 20 = 100 ^ 10 := by norm_num
    linarith
  have w702144 := w206696.w893158 w264161
  have w154330 : Real.log sc.T = 1000 * Real.log (sc.T ^ (1 / 1000 : ℝ)) := by
    rw [Real.log_rpow w404670]; ring
  have w295381 : (100 : ℝ) ≤ Θ ^ 9 := le_trans hΘ (le_self_pow₀ w650868 (by norm_num))
  have w536155 : 100 * Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have e : Θ ^ 10 = Θ ^ 9 * Θ := by ring
    have := mul_le_mul_of_nonneg_right w295381 (by linarith : (0 : ℝ) ≤ Θ)
    linarith
  have hST : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    have := Real.rpow_le_rpow_of_exponent_le w857782 (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have w889606 : w648824.w841544 sc := by
    refine ⟨?_, by linarith [H.step.w370372], ?_⟩
    · have h1 : (100 : ℝ) ^ c ≤ Θ ^ c := pow_le_pow_left₀ (by norm_num) hΘ c
      have h2 : (100 : ℝ) ^ 2500 ≤ 100 ^ c := pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : (10 : ℝ) ^ 5000 = 100 ^ 2500 := by
        rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
      calc (10 : ℝ) ^ 5000 = 100 ^ 2500 := h3
        _ ≤ 100 ^ c := h2
        _ ≤ Θ ^ c := h1
        _ ≤ sc.T := H.step.pow_le
    · rw [H.w370779.w314360, show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg w404670.le, Real.rpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 w219738)
  have hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith [H.step.names]
  have hU' : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith [H.w185369]
  have hθ : (1 / 2 : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]; push_cast; norm_num
  have w965683 : (sc.T)⁻¹ ≤ ((1 / 2 : ℝ≥0) : ℝ) := by
    have h1 : (sc.T)⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) w879478
    have e : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by push_cast; ring
    rw [e]; linarith
  have hp : ∀ α j μ, (a α).w321324 h η j μ ≤ 1 := fun α j μ => by
    unfold w189047.w321324
    split_ifs
    exacts [(H.w191703 α).2.1 _ _, zero_le_one]
  have hq4 : (q₂ : ℝ) * sc.T ^ 4 ≤ q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 (by norm_num)) (Nat.cast_nonneg _)) H.w016430
  have w908310 : Real.log q + 30 * Real.log sc.T ≤ U := by linarith [H.w221366, H.w883062]
  have w459353 : ∀ z : ℝ, 0 ≤ z → z ≤ z * sc.T ^ 10 := fun z hz => le_mul_of_one_le_right hz (one_le_pow₀ w857782)
  have w915672 : (q₃ : ℝ) ≤ q₁' := (w459353 _ (Nat.cast_nonneg _)).trans H.w014003
  have c2 : (q₁' : ℝ) ≤ q₂ := (w459353 _ (Nat.cast_nonneg _)).trans H.w104736
  have c1 : (q₂ : ℝ) ≤ q := (w459353 _ (Nat.cast_nonneg _)).trans H.w016430
  have hh : 0 < h := lt_of_lt_of_le (pow_pos w404670 c) H.w370779.w712866
  have hη : 0 < η := H.step.w910063
  have w018422 : η ≤ 1 / 50 := by linarith [H.step.w536597]
  have w704184 : η⁻¹ ≤ sc.T - 1 := by linarith [H.step.eta]
  have hmn : m ≤ sc.n := by exact_mod_cast H.w206267
  have w947001 : ∀ (f : ℝ≥0 → ℝ≥0), Monotone f → f 0 = 0 → (∀ z, z ≤ 1 → f z ≤ 1) →
      ∀ (g : ℕ → ℝ → ℝ≥0) (α : σ), (∀ j μ, g j μ = f ((a α).w321324 h η j μ)) →
      ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ U + 30 * Real.log sc.T →
      Nonempty (w.w514595 sc Q g) := by
    intro f hf w029106 hf1 g α hg Q _ hQ w497336
    have w112245 : g = fun j μ => f ((a α).w321324 h η j μ) := funext fun j => funext fun μ => hg j μ
    subst w112245
    have key := (hc₁ c (by omega) B x w sc h η m (fun j k => f (a α j k)) H.w370779 hη w018422 w704184 hmn
      (w206696.w615915 (H.w191703 α) f hf w029106 hf1)).1 Q ?_ (by linarith)
    · rwa [w206696.w749018 _ _ w029106] at key
    · calc sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₃ := H.w909486
        _ ≤ q₁' := w915672
        _ ≤ q₂ := c2
        _ ≤ q := c1
        _ ≤ q * sc.T ^ 10 := w459353 _ (Nat.cast_nonneg _)
        _ ≤ Q := hQ
  have hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, 3 * sc.n * Real.log sc.Y ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.w514595 sc (Q α) ((a α).w321324 h η)) ∧
        Nonempty (w.w514595 sc (Q α) (fun j μ => min ((a α).w321324 h η j μ) (1 / 2))) ∧
        Nonempty (w.w514595 sc (Q α) (fun j μ => (a α).w321324 h η j μ - 1 / 2)) ∧
        Nonempty (w.w514595 sc (Q α) ((1 / 2 : ℝ≥0) • (a α).w321324 h η)) ∧
        Nonempty (w.w514595 sc (Q α) ((1 / 2 : ℝ≥0) •
          ((a α).w321324 h η + fun j μ => min ((a α).w321324 h η j μ) (1 / 2)))) ∧
        Nonempty (w.w514595 sc (Q α) ((1 / 2 : ℝ≥0) •
          ((a α).w321324 h η + fun j μ => (a α).w321324 h η j μ - 1 / 2))) := by
    intro Q _ hQ w497336 α
    have w312784 := hQ α
    have w561815 := (w497336 α).2
    refine ⟨w947001 (fun z => z) monotone_id rfl (fun z hz => hz) _ α (fun _ _ => rfl) (Q α) w312784 w561815,
      w947001 (fun z => min z (1 / 2)) (fun _ _ w808970 => min_le_min_right _ w808970) (by simp)
        (fun z hz => (min_le_left _ _).trans hz) _ α (fun _ _ => rfl) (Q α) w312784 w561815,
      w947001 (fun z => z - 1 / 2) (fun _ _ w808970 => tsub_le_tsub_right w808970 _) (zero_tsub _)
        (fun z hz => tsub_le_self.trans hz) _ α (fun _ _ => rfl) (Q α) w312784 w561815,
      w947001 (fun z => (1 / 2 : ℝ≥0) * z) (fun _ _ w808970 => mul_le_mul_of_nonneg_left w808970 (by positivity)) (mul_zero _)
        (fun z hz => w206696.w813685 (hz.trans one_le_two)) _ α (fun _ _ => rfl) (Q α) w312784 w561815,
      w947001 (fun z => (1 / 2 : ℝ≥0) * (z + min z (1 / 2)))
        (fun _ _ w808970 => mul_le_mul_of_nonneg_left (add_le_add w808970 (min_le_min_right _ w808970)) (by positivity)) (by simp)
        (fun z hz => w206696.w813685 ((add_le_add hz ((min_le_left _ _).trans hz)).trans_eq one_add_one_eq_two))
        _ α (fun _ _ => rfl) (Q α) w312784 w561815,
      w947001 (fun z => (1 / 2 : ℝ≥0) * (z + (z - 1 / 2)))
        (fun _ _ w808970 => mul_le_mul_of_nonneg_left (add_le_add w808970 (tsub_le_tsub_right w808970 _)) (by positivity)) (by simp)
        (fun z hz => w206696.w813685 ((add_le_add hz (tsub_le_self.trans hz)).trans_eq one_add_one_eq_two))
        _ α (fun _ _ => rfl) (Q α) w312784 w561815⟩
  have w726002 : sc.lo ≤ sc.Y := by
    obtain ⟨w682678, w895930⟩ :=
      Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.w654244]; norm_num)
    exact ((sc.w694196 w682678 w895930).1).trans (sc.w694196 w682678 w895930).2
  have w420040 : 1 ≤ h := le_trans (one_le_pow₀ w857782) H.w370779.w712866
  have w646872 : sc.T ≤ h * sc.T := le_mul_of_one_le_left w404670.le w420040
  have w384043 : (5 : ℝ) ≤ sc.Y := by
    have : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ (by linarith) (by omega)
    linarith [H.w370779.w406919]
  have hcell : ∀ α, ∃ ζ : w551197 w sc q₂ (fun j μ => (a α).w321324 h η j μ - 1 / 2), w648824.w464626 ζ := by
    intro α
    have key := (hc₁ c (by omega) B x w sc h η m (w620148 (a α) (1 / 2)) H.w370779 hη w018422 w704184 hmn
      (w206696.w342970 (H.w191703 α) _)).2 q₂ ?_ ?_
    · rwa [w206696.w562361] at key
    · calc (5 : ℝ) ^ m * sc.T ^ c ≤ sc.Y ^ sc.n * (h * sc.T) ^ c := by
            refine mul_le_mul ?_ (pow_le_pow_left₀ w404670.le w646872 c) (pow_nonneg w404670.le _)
              (pow_nonneg (by linarith) _)
            exact (pow_le_pow_right₀ (by norm_num) hmn).trans (pow_le_pow_left₀ (by norm_num) w384043 _)
        _ ≤ q₃ := H.w909486
        _ ≤ q₁' := w915672
        _ ≤ q₂ := c2
    · have w357234 : (0 : ℝ) < q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₂)
      have := Real.log_le_log w357234 c1
      linarith [H.w221366]
  have key := w648824.w175054 (p := fun α => (a α).w321324 h η) (θ := (1 / 2 : ℝ≥0)) (q' := fun _ : σ => q₂)
    w889606 hσ hU' hθ w965683 hp (fun _ => hq4) (fun _ => w908310) Y.y hex hcell Y.abv
  simp only [w206696.w650219, w206696.w562361]
  refine w206696.w004620 key ?_ ?_
  · have w754179 : (10 : ℝ) ≤ c := by exact_mod_cast (show 10 ≤ c by omega)
    have := mul_le_mul_of_nonneg_right w754179 w262360
    linarith
  · have : w648824.v670591 sc 4 ≤ w648824.v670591 sc 9 := by
      unfold w648824.v670591
      exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    linarith

end w920300.v599355.w594127
