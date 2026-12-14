module

public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769
public import P.M83958
public import P.M00426
public import P.M84537
public import P.M37621
public import P.M19419
public import P.M52460
public import P.M32286
public import P.M75229

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w457763.w206696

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

theorem w964559 {sc : w816080} (w857782 : 1 ≤ sc.T) (hS : (21 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    10 * w648824.v670591 sc 4 + 11 * w648824.v670591 sc 1 ≤ w648824.v670591 sc 9 := by
  have w404670 : 0 < sc.T := by linarith
  have w428469 : w648824.v670591 sc 1 ≤ w648824.v670591 sc 4 := by
    unfold w648824.v670591
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w033666 : w648824.v670591 sc 4 = w648824.v670591 sc 9 * (sc.T ^ (242 / 19683 : ℝ))⁻¹ := by
    unfold w648824.v670591
    rw [← Real.rpow_neg w404670.le, ← Real.rpow_add w404670]
    norm_num
  have hE : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (242 / 19683 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have hpos : 0 < sc.T ^ (242 / 19683 : ℝ) := Real.rpow_pos_of_pos w404670 _
  have hinv : 21 * (sc.T ^ (242 / 19683 : ℝ))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hpos]
    linarith
  have w004267 : 0 ≤ w648824.v670591 sc 9 := by
    unfold w648824.v670591
    exact Real.rpow_nonneg w404670.le _
  have h21 : 21 * w648824.v670591 sc 4 ≤ w648824.v670591 sc 9 := by
    rw [w033666]
    calc 21 * (w648824.v670591 sc 9 * (sc.T ^ (242 / 19683 : ℝ))⁻¹)
        = w648824.v670591 sc 9 * (21 * (sc.T ^ (242 / 19683 : ℝ))⁻¹) := by ring
      _ ≤ w648824.v670591 sc 9 * 1 := mul_le_mul_of_nonneg_left hinv w004267
      _ = w648824.v670591 sc 9 := mul_one _
  linarith

end w920300.v599355.w457763.w206696

namespace w920300.v599355.w457763

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498

open Classical

theorem w448606 (hH : w416668) : ∃ (w269188 : ℕ) (C : ℝ), ∀ ce : ℕ, w269188 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : w178017) (sc : w816080) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ w943200 w801927 em : ℝ),
    v724991 ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ w943200 w801927 em →
    ∀ Y : w682268 w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => w620148 (w476590 r (g α.1) α.2) (1 / 2))
      (fun α => w684653 r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ w943200 w801927 em,
    w648824.w974681 sc (fun α => (w515581 r (g α.1) α.2).w321324 h η) (w308241 q₁ Y.y) (3 * sc.n * Real.log sc.Y)
      (U - C * r - c * Real.log sc.T) (10 * δ + w648824.v670591 sc 9) := by
  obtain ⟨w591178, hC⟩ := w594127.w206696.w907208 hH
  refine ⟨max w591178 20, 0, fun ce hce => ?_⟩
  have w703313 : w591178 ≤ ce := le_trans (le_max_left _ _) hce
  have w219738 : 20 ≤ ce := le_trans (le_max_right _ _) hce
  obtain ⟨c₁, hc₁⟩ := hC ce w703313
  refine ⟨c₁ + 10000, fun c hc => ?_⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ w943200 w801927 em H Y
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
  have hσ : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith [H.step.names]
  have hU' : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith [H.w185369]
  have hθ : (1 / 10 : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]; push_cast; norm_num
  have w965683 : (sc.T)⁻¹ ≤ ((1 / 10 : ℝ≥0) : ℝ) := by
    have h1 : (sc.T)⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) w879478
    have e : ((1 / 10 : ℝ≥0) : ℝ) = 1 / 10 := by push_cast; ring
    rw [e]; linarith
  have hsupp := w148757.w309892 H.w890138 H.depth
  have w191703 : ∀ α : σ₀ × Fin (r + 1), (w620148 (w476590 r (g α.1) α.2) (1 / 2)).v364617 m 0 (w355499 η) :=
    fun α => w594127.w206696.w342970 (w148757.w717778 H.w879364 (H.depth.1 α.1) (hsupp α.1) α.2) _
  have hp : ∀ (α : σ₀ × Fin (r + 1)) j μ, (w620148 (w476590 r (g α.1) α.2) (1 / 2)).w321324 h η j μ ≤ 1 := fun α j μ => by
    unfold w189047.w321324
    split_ifs
    exacts [(w191703 α).2.1 _ _, zero_le_one]
  have hq4 : (q₁ : ℝ) * sc.T ^ 4 ≤ q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 (by norm_num)) (Nat.cast_nonneg _)) H.w639505
  have w908310 : Real.log q + 30 * Real.log sc.T ≤ U := by linarith [H.w221366, H.w883062]
  have w459353 : ∀ z : ℝ, 0 ≤ z → z ≤ z * sc.T ^ 10 := fun z hz => le_mul_of_one_le_right hz (one_le_pow₀ w857782)
  have c1 : (q₁ : ℝ) ≤ q := (w459353 _ (Nat.cast_nonneg _)).trans H.w639505
  have hη : 0 < η := H.w890138
  have w018422 : η ≤ 1 / 50 := by linarith [H.w551512]
  have w704184 : η⁻¹ ≤ sc.T - 1 := by linarith [H.step.eta]
  have hmn : m ≤ sc.n := by exact_mod_cast H.w206267
  have w947001 : ∀ (f : ℝ≥0 → ℝ≥0), Monotone f → f 0 = 0 → (∀ z, z ≤ 1 → f z ≤ 1) →
      ∀ (gg : ℕ → ℝ → ℝ≥0) (α : σ₀ × Fin (r + 1)),
      (∀ j μ, gg j μ = f ((w620148 (w476590 r (g α.1) α.2) (1 / 2)).w321324 h η j μ)) →
      ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ U + 30 * Real.log sc.T →
      Nonempty (w.w514595 sc Q gg) := by
    intro f hf w029106 hf1 gg α hg Q _ hQ w497336
    have w112245 : gg = fun j μ => f ((w620148 (w476590 r (g α.1) α.2) (1 / 2)).w321324 h η j μ) :=
      funext fun j => funext fun μ => hg j μ
    subst w112245
    have key := (hc₁ c (by omega) B x w sc h η m (fun j k => f (w620148 (w476590 r (g α.1) α.2) (1 / 2) j k))
      H.w370779 hη w018422 w704184 hmn (w206696.w615915 (w191703 α) f hf w029106 hf1)).1 Q ?_ (by linarith)
    · rwa [w206696.w749018 _ _ w029106] at key
    · calc sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₁ := H.w530112
        _ ≤ q := c1
        _ ≤ q * sc.T ^ 10 := w459353 _ (Nat.cast_nonneg _)
        _ ≤ Q := hQ
  have hex : ∀ (Q : σ₀ × Fin (r + 1) → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, 3 * sc.n * Real.log sc.Y ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.w514595 sc (Q α) ((w620148 (w476590 r (g α.1) α.2) (1 / 2)).w321324 h η)) ∧
        Nonempty (w.w514595 sc (Q α)
          (fun j μ => min ((w620148 (w476590 r (g α.1) α.2) (1 / 2)).w321324 h η j μ) (1 / 10))) ∧
        Nonempty (w.w514595 sc (Q α)
          (fun j μ => (w620148 (w476590 r (g α.1) α.2) (1 / 2)).w321324 h η j μ - 1 / 10)) ∧
        Nonempty (w.w514595 sc (Q α) ((1 / 2 : ℝ≥0) • (w620148 (w476590 r (g α.1) α.2) (1 / 2)).w321324 h η)) ∧
        Nonempty (w.w514595 sc (Q α) ((1 / 2 : ℝ≥0) • ((w620148 (w476590 r (g α.1) α.2) (1 / 2)).w321324 h η +
          fun j μ => min ((w620148 (w476590 r (g α.1) α.2) (1 / 2)).w321324 h η j μ) (1 / 10)))) ∧
        Nonempty (w.w514595 sc (Q α) ((1 / 2 : ℝ≥0) • ((w620148 (w476590 r (g α.1) α.2) (1 / 2)).w321324 h η +
          fun j μ => (w620148 (w476590 r (g α.1) α.2) (1 / 2)).w321324 h η j μ - 1 / 10))) := by
    intro Q _ hQ w497336 α
    have w312784 := hQ α
    have w561815 := (w497336 α).2
    refine ⟨w947001 (fun z => z) monotone_id rfl (fun z hz => hz) _ α (fun _ _ => rfl) (Q α) w312784 w561815,
      w947001 (fun z => min z (1 / 10)) (fun _ _ w808970 => min_le_min_right _ w808970) (min_eq_left (by positivity))
        (fun z hz => (min_le_left _ _).trans hz) _ α (fun _ _ => rfl) (Q α) w312784 w561815,
      w947001 (fun z => z - 1 / 10) (fun _ _ w808970 => tsub_le_tsub_right w808970 _) (zero_tsub _)
        (fun z hz => tsub_le_self.trans hz) _ α (fun _ _ => rfl) (Q α) w312784 w561815,
      w947001 (fun z => (1 / 2 : ℝ≥0) * z) (fun _ _ w808970 => by dsimp only; gcongr) (mul_zero _)
        (fun z hz => w206696.w813685 (hz.trans one_le_two)) _ α (fun _ _ => rfl) (Q α) w312784 w561815,
      w947001 (fun z => (1 / 2 : ℝ≥0) * (z + min z (1 / 10)))
        (fun _ _ w808970 => by dsimp only; gcongr) (by simp)
        (fun z hz => w206696.w813685 ((add_le_add hz ((min_le_left _ _).trans hz)).trans_eq one_add_one_eq_two))
        _ α (fun _ _ => rfl) (Q α) w312784 w561815,
      w947001 (fun z => (1 / 2 : ℝ≥0) * (z + (z - 1 / 10)))
        (fun _ _ w808970 => by dsimp only; gcongr) (by simp)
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
  have hcell : ∀ α : σ₀ × Fin (r + 1), ∃ ζ : w551197 w sc q₁
      (fun j μ => (w620148 (w476590 r (g α.1) α.2) (1 / 2)).w321324 h η j μ - 1 / 10), w648824.w464626 ζ := by
    intro α
    have key := (hc₁ c (by omega) B x w sc h η m (w620148 (w620148 (w476590 r (g α.1) α.2) (1 / 2)) (1 / 10))
      H.w370779 hη w018422 w704184 hmn (w594127.w206696.w342970 (w191703 α) _)).2 q₁ ?_ ?_
    · rwa [w594127.w206696.w562361] at key
    · calc (5 : ℝ) ^ m * sc.T ^ c ≤ sc.Y ^ sc.n * (h * sc.T) ^ c := by
            refine mul_le_mul ?_ (pow_le_pow_left₀ w404670.le w646872 c) (pow_nonneg w404670.le _)
              (pow_nonneg (by linarith) _)
            exact (pow_le_pow_right₀ (by norm_num) hmn).trans (pow_le_pow_left₀ (by norm_num) w384043 _)
        _ ≤ q₁ := H.w530112
    · have w888334 : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
      have := Real.log_le_log w888334 c1
      linarith [H.w221366]
  have w593734 := w648824.w987399 (p := fun α => (w620148 (w476590 r (g α.1) α.2) (1 / 2)).w321324 h η)
    (θ := (1 / 10 : ℝ≥0)) (q' := fun _ : σ₀ × Fin (r + 1) => q₁)
    w889606 hσ hU' hθ w965683 hp (fun _ => hq4) (fun _ => w908310) Y.y hex hcell Y.abv
  have w315701 : U - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have w058347 : ∀ (Q : σ₀ × Fin (r + 1) → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, 3 * sc.n * Real.log sc.Y ≤ Real.log (Q α) ∧
        Real.log (Q α) ≤ U - 10 * Real.log sc.T + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.w514595 sc (Q α)
        (fun j μ => min ((w620148 (w476590 r (g α.1) α.2) (1 / 2)).w321324 h η j μ) (1 / 10))) := by
    intro Q _ hQ w497336 α
    exact (hex Q hQ (fun α' => ⟨(w497336 α').1, by linarith [(w497336 α').2]⟩) α).2.1
  have w362322 := w648824.w946291 w889606 hσ w315701 10 _ w058347 w593734
  have w990265 : (fun α : σ₀ × Fin (r + 1) => (w515581 r (g α.1) α.2).w321324 h η) =
      fun α => (10 : ℝ≥0) • fun j μ => min ((w620148 (w476590 r (g α.1) α.2) (1 / 2)).w321324 h η j μ) (1 / 10) := by
    funext α
    rw [w335953 r H.w879364 (g α.1) α.2 (Fin.is_le α.2), w370218]
    funext j μ
    simp [Pi.smul_apply, smul_eq_mul]
  have hy : w308241 q₁ Y.y = w889322.smul 10 (w792382 (1 / 10) (fun _ : σ₀ × Fin (r + 1) => q₁) Y.y) := rfl
  rw [w990265, hy]
  refine w502244.w004620 ?_ ?_ w362322
  · have w754179 : (10 : ℝ) ≤ c := by exact_mod_cast (show 10 ≤ c by omega)
    have := mul_le_mul_of_nonneg_right w754179 w262360
    linarith
  · have hb := w206696.w964559 w857782 (by linarith : (21 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    have w931234 : ((10 : ℝ≥0) : ℝ) = 10 := by norm_num
    rw [w931234]
    linarith

end w920300.v599355.w457763
