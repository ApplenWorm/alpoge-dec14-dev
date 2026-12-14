module
public import P.M09698
public import P.M52190
public import P.M23816
public import P.M47044
public import P.M80471
public import P.M71475
public import P.M30227
public import P.M48199

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter

open w883580 w357961 w357961.w080701 w903466 w920300.w047857

theorem w347376 {m : ℕ} {K K' : ℝ} {Q : Fin (m + 1) → ℕ} (h : w518834 K Q) (hK : K' ≤ K) :
    w518834 K' Q := by
  intro i
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (h i)
  exact mul_le_mul_of_nonneg_left hK (by positivity)

theorem w227359 {sc : w816080} {x ϖ : ℝ} (hx : x ≤ sc.T ^ (1 / 2 : ℝ)) (hϖ : sc.T ≤ ϖ) :
    x / ϖ ≤ w648824.v670591 sc 3 := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w404670 : 0 < sc.T := by linarith
  have h1 : x / ϖ ≤ sc.T ^ (1 / 2 : ℝ) / sc.T := by
    rcases le_or_gt x 0 with h0 | h0
    · have : x / ϖ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h0 (by linarith)
      exact this.trans (by positivity)
    · calc x / ϖ ≤ x / sc.T := div_le_div_of_nonneg_left h0.le w404670 hϖ
        _ ≤ sc.T ^ (1 / 2 : ℝ) / sc.T := by gcongr
  have h2 : sc.T ^ (1 / 2 : ℝ) / sc.T = sc.T ^ ((1 / 2 : ℝ) - 1) := by
    rw [Real.rpow_sub_one w404670.ne']
  rw [h2] at h1
  refine h1.trans ?_
  unfold w648824.v670591
  exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

theorem w013274 {sc : w816080} (hT : (10 : ℝ) ^ 41 ≤ sc.T) : 10 * w648824.v670591 sc 3 ≤ w648824.v670591 sc 4 := by
  have w404670 : 0 < sc.T := by linarith [sc.w487912]
  have w754179 : (10 : ℝ) ≤ sc.T ^ (2 / 81 : ℝ) := by
    have e1 : ((10 : ℝ) ^ (41 : ℕ)) ^ (2 / 81 : ℝ) = (10 : ℝ) ^ ((41 : ℝ) * (2 / 81)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have e2 : (10 : ℝ) ≤ (10 : ℝ) ^ ((41 : ℝ) * (2 / 81)) := by
      calc (10 : ℝ) = (10 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 10).symm
        _ ≤ (10 : ℝ) ^ ((41 : ℝ) * (2 / 81)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    calc (10 : ℝ) ≤ ((10 : ℝ) ^ (41 : ℕ)) ^ (2 / 81 : ℝ) := e1 ▸ e2
      _ ≤ sc.T ^ (2 / 81 : ℝ) := Real.rpow_le_rpow (by positivity) hT (by norm_num)
  unfold w648824.v670591
  have hsplit : sc.T ^ (-((1 / 3 : ℝ) ^ 4)) = sc.T ^ (-((1 / 3 : ℝ) ^ 3)) * sc.T ^ (2 / 81 : ℝ) := by
    rw [← Real.rpow_add w404670]
    norm_num
  rw [hsplit, mul_comm]
  exact mul_le_mul_of_nonneg_left w754179 (by positivity)

theorem w916451 (hH : w416668) : ∃ C c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ (Θ : ℝ), 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (κ m : ℕ), 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (ϖ : ℝ≥0) (R : ℕ), sc.T ≤ ϖ → (ϖ : ℝ) ≤ g.β * sc.T → (ϖ : ℝ) * sc.G ^ 2 ≤ R →
      (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], w518834 ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ (𝒥 : Set ℝ), MeasurableSet 𝒥 → 𝒥 ⊆ Set.Ici (10 * (ϖ : ℝ)) →
    ∀ J : ∀ i, w.w514595 sc (Q i) (w883580.Cone.w398937 sc.n (𝒥.indicator fun _ => (1 : ℝ≥0))),
      v477383.w623087 (w966174 ϖ R fun v => w117314 (κ := κ) J v)
        (w889322.smul ((5 * m : ℕ) : ℝ≥0) (w889322.v361912 fun α : w536022 κ m => (J α.2).tow223076.tow889322))
        (w648824.v670591 sc 4) := by
  obtain ⟨-, c₁, w800729⟩ := w072878
  obtain ⟨c₂, htu⟩ := w658928.w911752
  obtain ⟨c₃, hra⟩ := w658928.w715412
  refine ⟨0, max (max c₁ c₂) (max c₃ 40), ?_⟩
  intro w sc g w556666 Θ hΘ w671688 κ m hm w394628 w263410 ϖ R w070453 w263270 w235926 w751564 Q _ hQ w757490 𝒥 w117811 w277591 J
  unfold v477383.w623087
  intro X hX
  have hc₁ : c₁ ≤ max (max c₁ c₂) (max c₃ 40) := le_trans (le_max_left _ _) (le_max_left _ _)
  have hc₂ : c₂ ≤ max (max c₁ c₂) (max c₃ 40) := le_trans (le_max_right _ _) (le_max_left _ _)
  have hc₃ : c₃ ≤ max (max c₁ c₂) (max c₃ 40) := le_trans (le_max_left _ _) (le_max_right _ _)
  have w159711 : 40 ≤ max (max c₁ c₂) (max c₃ 40) := le_trans (le_max_right _ _) (le_max_right _ _)
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w312751 : ∀ c', c' ≤ max (max c₁ c₂) (max c₃ 40) → Θ ^ c' ≤ sc.T :=
    fun c' h => (pow_le_pow_right₀ w650868 h).trans w671688
  have w813904 : sc.T ^ (max (max c₁ c₂) (max c₃ 40)) ≤ g.β := w556666.w654594.2.2.2.1
  have w137334 : (100 : ℝ) ≤ g.β := le_trans w879478 (le_trans (le_self_pow₀ w857782 (by omega)) w813904)
  have w320978 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have w764736 : ∀ c', c' ≤ max (max c₁ c₂) (max c₃ 40) → w518834 ((g.β * sc.T) ^ c') Q :=
    fun c' h => w347376 hQ (pow_le_pow_right₀ w320978 h)
  have w282965 := w556666.w350050
  have hlo : (g.β * sc.T) ^ (max (max c₁ c₂) (max c₃ 40)) ≤ sc.lo := w556666.w654594.2.2.2.2.1
  have w783453 : (1 : ℝ≥0) ≤ ϖ := by
    have : (1 : ℝ) ≤ ϖ := by linarith
    exact_mod_cast this
  have hS := w800729 w sc g (w579524.mono w556666 hc₁) Θ hΘ (w312751 c₁ hc₁) κ m hm w394628 w263410 ϖ R w070453 w263270 w235926 w751564 Q
    (w764736 c₁ hc₁) w757490 _ J X hX
  have hU := htu w sc g (w579524.mono w556666 hc₂) Θ hΘ (w312751 c₂ hc₂) κ m w394628 w263410 Q _ J X hX
  obtain ⟨hA, hA'⟩ := hra w sc g (w579524.mono w556666 hc₃) Θ hΘ (w312751 c₃ hc₃) κ m hm w394628 w263410 ϖ R w070453 w263270
    w235926 w751564 Q (w764736 c₃ hc₃) w757490 _ J X hX
  have hprime : ∀ P ∈ sc.ω.S, (m : ℝ) < ((P : ℕ) : ℝ) ∧
      (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧ ((P : ℕ) : ℝ) ≤ sc.Y := by
    intro P hP
    obtain ⟨w191897, w768970⟩ := sc.w694196 P hP
    have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
    refine ⟨?_, ?_, w768970⟩
    · have h1 : (m : ℝ) ≤ sc.T := w394628.trans ((le_self_pow₀ w650868 (by omega)).trans w671688)
      have h2 : sc.T < g.β * sc.T := by nlinarith
      have h3 : g.β * sc.T ≤ (g.β * sc.T) ^ (max (max c₁ c₂) (max c₃ 40)) := le_self_pow₀ w320978 (by omega)
      have h4 : sc.lo ≤ ((P : ℕ) : ℝ) := by exact_mod_cast w191897
      linarith
    · calc (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.n * Real.log sc.Y := by
            gcongr
            all_goals exact_mod_cast w768970
        _ ≤ sc.T ^ (1 / 1000 : ℝ) := w282965.2.1
  have hτ1 : sc.τ ≤ 1 := by
    have he : sc.e / sc.T ≤ 1 := by
      rw [div_le_one w404670]
      linarith [sc.w174030, (div_le_one w404670).mpr w857782, show 1 / sc.T ≤ 1 from (div_le_one w404670).mpr w857782]
    exact sc.w840497.trans (pow_le_one₀ (div_nonneg sc.w126749.le w404670.le) he)
  have w058702 : ∀ P ∈ sc.ω.S, ∃ E : w536022 κ m → w131897 → ZMod ((P : ℕ) ^ sc.n),
      w098394 sc.τ E (fun α o => ((X o α).val : ℤ)) := by
    intro P hP
    have w768970 := (hprime P hP).2.2
    have hQP : ∀ α : w536022 κ m, (((P : ℕ) : ℝ) ^ sc.n) ≤ sc.τ / 10 * Q α.2 := by
      intro α
      have hh := (J α.2).hat
      have : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) w768970 _
      linarith
    have w332728 : ∀ α : w536022 κ m, (0 : ℝ) < Q α.2 := fun α => by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    obtain ⟨E, w904687, w748464⟩ := w177933 (q := fun α : w536022 κ m => Q α.2)
      (X := fun α o => X o α) hX (m := (P : ℕ) ^ sc.n) (fun α => by
        have h1 := hQP α
        have h2 : ((P : ℕ) : ℝ) ^ sc.n ≤ Q α.2 := by nlinarith [w332728 α, sc.w282656]
        exact_mod_cast h2)
    refine ⟨E, w904687, fun α => (w748464 α).trans ?_⟩
    rw [div_le_iff₀ (w332728 α)]
    push_cast
    nlinarith [hQP α, w332728 α, sc.w282656]
  have w869096 : sc.ω.w953472 (1 / 8 + 1 / 8) fun P =>
      dist (w.A.w420401 P ((w966174 ϖ R fun v => w117314 (κ := κ) J v).Y X))
        (w.A.w420401 P ((w889322.smul ((5 * m : ℕ) : ℝ≥0)
          (w889322.v361912 fun α : w536022 κ m => (J α.2).tow223076.tow889322)).Y X)) ≤ 3 * w648824.v670591 sc 3 := by
    refine v052466.w953472.mono sc.ω (v052466.w953472.v873474 sc.ω hS hU) le_rfl ?_
    rintro P hP ⟨hPs, w577635⟩
    obtain ⟨w780938, w998374, -⟩ := hprime P hP
    have h7 : 7 ≤ (P : ℕ) := sc.ω.w899016 P hP
    obtain ⟨E, hE⟩ := w058702 P hP
    have h1 := hPs h7 E hE
    have h2 := w577635 h7 E hE
    have w584416 : m < (P : ℕ) := by exact_mod_cast w780938
    have w011886 : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast P.2.pos)
    have h3 := (w658928.w356171 w sc h7 w584416 w783453 w117811 w277591 E hE.1).trans
      (w227359 ?_ w070453)
    · have h13 := (dist_triangle _ _ _).trans (add_le_add h1 h3)
      have := (dist_triangle_right _ _ _).trans (add_le_add h13 h2)
      linarith
    · rw [← Real.sqrt_eq_rpow]
      apply Real.sqrt_le_sqrt
      have w210513 : Θ ^ 10 ≤ sc.T := w312751 10 (by omega)
      have w212805 : Θ ^ 5 ≤ sc.T ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        calc Θ ^ 5 = Real.sqrt ((Θ ^ 5) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt sc.T := Real.sqrt_le_sqrt (by rw [← pow_mul]; exact w210513)
      have hL : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) :=
        w998374.trans (Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num))
      have w262360 : 0 ≤ (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) := by positivity
      have hk : (κ : ℝ) * ((m : ℝ) + 1) * (m : ℝ) ^ 2 ≤ Θ * (2 * Θ) * Θ ^ 2 := by
        have h1 : (m : ℝ) + 1 ≤ 2 * Θ := by linarith
        have h2 : (m : ℝ) ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ (by positivity) w394628 2
        gcongr
      have w810295 : Θ * (2 * Θ) * Θ ^ 2 ≤ Θ ^ 5 := by
        have : 0 ≤ Θ ^ 4 := by positivity
        nlinarith
      have w414016 : sc.T ^ (1 / 2 : ℝ) * sc.T ^ (1 / 2 : ℝ) = sc.T := by
        rw [← Real.rpow_add w404670]
        norm_num
      calc (κ : ℝ) * (((m : ℝ) + 1) * (m : ℝ) ^ 2 * sc.n * Real.log ((P : ℕ) : ℝ))
          = ((κ : ℝ) * ((m : ℝ) + 1) * (m : ℝ) ^ 2) * ((sc.n : ℝ) * Real.log ((P : ℕ) : ℝ)) := by ring
        _ ≤ Θ ^ 5 * sc.T ^ (1 / 2 : ℝ) := by
            apply mul_le_mul (hk.trans w810295) hL w262360 (by positivity)
        _ ≤ sc.T ^ (1 / 2 : ℝ) * sc.T ^ (1 / 2 : ℝ) := by gcongr
        _ = sc.T := w414016
  have hG : (100 : ℝ) ≤ sc.G := w879478.trans sc.w935568
  have w417284 : (1 : ℝ) ≤ sc.G := by linarith
  have w437587 : 0 < sc.ω.Λ := sc.ω.w077387
  obtain ⟨S, w677583⟩ : ∃ S : ℝ, S = sc.G ^ 10 + 2 := ⟨_, rfl⟩
  obtain ⟨N, w902749⟩ : ∃ N : ℝ, N = sc.G ^ 10 + sc.G ^ 10 + 2000 * S * (2 * S / (1 / sc.T)) := ⟨_, rfl⟩
  have hS0 : 0 < S := by rw [w677583]; positivity
  have w595136 : 0 < N := by rw [w902749]; positivity
  have w578794 : S ≤ 3 * sc.G ^ 10 := by
    have : (1 : ℝ) ≤ sc.G ^ 10 := one_le_pow₀ w417284
    linarith
  have hN' : N ≤ 36002 * sc.G ^ 21 := by
    have e : N = 2 * sc.G ^ 10 + 4000 * S ^ 2 * sc.T := by
      rw [w902749]
      field_simp
      ring
    have w150864 : sc.G ^ 10 ≤ sc.G ^ 21 := pow_le_pow_right₀ w417284 (by norm_num)
    have hS2 : S ^ 2 ≤ (3 * sc.G ^ 10) ^ 2 := pow_le_pow_left₀ hS0.le w578794 2
    have h1 : 4000 * S ^ 2 * sc.T ≤ 4000 * (3 * sc.G ^ 10) ^ 2 * sc.G := by
      gcongr
      exact sc.w935568
    have h2 : 4000 * (3 * sc.G ^ 10) ^ 2 * sc.G = 36000 * sc.G ^ 21 := by ring
    rw [e]
    linarith
  have w619423 : 32 * S * N * sc.T ^ 2 ≤ sc.ω.Λ := by
    have h1 : 32 * S * N * sc.T ^ 2 ≤ 32 * (3 * sc.G ^ 10) * (36002 * sc.G ^ 21) * sc.G ^ 2 := by
      gcongr
      exact sc.w935568
    have h2 : 32 * (3 * sc.G ^ 10) * (36002 * sc.G ^ 21) * sc.G ^ 2 = 3456192 * sc.G ^ 33 := by ring
    have h3 : (3456192 : ℝ) * sc.G ^ 33 ≤ sc.G ^ 40 := by
      have h7 : (3456192 : ℝ) ≤ sc.G ^ 7 :=
        calc (3456192 : ℝ) ≤ 100 ^ 7 := by norm_num
          _ ≤ sc.G ^ 7 := pow_le_pow_left₀ (by norm_num) hG 7
      calc (3456192 : ℝ) * sc.G ^ 33 ≤ sc.G ^ 7 * sc.G ^ 33 := by gcongr
        _ = sc.G ^ 40 := by ring
    have h4 : sc.G ^ 40 ≤ sc.G ^ (max (max c₁ c₂) (max c₃ 40)) := pow_le_pow_right₀ w417284 w159711
    have h5 := w556666.w659948
    linarith
  have hK0 : 0 < 4 * N / sc.ω.Λ := by positivity
  have w386953 : sc.G ^ 10 + 2 * (1 / sc.T) ≤ S := by
    have : 1 / sc.T ≤ 1 := (div_le_one w404670).mpr w857782
    rw [w677583]
    linarith
  have hε : 1 / 8 + 1 / 8 + (sc.G ^ 10 + sc.G ^ 10 + 2000 * S * (2 * S / (1 / sc.T))) /
      (4 * N / sc.ω.Λ * sc.ω.Λ) < 1 := by
    rw [← w902749]
    have e : N / (4 * N / sc.ω.Λ * sc.ω.Λ) = 1 / 4 := by
      field_simp
    rw [e]
    norm_num
  have hfin := w883580.w178017.w761885 w hA hA' (δ := 1 / sc.T) (S := S) (K := 4 * N / sc.ω.Λ)
    (by positivity) w386953 w386953 hK0 sc.ω w869096 hε
  have hsq : Real.sqrt (8 * S * (4 * N / sc.ω.Λ)) ≤ 1 / sc.T := by
    have h1 : 8 * S * (4 * N / sc.ω.Λ) ≤ (1 / sc.T) ^ 2 := by
      calc 8 * S * (4 * N / sc.ω.Λ) = 32 * S * N / sc.ω.Λ := by ring
        _ ≤ 32 * S * N / (32 * S * N * sc.T ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) w619423
        _ = (1 / sc.T) ^ 2 := by
            field_simp
    calc Real.sqrt (8 * S * (4 * N / sc.ω.Λ)) ≤ Real.sqrt ((1 / sc.T) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 1 / sc.T := Real.sqrt_sq (by positivity)
  have w405886 : (10 : ℝ) ^ 41 ≤ sc.T := (pow_le_pow_right₀ (by norm_num) (by norm_num)).trans w282965.1
  have w740654 : (409 : ℝ) / sc.T ≤ w648824.v670591 sc 3 := by
    refine w227359 ?_ le_rfl
    rw [← Real.sqrt_eq_rpow]
    calc (409 : ℝ) = Real.sqrt (409 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt sc.T := Real.sqrt_le_sqrt (by
          have : (409 : ℝ) ^ 2 ≤ 10 ^ 41 := by norm_num
          linarith)
  have w754179 := w013274 w405886
  have w801486 : 0 ≤ w648824.v670591 sc 3 := by unfold w648824.v670591; positivity
  have w136538 : 2 * (100 / sc.T + 100 / sc.T + 4 * (1 / sc.T)) + 1 / sc.T = 409 / sc.T := by
    field_simp
    ring
  linarith

end w920300.Filter
