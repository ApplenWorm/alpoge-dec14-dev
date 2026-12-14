module
public import P.M24467
public import P.M57137
public import P.M27522
public import P.M78852
public import P.M63204
public import P.M00916
public import P.M67785
public import P.M70893
public import P.M17797

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

namespace w495863

theorem w956413 (v : v617641) : ((w364621 v : ℝ≥0) : ℝ) ≤ 4 := by
  rcases v with _ | _ <;> norm_num [w364621]

theorem w522210 {T τ S Λ : ℝ} (hT : 100 ≤ T) (w551961 : 0 ≤ τ) (hτ : τ ≤ 2 / T)
    (hS : S ≤ T ^ (1 / 1000 : ℝ)) (hΛ : Λ ≤ T ^ (1 / 100 : ℝ)) :
    4 * max Λ 0 * w001460 τ S ≤ 8 * T ^ (-((1 / 3 : ℝ) ^ 7)) := by
  have w404670 : 0 ≤ T := by linarith
  have w735590 : 0 < T := by linarith
  have w857782 : 1 ≤ T := by linarith
  have hsq : √T * √T = T := Real.mul_self_sqrt w404670
  have w344415 : 2 ≤ √T := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have w533691 : 0 < √T := by linarith
  have w791868 : 2 / T ≤ T ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg w404670, ← Real.sqrt_eq_rpow, div_le_iff₀ w735590]
    calc (2 : ℝ) ≤ √T := w344415
      _ = (√T)⁻¹ * T := by rw [eq_comm, inv_mul_eq_iff_eq_mul₀ w533691.ne', hsq]
  have w673009 : τ ≤ T ^ (-(1 / 2 : ℝ)) := hτ.trans w791868
  have hA : τ ^ ((3 : ℝ) / 4) ≤ T ^ (-(3 / 8 : ℝ)) := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (T ^ (-(1 / 2 : ℝ))) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow w551961 w673009 (by norm_num)
      _ = T ^ (-(3 / 8 : ℝ)) := by rw [← Real.rpow_mul w404670]; norm_num
  have hB : τ * S ≤ T ^ (-(3 / 8 : ℝ)) := by
    calc τ * S ≤ τ * T ^ (1 / 1000 : ℝ) := mul_le_mul_of_nonneg_left hS w551961
      _ ≤ T ^ (-(1 / 2 : ℝ)) * T ^ (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right w673009 (Real.rpow_nonneg w404670 _)
      _ = T ^ (-(1 / 2 : ℝ) + 1 / 1000) := (Real.rpow_add w735590 _ _).symm
      _ ≤ T ^ (-(3 / 8 : ℝ)) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w462571 : (T ^ (-(3 / 16 : ℝ))) ^ 2 = T ^ (-(3 / 8 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul w404670]; norm_num
  have hk : w001460 τ S ≤ 2 * T ^ (-(3 / 16 : ℝ)) := by
    unfold w001460
    calc √(3 * τ ^ ((3 : ℝ) / 4) + τ * S) ≤ √((2 * T ^ (-(3 / 16 : ℝ))) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [mul_pow, w462571]; linarith)
      _ = 2 * T ^ (-(3 / 16 : ℝ)) := Real.sqrt_sq (by positivity [Real.rpow_nonneg w404670 (-(3 / 16 : ℝ))])
  have w827815 : max Λ 0 ≤ T ^ (1 / 100 : ℝ) := max_le hΛ (Real.rpow_nonneg w404670 _)
  have w532320 : 0 ≤ w001460 τ S := Real.sqrt_nonneg _
  calc 4 * max Λ 0 * w001460 τ S ≤ 4 * T ^ (1 / 100 : ℝ) * (2 * T ^ (-(3 / 16 : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left w827815 (by norm_num)) hk w532320
          (mul_nonneg (by norm_num) (Real.rpow_nonneg w404670 _))
    _ = 8 * T ^ ((1 / 100 : ℝ) + -(3 / 16 : ℝ)) := by rw [Real.rpow_add w735590]; ring
    _ ≤ 8 * T ^ (-((1 / 3 : ℝ) ^ 7)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)) (by norm_num)

theorem w978995 (sc : w816080) (g : w566519) {ϖ : ℝ} (i₀ : ℕ)
    (hϖ : ϖ = 2 / 5 * (g.β * Real.exp (i₀ * g.η))) (w665466 : g.β⁻¹ ≤ sc.τ) :
    0 < ϖ ∧ 2 / ϖ ≤ w648824.v670591 sc 7 := by
  have hT := sc.w487912
  have w404670 : 0 ≤ sc.T := by linarith
  have w735590 : 0 < sc.T := by linarith
  have w857782 : 1 ≤ sc.T := by linarith
  have hβ := g.w751549
  have hex : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.w890138.le)
  have w010919 : 2 / 5 * g.β ≤ ϖ := by rw [hϖ]; nlinarith
  have w041374 : 0 < ϖ := lt_of_lt_of_le (by positivity) w010919
  refine ⟨w041374, ?_⟩
  have h1 : 2 / ϖ ≤ 5 * g.β⁻¹ := by
    calc 2 / ϖ ≤ 2 / (2 / 5 * g.β) := div_le_div_of_nonneg_left (by norm_num) (by positivity) w010919
      _ = 5 * g.β⁻¹ := by field_simp
  have he := sc.w174030
  have w022898 := sc.w126749
  have h2 : sc.e / sc.T ≤ 1 / sc.T / sc.T := div_le_div_of_nonneg_right he w404670
  have h3 : (sc.e / sc.T) ^ 4 ≤ (1 / sc.T / sc.T) ^ 4 := pow_le_pow_left₀ (by positivity) h2 4
  have h4 : 5 * (1 / sc.T / sc.T) ^ 4 ≤ (sc.T ^ 7)⁻¹ := by
    have h7 : 0 < sc.T ^ 7 := pow_pos w735590 7
    rw [show (1 / sc.T / sc.T) ^ 4 = 1 / (sc.T * sc.T ^ 7) by field_simp]
    rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) h7]
    nlinarith
  have h5 : (sc.T ^ 7)⁻¹ ≤ w648824.v670591 sc 7 := by
    unfold w648824.v670591
    rw [show (sc.T ^ 7)⁻¹ = sc.T ^ (-(7 : ℝ)) by
      rw [Real.rpow_neg w404670, show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w911673 := sc.w840497
  linarith

end w495863

open w495863 in
theorem w155091 : ∀ c₀ ce : ℕ, ∃ C₀ : ℕ, ∀ (C c : ℕ), 8 ≤ C → 2 ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c₀ sc g →
    w386538 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ → w648824.w841544 sc →
    ∀ (ε Θ : ℝ) (m κ : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → κ = ⌈ε⁻¹ ^ 2⌉₊ → 1 ≤ m → m ≤ sc.n →
      (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → ε⁻¹ ≤ Θ → Real.log sc.Y ≤ Θ → 100 ≤ Θ → (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ), kl ≤ i₀ → i₀ + w202795 ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → w202795 = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ →
    ∀ (N : ℕ) [NeZero N], ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N → Real.log N ≤ Θ →
    ∀ 𝓔 : Finset (w536022 κ m → ℤ), 𝓔.Nonempty → Function.Injective (w877402 𝓔 N) →
      (∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
      v477383.w623087 (w954675 (w := w) 𝓔 N ϖ R) (v477383.w062687 (5 * m : ℝ≥0) id (w204465 𝓔 N ϖ R)) (w648824.v670591 sc 6) →
      v477383.v974137 (w204465 (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (w648824.v670591 sc 7) →
      (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N →
          ((C : ℝ) / ε) ^ m * sc.T ^ c ≤ N₁ →
          ∀ ζ : ∀ α : w536022 κ m, w551197 w sc N₁ (w715442 g i₀ kl w202795 α), (∀ α, w648824.w464626 (ζ α)) →
            Le (w137588 (𝓔 := 𝓔) (N₁ := N₁)) (w204465 (w := w) 𝓔 N ϖ R)
              (w889322.smul (5 * m : ℝ≥0) (w889322.v361912 fun α => (ζ α).tow889322))
              (C * m ^ 3 * √(ε * κ) + w648824.v670591 sc 7)) →
    ∀ (G : Type) [Fintype G] [DecidableEq G] [Nonempty G] (q : w049437 G κ m → ℕ) [∀ α, NeZero (q α)]
    (x : v617641 → w889322 w (∀ α, ZMod (q α))) (ρ : v617641 → ℕ) (δ' S Λ e : ℝ), (Fintype.card G : ℝ) ≤ sc.T →
    S ≤ sc.T ^ (1 / 1000 : ℝ) → Λ ≤ sc.T ^ (1 / 100 : ℝ) → (∀ v, (ρ v : ℝ) ≤ Θ) →
    (∀ α, (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ 4 ≤ q α) →
    (∀ v, v477383.v974137 (x v) S Λ e) → ∀ (Rx : ℕ) (o : ℝ), (∀ v, v477383.w790130 (w889322.smul (w364621 v) (x v)) (Rx / ϖ) o) →
    (∀ v, Le (w690536 𝓔 N) (x v)
      (w889322.v361912 fun _ : G => v477383.w062687 (ρ v : ℝ≥0) id (v211162 (w := w) m v (w877402 𝓔 N))) (δ' * √(Fintype.card (w049437 G κ m)))) →
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N →
      ((C : ℝ) / ε) ^ m * sc.T ^ c ≤ N₁ →
    ∀ ζ : ∀ α : w049437 G κ m, w551197 w sc N₁ (w715442 g i₀ kl w202795 (α.1.2, α.2)), (∀ α, w648824.w464626 (ζ α)) →
      Le (w961946 (q := fun _ => N₁)) (w966174 ϖ Rx x)
    (v477383.add (w889322.w780036 (5 * m + w218967 fun v => (ρ v : ℝ≥0))) (w889322.smul (5 * m : ℝ≥0) (w889322.v361912 fun α => (ζ α).tow889322)))
    (C₀ * (C * m ^ 3 * √ε + δ' + e + o + w648824.v670591 sc 7) * √(Fintype.card (w049437 G κ m))) := by
  intro c₀ ce
  obtain ⟨C₁, hC₁⟩ := w714217 c₀ ce
  refine ⟨2 * C₁ + 100, ?_⟩
  intro C c hC hc w sc g w106278 w643445 w465659 w528228 he w889606 ε Θ m κ hε w316566 hη hκ hm hmn w394628 w263410 w886349 w612687 hΘ w641282 w671688
    ϖ i₀ kl w202795 w794563 w407437 hϖ w550920 w002090 N _ w333697 w105442 𝓔 w608516 hinj w700477 R hR1 w043364 w752278 w245098 w434411 G _ _ _ q _ x ρ δ' S Λ e
    hG hS hΛ hρ hq w197903 Rx o w041158 hx N₁ _ hN₁ hN₁' ζ hζ
  classical
  have h1 := hC₁ C c hC (by omega) w sc g w106278 w643445 he.ge w465659 w528228 w889606 ε Θ m κ hε w316566 hη hκ hm hmn w394628 w263410
    w886349 w612687 hΘ w641282 w671688 ϖ i₀ kl w202795 w794563 w407437 hϖ w550920 w002090 N w333697 w105442 𝓔 w608516 hinj w700477 R hR1 w043364 w752278 w245098 G q x ρ
    δ' S Λ e hG hS hΛ hρ hq w197903 Rx o w041158 hx
  have h2 := w060968 (w := w) (N₁ := N₁) 𝓔 (w204465 (w := w) 𝓔 N ϖ R) (fun α => (ζ α).tow889322) (5 * m : ℝ≥0)
    ((5 * m : ℝ≥0) + w218967 fun v => (ρ v : ℝ≥0)) (C * m ^ 3 * √(ε * κ) + w648824.v670591 sc 7)
    (fun g' => w434411 N₁ hN₁ hN₁' (fun β => ζ ((g', β.1), β.2)) (fun β => hζ _))
  have hT := sc.w487912
  have w404670 : 0 ≤ sc.T := by linarith
  have w735590 : 0 < sc.T := by linarith
  have w857782 : 1 ≤ sc.T := by linarith
  have w169478 : 1 ≤ κ := by rw [hκ]; exact Nat.ceil_pos.mpr (by positivity)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have w153385 : (1 : ℝ) ≤ κ := by exact_mod_cast w169478
  have w417284 : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
  have w775561 : (Fintype.card (w049437 G κ m) : ℝ) = Fintype.card G * κ * (m + 1) := by
    simp only [w049437, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = √(Fintype.card (w049437 G κ m) : ℝ) := ⟨_, rfl⟩
  rw [← hP] at h1 ⊢
  have w293533 : (1 : ℝ) ≤ m + 1 := le_add_of_nonneg_left (Nat.cast_nonneg m)
  have w428159 : (1 : ℝ) ≤ κ * (m + 1) := one_le_mul_of_one_le_of_one_le w153385 w293533
  have hM1 : (1 : ℝ) ≤ Fintype.card (w049437 G κ m) := by
    rw [w775561]; exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le w417284 w153385) w293533
  have hP1 : 1 ≤ P := by
    rw [hP, show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hM1
  have hP0 : 0 ≤ P := by linarith
  have w347809 : √(Fintype.card G : ℝ) ≤ P := by
    rw [hP]; apply Real.sqrt_le_sqrt; rw [w775561, mul_assoc]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) w428159
  have w820070 : √(Fintype.card G : ℝ) * √(ε * κ) ≤ √ε * P := by
    rw [hP, ← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul hε.le]
    apply Real.sqrt_le_sqrt
    rw [w775561]
    have h0 : 0 ≤ ε * (Fintype.card G * κ) := by positivity
    calc (Fintype.card G : ℝ) * (ε * κ) = ε * (Fintype.card G * κ) * 1 := by ring
      _ ≤ ε * (Fintype.card G * κ) * (m + 1) := mul_le_mul_of_nonneg_left w293533 h0
      _ = ε * (Fintype.card G * κ * (m + 1)) := by ring
  have w671926 : 0 ≤ (C : ℝ) * m ^ 3 := by positivity
  have hB1 : √(Fintype.card G : ℝ) * ((C : ℝ) * m ^ 3 * √(ε * κ)) ≤ (C : ℝ) * m ^ 3 * √ε * P := by
    calc √(Fintype.card G : ℝ) * ((C : ℝ) * m ^ 3 * √(ε * κ))
        = (C : ℝ) * m ^ 3 * (√(Fintype.card G : ℝ) * √(ε * κ)) := by ring
      _ ≤ (C : ℝ) * m ^ 3 * (√ε * P) := mul_le_mul_of_nonneg_left w820070 w671926
      _ = (C : ℝ) * m ^ 3 * √ε * P := by ring
  have : Nonempty ↥𝓔 := w608516.to_subtype
  obtain ⟨w926895, -, -, w400209, -⟩ := w357961.w080701.w945056 (∀ α, ZMod (q α)) ∅
  obtain ⟨E2, -, -, w238992, -⟩ := w357961.w080701.w945056 ((∀ α, ZMod (q α)) × (G → w799124 𝓔 N)) ∅
  have w887447 : w001460 0 S = 0 := by
    simp [w001460, Real.zero_rpow (show (3 : ℝ) / 4 ≠ 0 by norm_num)]
  have he0 : 0 ≤ e := by
    have := w197903 none w926895 w926895 w400209 w400209 0 le_rfl zero_le_one
      (w357961.w080701.w063112.w030168 fun o h => h rfl).le
    rw [w887447, dist_self, mul_zero, add_zero] at this
    exact this
  have w116903 : 0 ≤ o := by
    obtain ⟨u, -, hu⟩ := w041158 none w926895 w400209
    exact dist_nonneg.trans hu
  have w522544 : 0 ≤ δ' := by
    have := (hx none).2 (fun o => (E2 o).1) (fun o => (E2 o).2) w238992
    have h0 : 0 ≤ δ' * P := by rw [hP]; exact dist_nonneg.trans this
    by_contra hneg
    exact absurd h0 (not_le.mpr (mul_neg_of_neg_of_pos (lt_of_not_ge hneg) (lt_of_lt_of_le one_pos hP1)))
  have w577607 : 0 ≤ w648824.v670591 sc 7 := Real.rpow_nonneg w404670 _
  obtain ⟨w041374, w503436⟩ := w978995 sc g i₀ hϖ w106278.1.2
  have w131202 : 0 < ϖ := by exact_mod_cast w041374
  have w167635 : v477383.w318935 (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by norm_num, fun v => by simp⟩
  have hz : ∀ i : Fin 3, v477383.v974137 (w889322.smul (w364621 (w071925 i)) (x (w071925 i))) S (4 * max Λ 0) (4 * e) := by
    intro i
    refine v477383.w132258 (v477383.w171939 _ (w197903 _)) ?_ ?_
    · have h4 := w956413 (w071925 i)
      have hc0 : (0 : ℝ) ≤ (w364621 (w071925 i) : ℝ) := NNReal.coe_nonneg _
      calc ((w364621 (w071925 i) : ℝ≥0) : ℝ) * Λ ≤ (w364621 (w071925 i) : ℝ) * max Λ 0 :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) hc0
        _ ≤ 4 * max Λ 0 := mul_le_mul_of_nonneg_right h4 (le_max_right _ _)
    · exact mul_le_mul_of_nonneg_right (w956413 _) he0
  have w459568 := v477383.w361056 w999859 w167635 (by norm_num) w131202 Rx
    (z := fun i => w889322.smul (w364621 (w071925 i)) (x (w071925 i))) hz
  have hM := v477383.w171939 3 w459568
  have w595136 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨w836062, w351924⟩ : ∃ w836062 : ℝ, w836062 = ((Fintype.card (w049437 G κ m) * N₁ : ℕ) : ℝ) / N := ⟨_, rfl⟩
  have w227470 : 0 ≤ w836062 := by rw [w351924]; positivity
  have w104434 : ((Fintype.card (w049437 G κ m) * N₁ : ℕ) : ℝ) ≤ w836062 * N := by rw [w351924]; exact (div_mul_cancel₀ _ w595136.ne').ge
  have w539295 : w836062 ≤ 2 / sc.T := by
    rw [w351924, div_le_div_iff₀ w595136 w735590]
    push_cast
    rw [w775561]
    have a1 : (κ : ℝ) * m ≤ ((κ : ℝ) * m) ^ C := le_self_pow₀ (one_le_mul_of_one_le_of_one_le w153385 hm1) (by omega)
    have a2 : (1 : ℝ) ≤ (C : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast (show 1 ≤ C by omega))
    have a3 : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ w857782 hc
    have w560602 : (N₁ : ℝ) * (κ * m) * sc.T ^ 2 ≤ N₁ * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c := by
      calc (N₁ : ℝ) * (κ * m) * sc.T ^ 2 = N₁ * 1 * (κ * m) * sc.T ^ 2 := by ring
        _ ≤ N₁ * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c := by gcongr
    have w531508 : (m : ℝ) + 1 ≤ 2 * m := by linarith
    calc (Fintype.card G : ℝ) * κ * (m + 1) * N₁ * sc.T ≤ sc.T * κ * (2 * m) * N₁ * sc.T := by gcongr
      _ = 2 * ((N₁ : ℝ) * (κ * m) * sc.T ^ 2) := by ring
      _ ≤ 2 * N := by linarith
  have w843358 : w836062 ≤ 1 := w539295.trans (by rw [div_le_one w735590]; linarith)
  have w069565 := w084408 (N := N) (N₁ := N₁) 𝓔 q w104434
  have hact : ∀ d : w049437 G κ m → ZMod N₁,
      Function.Bijective fun a : (∀ α, ZMod (q α)) => w961946 (q := fun _ => N₁) a d := by
    intro d
    have : (fun a : (∀ α, ZMod (q α)) => w961946 (q := fun _ => N₁) a d) =
        fun a => a + fun α => (((d α).val : ℕ) : ZMod (q α)) := by
      funext a α; rfl
    rw [this]; exact (Equiv.addRight _).bijective
  have h3 := v477383.w544287 (w647265 := w961946 (q := fun _ => N₁)) h1 h2 hact w227470 w843358
    (by convert w069565 using 4) hM
  have w349498 : 4 * max Λ 0 * w001460 w836062 S ≤ 8 * w648824.v670591 sc 7 := w522210 hT w227470 w539295 hS hΛ
  refine v477383.w879698 h3 ?_
  have w532320 : 0 ≤ w001460 w836062 S := Real.sqrt_nonneg _
  have f2 : √(Fintype.card G : ℝ) * w648824.v670591 sc 7 ≤ w648824.v670591 sc 7 * P :=
    (mul_le_mul_of_nonneg_right w347809 w577607).trans_eq (mul_comm _ _)
  have w207706 : e ≤ e * P := le_mul_of_one_le_right he0 hP1
  have w816711 : w648824.v670591 sc 7 ≤ w648824.v670591 sc 7 * P := le_mul_of_one_le_right w577607 hP1
  have w211589 : 0 ≤ √ε := Real.sqrt_nonneg _
  have g1 : 0 ≤ (C₁ : ℝ) * ((C : ℝ) * m ^ 3 * √ε) * P := by positivity
  have g2 : 0 ≤ (C₁ : ℝ) * e * P := by positivity
  have w731638 : 0 ≤ δ' * P := mul_nonneg w522544 hP0
  have w969539 : 0 ≤ o * P := mul_nonneg w116903 hP0
  have w120277 : 0 ≤ (C : ℝ) * m ^ 3 * √ε * P := by positivity
  have w393090 : 0 ≤ e * P := mul_nonneg he0 hP0
  have w002667 : 0 ≤ w648824.v670591 sc 7 * P := mul_nonneg w577607 hP0
  push_cast
  linarith only [hB1, f2, w207706, w816711, w503436, w349498, g1, g2, w731638, w969539, w120277, w393090, w002667]

end w920300.v193216
