module

public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769
public import P.M86618
public import P.M33401
public import P.M67785
public import P.M14285
public import P.M32336

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w948406

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498

open Classical

theorem w331182 {Θ T : ℝ} {c : ℕ} (hΘ : 1 ≤ Θ) (hc : 1000 ≤ c) (w462571 : Θ ^ c ≤ T) :
    Θ ≤ T ^ (1 / 1000 : ℝ) := by
  have h0 : (0 : ℝ) ≤ Θ := by linarith
  have hc' : (1000 : ℝ) ≤ c := by exact_mod_cast hc
  calc Θ = Θ ^ (1 : ℝ) := (Real.rpow_one Θ).symm
    _ ≤ Θ ^ ((c : ℝ) * (1 / 1000)) := Real.rpow_le_rpow_of_exponent_le hΘ (by linarith)
    _ = (Θ ^ c) ^ (1 / 1000 : ℝ) := by rw [Real.rpow_mul h0, Real.rpow_natCast]
    _ ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (pow_nonneg h0 c) w462571 (by norm_num)

theorem w354040 {Θ T a : ℝ} {c : ℕ} (hΘ : 1 ≤ Θ) (w462571 : Θ ^ c ≤ T) (ha : 3 * a ≤ c) :
    T ^ (-(1 / 3 : ℝ)) ≤ Θ ^ (-a) := by
  have h0 : (0 : ℝ) ≤ Θ := by linarith
  have hpos : 0 < Θ ^ ((c : ℝ) * (1 / 3)) := Real.rpow_pos_of_pos (by linarith) _
  have hle : Θ ^ ((c : ℝ) * (1 / 3)) ≤ T ^ (1 / 3 : ℝ) := by
    rw [Real.rpow_mul h0, Real.rpow_natCast]
    exact Real.rpow_le_rpow (pow_nonneg h0 c) w462571 (by norm_num)
  have w404670 : 0 ≤ T := le_trans (pow_nonneg h0 c) w462571
  calc T ^ (-(1 / 3 : ℝ)) = (T ^ (1 / 3 : ℝ))⁻¹ := Real.rpow_neg w404670 _
    _ ≤ (Θ ^ ((c : ℝ) * (1 / 3)))⁻¹ := inv_anti₀ hpos hle
    _ = Θ ^ (-((c : ℝ) * (1 / 3))) := (Real.rpow_neg h0 _).symm
    _ ≤ Θ ^ (-a) := Real.rpow_le_rpow_of_exponent_le hΘ (by linarith)

theorem w308437 (hH : w416668) (hT : w920300.v193216.w103517) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ C₀ : ℝ, ∀ C : ℝ, C₀ ≤ C →
    ∀ A : ℝ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : w178017) (sc : w816080) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (w007812 : ℕ) (D R o ε U δ : ℝ),
    w665743.w864537 ce c B x sc h → v274379 c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → w211475 η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ w007812 →
    (w007812 : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ S : w908784 w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
      w648824.w974681 sc (fun α : σ₀ × Fin (r + 1) => (w476590 r (g α.1) α.2).w321324 h η)
        (w748150 r S.st.y q' (Real.toNNReal (2 / 5 * h)) w007812) (3 * sc.n * Real.log sc.Y) (U - C * sc.n - c * Real.log sc.T)
        (C * δ + C * r ^ 2 * o + Θ ^ (-A)) := by
  obtain ⟨w748458, hU⟩ := w444494.w695900 hH hT
  refine ⟨max w748458 20, fun ce hce => ?_⟩
  obtain ⟨w420320, hU⟩ := hU ce (le_of_max_le_left hce)
  obtain ⟨w879939, hE⟩ := w444494.w454664 hH ce
  refine ⟨max w420320 0, fun C hC A => ?_⟩
  obtain ⟨w441057, hU⟩ := hU C (le_of_max_le_left hC) (A + 1)
  refine ⟨max (max w441057 w879939) (2500 + ⌈3 * |A| + 3⌉₊), fun c hc => ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ w007812 D R o ε U δ w978939 w878374 h1r hrm hmn w531083 w458178 w387727 w985840 hlq hq' w569335 w424376
    hε0 w316566 hD0 hD1 hR1 w713276 w116903 w122121 w522544 w721042 w315701 S
  have w819175 : 0 ≤ C := le_trans (le_max_right _ _) hC
  have hcU : w441057 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have w613851 : w879939 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have w133564 : 2500 + ⌈3 * |A| + 3⌉₊ ≤ c := le_trans (le_max_right _ _) hc
  have w651490 : 2500 ≤ c := le_trans (Nat.le_add_right _ _) w133564
  have w970366 : 3 * |A| + 3 ≤ (c : ℝ) := by
    have h1 : (3 * |A| + 3 : ℝ) ≤ (⌈3 * |A| + 3⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((2500 + ⌈3 * |A| + 3⌉₊ : ℕ) : ℝ) ≤ c := by exact_mod_cast w133564
    push_cast at h2
    linarith
  have w219738 : 20 ≤ ce := le_trans (le_max_right _ _) hce
  have w285456 : 100 ≤ Θ := w878374.ge
  have w650868 : 1 ≤ Θ := by linarith
  have w462571 : Θ ^ c ≤ sc.T := w878374.pow_le
  have w671688 : Θ ≤ sc.T := le_trans (le_self_pow₀ w650868 (by omega)) w462571
  have w857782 : 1 ≤ sc.T := by linarith
  have w404670 : 0 < sc.T := by linarith
  have w451351 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := w331182 w650868 (by omega) w462571
  have hTi : w648824.w841544 sc := by
    refine ⟨?_, le_trans w878374.w370372 w451351, ?_⟩
    · calc (10 : ℝ) ^ 5000 = 100 ^ 2500 := by rw [show (5000 : ℕ) = 2 * 2500 by norm_num, pow_mul]; norm_num
        _ ≤ Θ ^ 2500 := pow_le_pow_left₀ (by norm_num) w285456 _
        _ ≤ Θ ^ c := pow_le_pow_right₀ w650868 w651490
        _ ≤ sc.T := w462571
    · rw [w978939.w314360, show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg w404670.le, Real.rpow_natCast]
      exact inv_anti₀ (pow_pos w404670 _) (pow_le_pow_right₀ w857782 w219738)
  have hσ : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans w878374.names w451351
  have w154330 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w203211 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
  intro Q _ hQq w669174 J
  have w694074 : ∀ α, (q' : ℝ) * sc.T ^ 10 ≤ Q α := hQq
  haveI : Nonempty (σ₀ × Fin (r + 1)) := by
    obtain ⟨a⟩ := w713276
    exact ⟨(a, 0)⟩
  obtain ⟨α₀, -, hα₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty Q
  set K : ℕ := ⌈sc.T ^ 4⌉₊ with hK
  have w216720 : sc.T ^ 4 ≤ (K : ℝ) := Nat.le_ceil _
  have hK2 : (K : ℝ) ≤ 2 * sc.T ^ 4 := by
    have := Nat.ceil_lt_add_one (pow_nonneg w404670.le 4)
    have h1 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ w857782
    rw [← hK] at this
    linarith
  have hK1 : (1 : ℝ) ≤ K := le_trans (one_le_pow₀ w857782) w216720
  set Q₀ : ℕ := Finset.univ.sup Q * K with w686030
  have w312632 : (0 : ℝ) < Q α₀ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α₀))
  have w759585 : (Q₀ : ℝ) = Q α₀ * K := by rw [w686030, hα₀]; push_cast; ring
  have w457982 : (Q α₀ : ℝ) ≤ Q₀ := by rw [w759585]; nlinarith
  have w359129 : (0 : ℝ) < Q₀ := lt_of_lt_of_le w312632 w457982
  haveI : NeZero Q₀ := ⟨by
    intro h0
    rw [h0] at w359129
    simp at w359129⟩
  have w227398 : ∀ α, (Q α : ℝ) * sc.T ^ 4 ≤ Q₀ := by
    intro α
    have h1 : Q α ≤ Finset.univ.sup Q := Finset.le_sup (Finset.mem_univ α)
    have h2 : (Q α : ℝ) ≤ Q α₀ := by rw [← hα₀]; exact_mod_cast h1
    rw [w759585]
    exact mul_le_mul h2 w216720 (pow_nonneg w404670.le 4) w312632.le
  have w938919 : Real.log Q₀ ≤ U - C * sc.n - c * Real.log sc.T + 5 * Real.log sc.T := by
    rw [w759585, Real.log_mul w312632.ne' (by linarith)]
    have h1 := (w669174 α₀).2
    have h2 : Real.log (K : ℝ) ≤ Real.log (2 * sc.T ^ 4) := Real.log_le_log (by linarith) hK2
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
    push_cast at h2
    linarith
  have w810225 : Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : 0 ≤ C * sc.n := mul_nonneg w819175 (Nat.cast_nonneg _)
    have h2 : (5 : ℝ) ≤ c := by
      have : (2500 : ℝ) ≤ c := by exact_mod_cast w651490
      linarith
    have h3 : 5 * Real.log sc.T ≤ c * Real.log sc.T := mul_le_mul_of_nonneg_right h2 w154330
    have h4 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg w404670.le _
    linarith
  have w074588 : (q' : ℝ) * sc.T ^ 10 ≤ Q₀ := le_trans (w694074 α₀) w457982
  have w787671 : 3 * sc.n * Real.log sc.Y ≤ Real.log Q₀ :=
    le_trans (w669174 α₀).1 (Real.log_le_log w312632 w457982)
  have w957931 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ w857782
  have w944487 : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
  have w939269 : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ Q₀ := by
    exact le_trans hq' (le_trans (le_mul_of_one_le_right w944487 w957931) w074588)
  obtain ⟨J₀⟩ := hE c w613851 Θ B x w sc h η m r σ₀ g w978939 w878374 h1r hrm hmn w531083 w458178 w387727 hTi Q₀ w939269 w810225
  have h₀ := hU c hcU Θ B x w sc h η m r σ₀ g q q' w007812 D R o ε U δ w978939 w878374 h1r hrm hmn w531083 w458178 w387727 w985840 hlq hq'
    w569335 w424376 hε0 w316566 hD0 hD1 hR1 w713276 w116903 w122121 w522544 w721042 w315701 hTi S Q₀ w074588 w787671 w938919 J₀
  have hq4 : ∀ α, ((fun _ : σ₀ × Fin (r + 1) => q') α : ℝ) * sc.T ^ 4 ≤ Q α := by
    intro α
    have h1 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ w857782 (by norm_num)
    exact le_trans (mul_le_mul_of_nonneg_left h1 w944487) (w694074 α)
  have hd := w648824.w975252 (Q₀ := fun _ : σ₀ × Fin (r + 1) => Q₀) (Q := Q) hTi hσ
    (w748150 r S.st.y q' (Real.toNNReal (2 / 5 * h)) w007812) (fun _ => w810225) J₀ h₀ hq4 (fun α => w227398 α) J
  refine v477383.w879698 hd ?_
  have he : w648824.v670591 sc 1 ≤ Θ ^ (-(A + 1)) := by
    have : w648824.v670591 sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by simp [w648824.v670591]
    rw [this]
    exact w354040 w650868 w462571 (by have := le_abs_self A; linarith)
  have hA : Θ ^ (-(A + 1)) ≤ Θ ^ (-A) / 100 := by
    rw [show -(A + 1) = -A + -1 by ring, Real.rpow_add (by linarith), Real.rpow_neg_one]
    have h1 : 0 ≤ Θ ^ (-A) := Real.rpow_nonneg (by linarith) _
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) w285456) h1
  have hs : 0 ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) := Real.sqrt_nonneg _
  have h1 : 0 ≤ Θ ^ (-A) := Real.rpow_nonneg (by linarith) _
  exact mul_le_mul_of_nonneg_right (by linarith) hs

end w920300.v599355.w948406
