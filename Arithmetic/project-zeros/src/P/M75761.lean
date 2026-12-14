module

public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769
public import P.M86618
public import P.M00314
public import P.M06181
public import P.M17051
public import P.M18009
public import P.M94480
public import P.M88703
public import P.M59365
public import P.M97304
public import P.M89178
public import P.M02033
public import P.M35374

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w948406

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498 w920300.v193216.w467935

open Classical

set_option maxHeartbeats 800000 in
theorem w870347 (hH : w416668) (hT : w920300.v193216.w103517) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ C₀ : ℝ, ∀ C : ℝ, C₀ ≤ C →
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
      ∃ ζ : ∀ α : σ₀ × Fin (r + 1), w551197 w sc q' ((w476590 r (g α.1) α.2).w321324 h η),
        (∀ α, w648824.w464626 (ζ α)) ∧
        w623087 (w748150 r S.st.y q' (Real.toNNReal (2 / 5 * h)) w007812) (w889322.v361912 fun α => (ζ α).tow889322)
          ((C * ε + C * r ^ 2 * o + Θ ^ (-A)) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨w344823, hI⟩ := w248216.w072320 hH hT
  obtain ⟨w308147, hF⟩ := w594127.w016387.w825736 hH
  obtain ⟨C₄, w538917, hK⟩ := w952985.w402183
  refine ⟨max (max w344823 w308147) 20, fun ce hce => ?_⟩
  have w219738 : 20 ≤ ce := by omega
  obtain ⟨cF, hF⟩ := hF ce (by omega)
  refine ⟨2 * C₄, fun C hC A => ?_⟩
  obtain ⟨w151872, hI⟩ := hI ce (by omega) (A + 1)
  obtain ⟨w067778, hK⟩ := hK C (by linarith) ce
  refine ⟨max (max w151872 cF) (max w067778 (⌈C⌉₊ + ⌈2 * |A|⌉₊ + 6000)), fun c hc => ?_⟩
  have w906234 : w151872 ≤ c := by omega
  have hcF : cF ≤ c := by omega
  have w982931 : w067778 ≤ c := by omega
  have w536415 : ⌈C⌉₊ + ⌈2 * |A|⌉₊ + 6000 ≤ c := by omega
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ w007812 D R o ε U δ hS hSt hr1 hrm hmn w531083 w458178 w387727 w985840 hlq hq'
    w569335 w424376 hε0 w316566 hD0 hD1 hR1 w713276 w116903 w122121 hδ w721042 w315701 S
  have w190810 : C ≤ c := by
    have h1 : C ≤ ⌈C⌉₊ := Nat.le_ceil C
    have h2 : ((⌈C⌉₊ : ℕ) : ℝ) ≤ c := by exact_mod_cast (show ⌈C⌉₊ ≤ c by omega)
    linarith
  have w539986 : 2 * A + 2 ≤ c := by
    have h1 : 2 * |A| ≤ ⌈2 * |A|⌉₊ := Nat.le_ceil _
    have h2 : ((⌈2 * |A|⌉₊ : ℕ) : ℝ) + 6000 ≤ c := by
      exact_mod_cast (show ⌈2 * |A|⌉₊ + 6000 ≤ c by omega)
    have h3 : A ≤ |A| := le_abs_self A
    linarith
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have w857782 : 1 ≤ sc.T := by linarith
  have w285456 : (100 : ℝ) ≤ Θ := hSt.ge
  have w423507 : 0 < Θ := by linarith
  have w650868 : 1 ≤ Θ := by linarith
  have w671688 : ∀ y : ℝ, y ≤ c → Θ ^ y ≤ sc.T := fun y hy =>
    (Real.rpow_le_rpow_of_exponent_le w650868 hy).trans (by rw [Real.rpow_natCast]; exact hSt.pow_le)
  have hS2 : Θ ^ (3 : ℕ) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h1 : Θ ^ ((c : ℝ) * (1 / 2000)) ≤ sc.T ^ (1 / 2000 : ℝ) := by
      rw [Real.rpow_mul w423507.le, Real.rpow_natCast]
      exact Real.rpow_le_rpow (by positivity) hSt.pow_le (by norm_num)
    have h2 : (6000 : ℝ) ≤ c := by exact_mod_cast (show 6000 ≤ c by omega)
    calc Θ ^ (3 : ℕ) = Θ ^ (3 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
      _ ≤ Θ ^ ((c : ℝ) * (1 / 2000)) := Real.rpow_le_rpow_of_exponent_le w650868 (by linarith)
      _ ≤ _ := h1
  have hL : sc.T ^ (1 / 1000 : ℝ) = (sc.T ^ (1 / 2000 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
    norm_num
  generalize w500255 : sc.T ^ (1 / 2000 : ℝ) = w649985 at hS2 hL
  have w134156 : (10 : ℝ) ^ 6 ≤ Θ ^ 3 := by
    calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
      _ ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) w285456 3
  have w097949 : (10 : ℝ) ^ 6 ≤ w649985 := w134156.trans hS2
  have w850068 : Θ ≤ w649985 := (le_self_pow₀ w650868 (by norm_num)).trans hS2
  have w608064 : (10 : ℝ) ^ 6 * w649985 ≤ w649985 ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right w097949 (by linarith)
  have w313478 : 2 * Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [hL]
    linarith
  have w420806 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have w309707 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have w889606 : w648824.w841544 sc := by
    refine ⟨?_, ?_, ?_⟩
    · calc (10 : ℝ) ^ 5000 = 100 ^ 2500 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
        _ ≤ 100 ^ c := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ Θ ^ c := pow_le_pow_left₀ (by norm_num) w285456 c
        _ ≤ sc.T := hSt.pow_le
    · linarith [hSt.w370372]
    · rw [hS.w314360, Real.rpow_neg w404670.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 w219738)

  have w179308 : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ w857782 (by omega)
  have w767044 : 0 < h := lt_of_lt_of_le (by positivity) (w179308.trans hS.w712866)
  have w944431 : 100 * sc.T ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right w879478 w404670.le
  have w112154 : 100 * sc.T ≤ h := by linarith [hS.w712866]
  have hϖ : ((Real.toNNReal (2 / 5 * h) : ℝ≥0) : ℝ) = 2 / 5 * h := Real.coe_toNNReal _ (by positivity)
  have w041374 : 0 < Real.toNNReal (2 / 5 * h) := Real.toNNReal_pos.mpr (by positivity)
  have w306346 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le (by linarith) w857782
  have w206306 : 1 ≤ sc.lo := le_trans (one_le_pow₀ w306346) hS.w406919
  have w722820 : 1 ≤ sc.Y := w206306.trans sc.w498222
  have w693152 : sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q' :=
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ w722820 (by omega)) (by positivity)) hq'
  have w492324 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have w480655 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have w402867 : (q' : ℝ) ≤ q := by
    have h1 : (1 : ℝ) ≤ 3 ^ r * (r + 1) * sc.T ^ 10 := by
      have h3 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
      have h4 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h3 h4) (one_le_pow₀ w857782)
    calc (q' : ℝ) = q' * 1 := by ring
      _ ≤ q' * (3 ^ r * (r + 1) * sc.T ^ 10) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = q' * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
      _ ≤ q := w985840
  have w935813 : Real.log q' ≤ Real.log q := Real.log_le_log (by linarith) w402867
  have w305607 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := hlq.trans w309707
  have w611766 : Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) := w935813.trans w305607
  have w879427 : Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have w098729 : Real.log q ≤ sc.T := w305607.trans w420806
  have w515841 : Real.log q' ≤ sc.T := w611766.trans w420806
  obtain ⟨Q, w880091⟩ : ∃ Q : ℕ, Q = q * ⌈sc.T⌉₊ ^ 10 := ⟨_, rfl⟩
  have w271772 : 0 < ⌈sc.T⌉₊ := Nat.ceil_pos.mpr w404670
  haveI : NeZero Q := ⟨by rw [w880091]; exact mul_ne_zero (NeZero.ne q) (pow_ne_zero _ w271772.ne')⟩
  have hc0 : (0 : ℝ) < ⌈sc.T⌉₊ := by exact_mod_cast w271772
  have w412713 : (Q : ℝ) = q * (⌈sc.T⌉₊ : ℝ) ^ 10 := by rw [w880091]; push_cast; ring
  have w029441 : sc.T ≤ (⌈sc.T⌉₊ : ℝ) := Nat.le_ceil _
  have w417435 : (⌈sc.T⌉₊ : ℝ) ≤ 2 * sc.T := by
    have := Nat.ceil_lt_add_one w404670.le
    linarith
  have hQ : (q : ℝ) * sc.T ^ 10 ≤ Q := by
    rw [w412713]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w404670.le w029441 10) (by linarith)
  have w826017 : (q' : ℝ) ≤ Q := by
    have : (q : ℝ) ≤ q * sc.T ^ 10 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ w857782)
    linarith
  have w353897 : 2 * sc.T ≤ sc.T ^ 2 := by linarith
  have w846386 : Real.log (⌈sc.T⌉₊ : ℝ) ≤ 4000 * w649985 := by
    have h1 := Real.log_le_rpow_div hc0.le (by norm_num : (0 : ℝ) < 1 / 4000)
    have h2 : (⌈sc.T⌉₊ : ℝ) ^ (1 / 4000 : ℝ) ≤ (sc.T ^ 2) ^ (1 / 4000 : ℝ) :=
      Real.rpow_le_rpow hc0.le (by linarith) (by norm_num)
    have h3 : (sc.T ^ 2) ^ (1 / 4000 : ℝ) = w649985 := by
      rw [← w500255, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
      norm_num
    rw [h3] at h2
    have h4 : (⌈sc.T⌉₊ : ℝ) ^ (1 / 4000 : ℝ) / (1 / 4000) = 4000 * (⌈sc.T⌉₊ : ℝ) ^ (1 / 4000 : ℝ) := by ring
    linarith
  have w119461 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [w412713, Real.log_mul (by positivity) (by positivity), Real.log_pow, hL]
    push_cast
    linarith [w608064, hlq, w850068, w846386, w097949]
  have w575139 : Real.log Q ≤ sc.T := w119461.trans w420806
  have w417284 : 100 ≤ sc.G := by linarith [sc.w935568]
  have w739744 : h ≤ sc.G := by
    have h1 : h ≤ h * sc.T := le_mul_of_one_le_right w767044.le w857782
    have h2 : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ w306346 (by omega)
    linarith [hS.w919198]
  obtain ⟨R₀, w218164⟩ : ∃ R₀ : ℕ, R₀ = ⌈2 / 5 * h * sc.G ^ 2⌉₊ := ⟨_, rfl⟩
  have w488907 : 2 / 5 * h * sc.G ^ 2 ≤ R₀ := by rw [w218164]; exact Nat.le_ceil _
  have w028032 : (R₀ : ℝ) ≤ sc.G ^ 4 := by
    have h1 : (R₀ : ℝ) < 2 / 5 * h * sc.G ^ 2 + 1 := by
      rw [w218164]
      exact Nat.ceil_lt_add_one (by positivity)
    have h2 : h * sc.G ^ 2 ≤ sc.G ^ 3 := by
      calc h * sc.G ^ 2 ≤ sc.G * sc.G ^ 2 := mul_le_mul_of_nonneg_right w739744 (sq_nonneg _)
        _ = sc.G ^ 3 := by ring
    have h3 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ (by linarith)
    have h4 : 2 * sc.G ^ 3 ≤ sc.G ^ 4 := by
      calc 2 * sc.G ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = sc.G ^ 4 := by ring
    linarith
  have w568529 : 1 ≤ Fintype.card σ₀ := Fintype.card_pos_iff.mpr w713276
  have w181890 : w007812 ≤ Fintype.card σ₀ * R₀ := by
    have h1 : Θ ^ C ≤ sc.G ^ 2 := by
      have h4 := w671688 C w190810
      have h5 : sc.G ≤ sc.G ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
      linarith [sc.w935568]
    have h2 : (w007812 : ℝ) ≤ R₀ := by
      calc (w007812 : ℝ) ≤ 2 / 5 * h * Θ ^ C := w424376
        _ ≤ 2 / 5 * h * sc.G ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ R₀ := w488907
    have h3 : w007812 ≤ R₀ := by exact_mod_cast h2
    exact h3.trans (Nat.le_mul_of_pos_left R₀ w568529)
  have w383336 : ∀ a, (w189047.w225257 (g a)).v364617 m 0 (w355499 η) := fun a =>
    w431443.w726423 w458178 (fun k => w531083.1 a k) (fun k => w531083.2 a k)
  have w918902 : ∀ α : σ₀ × Fin (r + 1), (w476590 r (g α.1) α.2).v364617 m 0 (w355499 η) := fun α =>
    w431443.w717778 w458178 hr1 (fun k => w531083.1 α.1 k) (fun k => w531083.2 α.1 k) α.2
  have hFc := hF c hcF Θ B x w sc h η (Fintype.card (σ₀ × Fin (r + 1))) m q' hS hSt hmn w693152
  have J : ∀ a, w.w514595 sc q ((w189047.w225257 (g a)).w321324 h η) := fun a =>
    Classical.choice ((hFc _ (w383336 a)).2 q w402867 w098729)
  have w755196 : ∀ a, w.w514595 sc Q ((w189047.w225257 (g a)).w321324 h η) := fun a =>
    Classical.choice ((hFc _ (w383336 a)).2 Q w826017 w575139)
  have J₀ : ∀ α : σ₀ × Fin (r + 1), w.w514595 sc q' ((w476590 r (g α.1) α.2).w321324 h η) := fun α =>
    Classical.choice ((hFc _ (w918902 α)).2 q' le_rfl w515841)
  have w759487 := w431443.w972311 S.st w889606 w305607 hQ w119461 w755196 J
  obtain ⟨w790517, heI⟩ : ∃ e : ℝ, e = ε * Real.sqrt (Fintype.card σ₀) + 2 / sc.T * Real.sqrt (Fintype.card σ₀) :=
    ⟨_, rfl⟩
  rw [← heI] at w759487
  have w466749 : 0 ≤ w790517 := by
    rw [heI]
    exact add_nonneg (mul_nonneg hε0 (Real.sqrt_nonneg _))
      (mul_nonneg (div_nonneg (by norm_num) w404670.le) (Real.sqrt_nonneg _))
  have hrows := w431443.w033569 r w466749 w759487
  have w351557 : ∀ v : Option ℤ, ((w920300.Filter.w364621 v : ℝ≥0) : ℝ) ≤ 4 := by
    intro v
    rcases v with _ | u <;> simp [w920300.Filter.w364621] <;> norm_num
  have w877074 : 0 ≤ (r : ℝ) * Real.sqrt (r + 1) * w790517 :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg r) (Real.sqrt_nonneg _)) w466749
  have w833458 : ∀ i : Fin 3, w623087 (w889322.smul (w920300.Filter.w364621 (w920300.Filter.w071925 i))
        (v173046.v493246 (fun _ : σ₀ × Fin (r + 1) => q') (w920300.Filter.w071925 i) 0 (w255945 r S.st.y)))
      (w889322.smul (w920300.Filter.w364621 (w920300.Filter.w071925 i))
        (v173046.v493246 (fun _ : σ₀ × Fin (r + 1) => q') (w920300.Filter.w071925 i) 0
          (w255945 r (w889322.v361912 fun a => (J a).tow223076.tow889322))))
      (4 * (r * Real.sqrt (r + 1) * w790517)) := fun i =>
    w649958 (w623087.smul _ (v173046.w074270 (q' := fun _ : σ₀ × Fin (r + 1) => q') _ 0 hrows))
      (mul_le_mul_of_nonneg_right (w351557 _) w877074)
  have w167635 : w318935 (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by norm_num, fun v => by simp⟩
  have w844436 : U ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := Real.rpow_nonneg w404670.le (1 / 1000 : ℝ)
    linarith
  have w041158 := fun v => hK c w982931 Θ B x w sc h η m r σ₀ g q q' w007812 D R o ε U δ hS hSt hr1 hrm hmn w531083 w985840 hlq
    w569335 w424376 hD0 hD1 hR1 w713276 w116903 w122121 hδ w844436 S v
  have h1 : w623087 (w920300.Filter.w966174 (Real.toNNReal (2 / 5 * h)) w007812 fun v =>
        v173046.v493246 (fun _ : σ₀ × Fin (r + 1) => q') v 0 (w255945 r S.st.y))
      (w920300.Filter.w966174 (Real.toNNReal (2 / 5 * h)) (Fintype.card σ₀ * R₀) fun v =>
        v173046.v493246 (fun _ : σ₀ × Fin (r + 1) => q') v 0 (w255945 r S.st.y))
      (3 * (4 * (C₄ * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) + 4 / (2 / 5 * h))) := by
    have h0 := w623087.smul 3 (w046047 w920300.Filter.w999859 w167635 (by norm_num) w041374 w181890
      (fun i => w889322.smul (w920300.Filter.w364621 (w920300.Filter.w071925 i))
        (v173046.v493246 (fun _ : σ₀ × Fin (r + 1) => q') (w920300.Filter.w071925 i) 0 (w255945 r S.st.y)))
      (fun i => by rw [hϖ]; exact w041158 (w920300.Filter.w071925 i)))
    refine w649958 h0 (le_of_eq ?_)
    rw [hϖ]
    norm_num
  have h2 : w623087 (w920300.Filter.w966174 (Real.toNNReal (2 / 5 * h)) (Fintype.card σ₀ * R₀) fun v =>
        v173046.v493246 (fun _ : σ₀ × Fin (r + 1) => q') v 0 (w255945 r S.st.y))
      (w920300.Filter.w966174 (Real.toNNReal (2 / 5 * h)) (Fintype.card σ₀ * R₀) fun v =>
        v173046.v493246 (fun _ : σ₀ × Fin (r + 1) => q') v 0 (w255945 r (w889322.v361912 fun a => (J a).tow223076.tow889322)))
      (3 * (4 * (r * Real.sqrt (r + 1) * w790517) + 2 / (2 / 5 * h))) := by
    have h0 := w623087.smul 3 (w623087.w482450 w920300.Filter.w999859 w167635 (by norm_num) w041374 (Fintype.card σ₀ * R₀) w833458)
    refine w649958 h0 (le_of_eq ?_)
    rw [hϖ]
    norm_num
  have h3 := hI c w906234 Θ B x w sc h η m r σ₀ g hS hSt hr1 hrm hmn w531083 w889606 w713276 q q' w985840 w879427 hq' J J₀ R₀
    w488907 w028032
  have hch := w503970 h1 (w503970 h2 h3)
  have hr0 : (10 * (r : ℝ≥0)) ≠ 0 := by
    have : (0 : ℝ≥0) < r := by exact_mod_cast hr1
    positivity
  have w387345 := w623087.smul (10 * r : ℝ≥0)⁻¹ hch
  rw [w431443.w602752, inv_mul_cancel₀ hr0, w431443.w580819] at w387345
  have hζ : ∀ α : σ₀ × Fin (r + 1), ∃ ζ : w551197 w sc q' ((w476590 r (g α.1) α.2).w321324 h η),
      ζ.tow889322 = (J₀ α).tow223076.tow889322 ∧ w648824.w464626 ζ := fun α => w648824.w985539 w889606 w611766 (J₀ α)
  choose ζ w664954 w173084 using hζ
  refine ⟨ζ, w173084, ?_⟩
  have hpi : (w889322.v361912 fun α => (ζ α).tow889322) = w889322.v361912 fun α => (J₀ α).tow223076.tow889322 := by
    congr 1
    funext α
    exact w664954 α
  rw [hpi]
  refine w649958 w387345 ?_
  have hM : Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) =
      Real.sqrt (Fintype.card σ₀) * Real.sqrt ((r : ℝ) + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    exact Real.sqrt_mul (Nat.cast_nonneg _) _
  have hs1 : 1 ≤ Real.sqrt (Fintype.card σ₀ : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast w568529)
  have w038255 : 1 ≤ Real.sqrt ((r : ℝ) + 1) := Real.one_le_sqrt.mpr (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
  have w701365 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hu : sc.T ^ (-(9 / 10 : ℝ)) ≤ sc.T ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w737205 : 1 / sc.T ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w327658 : 1 / h ≤ sc.T ^ (-(1 / 2 : ℝ)) :=
    le_trans (one_div_le_one_div_of_le w404670 (by linarith)) w737205
  have w362178 : 0 < Θ ^ A := Real.rpow_pos_of_pos w423507 A
  have hA2 : Θ ^ (A + 1) ≤ sc.T ^ (1 / 2 : ℝ) := by
    have h5 := Real.rpow_le_rpow (by positivity) (w671688 _ w539986) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← Real.rpow_mul w423507.le, show (2 * A + 2) * (1 / 2 : ℝ) = A + 1 by ring] at h5
  have w427030 : Θ ^ (A + 1) = Θ ^ A * Θ := by rw [Real.rpow_add w423507, Real.rpow_one]
  have w848249 : 100 * Θ ^ A ≤ sc.T ^ (1 / 2 : ℝ) := by
    have h5 : 100 * Θ ^ A ≤ Θ ^ A * Θ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left w285456 w362178.le
    linarith
  have hτ : 100 * sc.T ^ (-(1 / 2 : ℝ)) ≤ Θ ^ (-A) := by
    rw [Real.rpow_neg w404670.le, Real.rpow_neg w423507.le]
    have w798747 : 0 < sc.T ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos w404670 _
    calc 100 * (sc.T ^ (1 / 2 : ℝ))⁻¹ = 100 / sc.T ^ (1 / 2 : ℝ) := by ring
      _ ≤ 100 / (100 * Θ ^ A) := div_le_div_of_nonneg_left (by norm_num) (by positivity) w848249
      _ = (Θ ^ A)⁻¹ := by field_simp
  have hv₁ : 100 * Θ ^ (-(A + 1)) ≤ Θ ^ (-A) := by
    rw [show -(A + 1) = -A + (-1) by ring, Real.rpow_add w423507, Real.rpow_neg_one]
    have h5 : Θ⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) w285456
    have w911673 : 0 < Θ ^ (-A) := Real.rpow_pos_of_pos w423507 _
    have h7 : Θ ^ (-A) * Θ⁻¹ ≤ Θ ^ (-A) * (100 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left h5 w911673.le
    linarith
  have w424446 : 0 ≤ Θ ^ (-(A + 1)) := (Real.rpow_pos_of_pos w423507 _).le
  have key := w431443.w575994 (r := (r : ℝ)) (C := C) (C₄ := C₄) (ε := ε) (o := o) (h := h) (T := sc.T)
    (s := Real.sqrt (Fintype.card σ₀)) (t := Real.sqrt ((r : ℝ) + 1)) (u := sc.T ^ (-(9 / 10 : ℝ)))
    (v := Θ ^ (-A)) (v₁ := Θ ^ (-(A + 1))) (τ := sc.T ^ (-(1 / 2 : ℝ))) w701365 w538917 (by linarith) hε0 w116903 hs1 w038255
    w404670 w767044 hu w737205 w327658 hτ hv₁ w424446
  have hcoe : (((10 * (r : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) = (10 * (r : ℝ))⁻¹ := by push_cast; ring
  rw [hcoe, hM, heI]
  refine le_trans (le_of_eq ?_) key
  ring

end w920300.v599355.w948406
