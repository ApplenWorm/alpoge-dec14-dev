module

public import P.M97561
public import P.M69331
public import P.M00699
public import P.M19922
public import P.M59365
public import P.M00916
public import P.M23067
public import P.M05874
public import P.M89714

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w167928.w008885

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

variable {w : w883580.w178017}

def w778611 (N : ℕ) {τ : Type} (q : τ → ℕ) :
    (∀ k : τ × Fin N, ZMod (q k.1)) ≃ (∀ p : Fin N × τ, ZMod (q p.2)) where
  toFun X p := X (p.2, p.1)
  invFun Y k := Y (k.2, k.1)
  left_inv _ := rfl
  right_inv _ := rfl

def w545507 (N : ℕ) {τ : Type} [Fintype τ] [DecidableEq τ] {q : τ → ℕ} [∀ α, NeZero (q α)] (y : w889322 w (Box q)) :
    w889322 w (∀ k : τ × Fin N, ZMod (q k.1)) :=
  v477383.v663963 (w778611 N q) (v477383.w546029 (w778611 N q)) (w486739 N y)

theorem w347968 (N M : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    Real.sqrt (∑ _i : Fin N, (a * Real.sqrt M) ^ 2) = a * Real.sqrt ((M * N : ℕ) : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [show (N : ℝ) * (a ^ 2 * M) = a ^ 2 * ((M * N : ℕ) : ℝ) by push_cast; ring]
  rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

theorem w534737 {Θ : ℝ} (hΘ : 100 ≤ Θ) : (10 : ℝ) ^ 9 * Θ ≤ Θ ^ 7 := by
  have w911673 : (100 : ℝ) ^ 6 ≤ Θ ^ 6 := pow_le_pow_left₀ (by norm_num) hΘ 6
  have h := mul_le_mul_of_nonneg_right w911673 (by linarith : (0 : ℝ) ≤ Θ)
  calc (10 : ℝ) ^ 9 * Θ ≤ 100 ^ 6 * Θ := mul_le_mul_of_nonneg_right (by norm_num) (by linarith)
    _ ≤ Θ ^ 6 * Θ := h
    _ = Θ ^ 7 := by ring

theorem v351515 {n M Θ ε o L : ℝ} (w143865 : 0 ≤ n) (w646646 : 0 ≤ M) (hΘ : 100 ≤ Θ) (hn : n ≤ Θ) (hM : M ≤ Θ)
    (hε0 : 0 ≤ ε) (w316566 : ε ≤ 1) (w116903 : 0 ≤ o) (w122121 : o ≤ 1) (w262360 : 0 ≤ L) (hL : L ≤ Θ) :
    10 * ((Real.sqrt n + ε + 1) * Real.sqrt M + o + 1) * L ≤ Θ ^ 3 := by
  have hsn : Real.sqrt n ≤ Real.sqrt Θ := Real.sqrt_le_sqrt hn
  have w630804 : Real.sqrt M ≤ Real.sqrt Θ := Real.sqrt_le_sqrt hM
  have w839736 : 0 ≤ Real.sqrt M := Real.sqrt_nonneg _
  have w158765 : Real.sqrt Θ * Real.sqrt Θ = Θ := Real.mul_self_sqrt (by linarith)
  have w721684 : 10 ≤ Real.sqrt Θ := by
    rw [show (10 : ℝ) = Real.sqrt (10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hν : (Real.sqrt n + ε + 1) * Real.sqrt M ≤ (Real.sqrt Θ + 2) * Real.sqrt Θ :=
    mul_le_mul (by linarith) w630804 w839736 (by linarith)
  have w536068 : 2 * Real.sqrt Θ + 2 ≤ Θ := by
    have := mul_le_mul_of_nonneg_right w721684 (by linarith : (0 : ℝ) ≤ Real.sqrt Θ)
    linarith
  have hsum : (Real.sqrt n + ε + 1) * Real.sqrt M + o + 1 ≤ 2 * Θ := by
    have : (Real.sqrt Θ + 2) * Real.sqrt Θ = Θ + 2 * Real.sqrt Θ := by rw [add_mul, w158765, mul_comm 2]
    linarith
  have h0 : 0 ≤ (Real.sqrt n + ε + 1) * Real.sqrt M + o + 1 := by positivity
  calc 10 * ((Real.sqrt n + ε + 1) * Real.sqrt M + o + 1) * L ≤ 10 * (2 * Θ) * Θ :=
        mul_le_mul (by linarith) hL w262360 (by linarith)
    _ = 20 * Θ * Θ := by ring
    _ ≤ Θ * Θ * Θ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
        (by linarith)
    _ = Θ ^ 3 := by ring

theorem w488931 {N D h T Θ : ℝ} (hD0 : 0 ≤ D) (w767044 : 0 ≤ h) (w404670 : 0 ≤ T) (w690640 : N ≤ T) (w706330 : D ≤ h * Θ)
    (w004267 : (10 : ℝ) ^ 9 * Θ ≤ T) : N * D ≤ h * T ^ 2 / 10 ^ 9 := by
  rw [le_div_iff₀ (by norm_num)]
  calc N * D * 10 ^ 9 ≤ T * (h * Θ) * 10 ^ 9 :=
        mul_le_mul_of_nonneg_right (mul_le_mul w690640 w706330 hD0 w404670) (by norm_num)
    _ = (T * h) * (10 ^ 9 * Θ) := by ring
    _ ≤ (T * h) * T := mul_le_mul_of_nonneg_left w004267 (mul_nonneg w404670 w767044)
    _ = h * T ^ 2 := by ring

theorem v050269 {h T Θ : ℝ} (w857782 : 1 ≤ T) (hh : T ^ 10 ≤ h) (w646872 : Real.log (h * T) ≤ Θ)
    (w420806 : Real.log T ≤ Θ) (h2 : 2 * Θ ≤ T) : T ^ 5 * Real.log (h * T ^ 2) ≤ h := by
  have w404670 : 0 < T := by linarith
  have w767044 : 0 < h := lt_of_lt_of_le (pow_pos w404670 _) hh
  have w702144 : Real.log (h * T ^ 2) ≤ T := by
    rw [show h * T ^ 2 = (h * T) * T by ring, Real.log_mul (by positivity) w404670.ne']
    linarith
  have w911673 : T ^ 6 ≤ T ^ 10 := pow_le_pow_right₀ w857782 (by norm_num)
  calc T ^ 5 * Real.log (h * T ^ 2) ≤ T ^ 5 * T := mul_le_mul_of_nonneg_left w702144 (by positivity)
    _ = T ^ 6 := by ring
    _ ≤ h := w911673.trans hh

theorem w908444 {w : w883580.w178017} {sc : w816080} {h η : ℝ} {τ : Type} [Fintype τ] [DecidableEq τ] {P : τ → w189047}
    {q : τ → ℕ} [∀ α, NeZero (q α)] {D R o ε : ℝ} (N : ℕ) (s : v568754 w sc h η P q D R o ε) (hε0 : 0 ≤ ε)
    (w458178 : 0 ≤ η) (J : ∀ α, w.w514595 sc (q α) (w858600 h η P α))
    (w365556 : w623087 (w889322.v361912 fun α => (J α).tow223076.tow889322) (w889322.v361912 fun α => (s.ζ α).tow889322)
      (η * Real.sqrt (Fintype.card τ)))
    (X : w131897 → ∀ k : τ × Fin N, ZMod (q k.1)) (hX : w369767 X) :
    dist ((w545507 N s.y).Y X) (w.w300709 N J fun k ω => X ω k) ≤
      (ε + η) * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) := by
  let V : w131897 → Fin N → ∀ α, ZMod (q α) := fun o i α => X o (α, i)
  have hV : w369767 V :=
    w723595 (w018798 N (q := q)) _
      (w723595 (v477383.w546029 (w778611 N q)) X hX)
  have h1 : dist ((w889322.v361912 fun _ : Fin N => s.y).Y V)
      ((w889322.v361912 fun _ : Fin N => w889322.v361912 fun α => (s.ζ α).tow889322).Y V) ≤
        Real.sqrt (∑ _i : Fin N, (ε * Real.sqrt (Fintype.card τ)) ^ 2) :=
    w623087.v361912 (fun _ : Fin N => s.w305471) V hV
  have h2 : dist ((w889322.v361912 fun _ : Fin N => w889322.v361912 fun α => (J α).tow223076.tow889322).Y V)
      ((w889322.v361912 fun _ : Fin N => w889322.v361912 fun α => (s.ζ α).tow889322).Y V) ≤
        Real.sqrt (∑ _i : Fin N, (η * Real.sqrt (Fintype.card τ)) ^ 2) :=
    w623087.v361912 (fun _ : Fin N => w365556) V hV
  have h3 := w265235.w063303 N J X hX
  rw [w347968 N _ hε0] at h1
  rw [w347968 N _ w458178] at h2
  change dist ((w889322.v361912 fun _ : Fin N => s.y).Y V) _ ≤ _
  rw [← h3]
  have ht := dist_triangle ((w889322.v361912 fun _ : Fin N => s.y).Y V)
    ((w889322.v361912 fun _ : Fin N => w889322.v361912 fun α => (s.ζ α).tow889322).Y V)
    ((w889322.v361912 fun _ : Fin N => w889322.v361912 fun α => (J α).tow223076.tow889322).Y V)
  rw [dist_comm ((w889322.v361912 fun _ : Fin N => w889322.v361912 fun α => (s.ζ α).tow889322).Y V)] at ht
  have e : (ε + η) * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) =
      ε * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) + η * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) := by ring
  rw [e]
  exact ht.trans (add_le_add h1 h2)

set_option maxHeartbeats 800000 in
theorem w514947 (hH : w416668) : ∃ w269188 C₀ : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ c : ℕ, ∀ {B x w743383 Θ : ℝ} {w : w883580.w178017} {sc : w816080}
    {h η : ℝ} {τ : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ] {P : τ → w189047} {m : ℕ} {q : τ → ℕ}
    [∀ α, NeZero (q α)] {D R o ε : ℝ} (N : ℕ),
    1 ≤ x → w456370 ce c C₀ B x w743383 Θ sc h η (Fintype.card τ) → m ≤ sc.n → (∀ α, (P α).v364617 m 0 (w771498.w355499 η)) →
    (∀ α, Real.log (q α) ≤ Θ) → 0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) →
    0 ≤ ε → ε ≤ 1 → Θ ^ 2 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) →
    ∀ s : v568754 w sc h η P q D R o ε,
      v542217 (w545507 N s.y) (Θ ^ 3 * Real.sqrt N) (N * D + h) (Real.sqrt N * o + 1 / sc.T) ∧
      (∀ (J : ∀ α, w.w514595 sc (q α) (w858600 h η P α)) (X : w131897 → ∀ k : τ × Fin N, ZMod (q k.1)), w369767 X →
        dist ((w545507 N s.y).Y X) (w.w300709 N J fun k ω => X ω k) ≤
          (ε + η) * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ)) ∧
      ∀ S Λ em : ℝ, v974137 s.y S Λ em → v974137 (w545507 N s.y) S (N * Λ) (N * em) := by
  obtain ⟨w833587, C₁, w915899, -, Hn⟩ := w880529 hH
  obtain ⟨w956120, C₂, w201609, -, w224277⟩ := w686041 hH
  obtain ⟨w725936, w810378⟩ := w707852 10
  refine ⟨max w833587 (max w956120 w725936), max (max C₁ C₂) 10, fun ce hce => ?_⟩
  obtain ⟨c₁, w508028⟩ := Hn ce (le_trans (le_max_left _ _) hce)
  obtain ⟨c₂, w845490⟩ := w224277 ce (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce)
  obtain ⟨c₃, w622802⟩ := w810378 ce (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce)
  refine ⟨max (max c₁ c₂) (max c₃ 7), ?_⟩
  intro B x w743383 Θ w sc h η τ _ _ _ P m q _ D R o ε N hx hS hmn hP w747603 w221876 w199998 hD0 w706330 w116903 w939206 hε0 w316566 w854617 w690640 s
  have hc1 : c₁ ≤ max (max c₁ c₂) (max c₃ 7) := (le_max_left c₁ c₂).trans (le_max_left _ _)
  have w009678 : c₂ ≤ max (max c₁ c₂) (max c₃ 7) := (le_max_right c₁ c₂).trans (le_max_left _ _)
  have hc3 : c₃ ≤ max (max c₁ c₂) (max c₃ 7) := (le_max_left c₃ _).trans (le_max_right _ _)
  have w148024 : 7 ≤ max (max c₁ c₂) (max c₃ 7) := (le_max_right c₃ _).trans (le_max_right _ _)
  have w821773 : C₁ ≤ max (max C₁ C₂) 10 := (le_max_left _ _).trans (le_max_left _ _)
  have w221389 : C₂ ≤ max (max C₁ C₂) 10 := (le_max_right _ _).trans (le_max_left _ _)
  have w234689 : 10 ≤ max (max C₁ C₂) 10 := le_max_right _ _
  have hSn := w456370.mono hx hc1 w821773 le_rfl hS
  have w291150 := w456370.mono hx w009678 w221389 le_rfl hS
  have w430589 := w456370.mono hx hc3 w234689 le_rfl hS
  obtain ⟨-, -, -, w908082, w726002, env, hr, -, -, w112154⟩ := w622802 hx w430589
  have w285456 : (100 : ℝ) ≤ Θ := hS.step.ge
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w101576 : w743383 ≤ Θ := hS.w183412
  have w812362 : (Fintype.card τ : ℝ) ≤ Θ := hS.step.names
  have w589689 : Θ ^ 7 ≤ sc.T := (pow_le_pow_right₀ w650868 w148024).trans hS.step.pow_le
  have w785033 : Θ ≤ Θ ^ 7 := le_self_pow₀ w650868 (by norm_num)
  have w004267 : (10 : ℝ) ^ 9 * Θ ≤ sc.T := (w534737 w285456).trans w589689
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w053758 : 1 ≤ Real.log sc.T := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have w638520 : Real.log sc.T ≤ Θ := env.w943696.trans w101576
  have hTY : sc.T ≤ sc.Y := by
    have w570205 : sc.T ≤ h * sc.T := by
      have h1 : (1 : ℝ) ≤ h := (one_le_pow₀ w857782).trans w112154
      nlinarith
    linarith
  have w146394 : 1 ≤ Real.log sc.Y := w053758.trans (Real.log_le_log w404670 hTY)
  have w075696 : (sc.n : ℝ) ≤ Θ := by
    have h1 := mul_le_mul_of_nonneg_left w146394 (Nat.cast_nonneg sc.n : (0 : ℝ) ≤ sc.n)
    linarith [env.w848283]
  have w767044 : 0 < h := lt_of_lt_of_le (pow_pos w404670 _) w112154
  have w735436 : o ≤ 1 := w939206.trans (Real.rpow_le_one_of_one_le_of_nonpos w857782 (by norm_num))
  have w150177 : sc.T ^ (1 / 2000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le w857782 (show (1 / 2000 : ℝ) ≤ 1 by norm_num)
  have w271105 : (N : ℝ) ≤ sc.T := w690640.trans w150177
  have hσ1 : (1 : ℝ) ≤ Fintype.card τ := by exact_mod_cast Fintype.card_pos
  have hb1 : 1 ≤ Real.sqrt (Fintype.card τ) := Real.one_le_sqrt.mpr hσ1
  refine ⟨?_, fun J X hX => w908444 N s hε0 hS.w890138.le J (w845490 hx w291150 hmn hP w747603 J s.ζ) X hX, ?_⟩
  ·
    have w254702 := w508028 (q := q) hx hSn hmn hP w747603 w116903 w939206 hε0 s
    have w563615 : 1 ≤ (Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card τ) + o := by
      have := one_le_mul_of_one_le_of_one_le (by linarith [Real.sqrt_nonneg (sc.n : ℝ)] :
        (1 : ℝ) ≤ Real.sqrt sc.n + ε + 1) hb1
      linarith
    have w393929 : N * D ≤ h * sc.T ^ 2 / 10 ^ 9 := w488931 hD0 w767044.le w404670.le w271105 w706330 w004267
    have w266954 : R ^ 2 ≤ N := (pow_le_pow_left₀ w221876 w199998 2).trans w854617
    have hRT : R ≤ sc.T := by linarith
    have w890316 := w772143 hr hRT w271105 w393929 s.rat w254702 w266954 w563615
    have w346542 := w272972 (v477383.w546029 (w778611 N q))
      (w272972 (w018798 N (q := q)) w890316)
    refine w975957 w346542 ?_ ?_ le_rfl
    · have w036682 := v351515 (Nat.cast_nonneg sc.n) (Nat.cast_nonneg (Fintype.card τ)) w285456 w075696 w812362 hε0 w316566
        w116903 w735436 (by linarith) w638520
      have w595136 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
      have := mul_le_mul_of_nonneg_left w036682 w595136
      calc 10 * Real.sqrt N * ((Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card τ) + o + 1) *
            Real.log sc.T = Real.sqrt N *
            (10 * ((Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card τ) + o + 1) * Real.log sc.T) := by ring
        _ ≤ Real.sqrt N * Θ ^ 3 := this
        _ = Θ ^ 3 * Real.sqrt N := by ring
    · have := v050269 w857782 w112154 (hS.hT.trans w101576) w638520 (by linarith)
      linarith
  ·
    intro S Λ em hm
    exact w892367 _ (w892367 _ (w920300.v468098.w211720.w283755 (N := N) (F := fun _ => s.y) fun _ => hm))

end w920300.v468098.w167928.w008885

end
