module

public import P.M95884
public import P.M19419
public import P.M35778
public import P.M67785
public import P.M00916
public import P.M21759
public import P.M59365
public import P.M23067

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

theorem w587950 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] {K P' P : σ → w189047} {q q₂ q₃ q'' Q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q₂ α)] [∀ α, NeZero (q₃ α)] [∀ α, NeZero (q'' α)] [∀ α, NeZero (Q α)]
    {R D o δ δ' S Λ e₀ w413510 S₁ w480636 w219439 s : ℝ} (θ : ℝ≥0) (u : w889322 w (∀ α, ZMod (q α))),
    w648824.w841544 sc → sc.e ≤ (sc.T ^ c)⁻¹ → w332475 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (K α).v364617 m k₀ k₁) → (∀ α, (P' α).v364617 m k₀ k₁) → (∀ α, (P α).v364617 m k₀ k₁) → θ ≤ 1 →
    (∀ α j k, K α j k - θ = P α j k) → (∀ α j k, P' α j k - θ = P α j k) →
    (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    1 ≤ w219439 → w219439 ≤ sc.T ^ (1 / 1000 : ℝ) → (∀ α, w081091 sc.n (w858600 h η P α) (w858600 h η P α) ≤ w219439 ^ 2) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → (∀ α, Real.log (q α) + 40 * Real.log sc.T ≤ U) →
    zc ≤ lo → lo + ((c : ℝ) + 60) * Real.log sc.T ≤ U →
    (∀ α, (q'' α : ℝ) * sc.T ^ 4 ≤ q₂ α) → (∀ α, (q₂ α : ℝ) * sc.T ^ 4 ≤ q α) →
    (∀ α, q₃ α ∣ q₂ α) → (∀ α, (q₃ α : ℝ) * sc.T ^ c ≤ q₂ α) → (∀ α, zc ≤ Real.log (q₃ α)) →
    (∀ α, zc ≤ Real.log (q'' α)) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U - 20 * Real.log sc.T) →
    v542217 u R D o → w648824.w974681 sc (w858600 h η K) u lo U δ →
    (∀ X : w131897 → ∀ α, ZMod (q α), w369767 X → w225675 ((w145985 θ u).Y X) ≤ sc.T ^ (1 / 2 : ℝ)) →
    (∀ ζ : ∀ α, w551197 w sc (q₂ α) (w858600 h η P' α), (∀ α, w648824.w464626 (ζ α)) →
      Le w961946 u (w889322.v361912 fun α => (ζ α).tow889322) (δ' * Real.sqrt (Fintype.card σ))) →
    v974137 u S Λ e₀ →
    w142918 w413510 S₁ w480636 → 1 ≤ s → s ≤ S₁ → Real.log (∏ α, (q α : ℝ)) ≤ s ^ 2 →
    R + 20 * (θ + 1) * s * (1 + Real.log (s / w480636)) + 3 ≤ S₁ → D + S₁ ^ 6 * Real.log w413510 ≤ w413510 / 10 ^ 9 →
    ∃ st : v568754 w sc h η P q'' (D + 3 * S₁ ^ 6 * Real.log w413510) (R + 20 * (θ + 1) * s * (1 + Real.log (s / w480636)) + 3)
        (o + (2 * θ + 8) * w480636)
        (Real.sqrt (w167189 sc (∑ α, w081091 sc.n (w858600 h η P α) (w858600 h η P α)) (Fintype.card σ) w219439
          (δ + 3 * w648824.v670591 sc 4) (δ' + 4 * w648824.v670591 sc 4) e₀ Λ S / Fintype.card σ)),
      st.y = v243971 1 q'' (w145985 θ u) ∧
        w648824.w974681 sc (w858600 h η P) st.y lo (U - 20 * Real.log sc.T) (δ + 4 * w648824.v670591 sc 4) := by
  obtain ⟨w246440, hcb⟩ := w796934
  obtain ⟨cc, hcc⟩ := w648824.w976988
  obtain ⟨w032096, hca⟩ := w648824.w402890
  refine ⟨max (max w246440 cc) w032096, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc σ _ _ _ K P' P q q₂ q₃ q'' Q _ _ _ _ _ R D o δ δ' S Λ e₀ w413510 S₁ w480636 w219439 s θ u
    hT he hsup w753760 w276977 w348334 hθ hKP w503590 hσ w775035 w285842 w156420 hU hq w275866 w274091 w578087 w814248 w245895 w224368 w623021 w678380
    w071167 hQ w775088 w726839 w254702 hle w245098 w080981 hs1 hsS w142431 hRS w868476
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w154330 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w313674 : ∀ n : ℕ, (1 : ℝ) ≤ sc.T ^ n := fun n => one_le_pow₀ w857782
  have w371217 : ∀ {a b : ℕ}, a ≤ b → sc.T ^ a ≤ sc.T ^ b := fun hab => pow_le_pow_right₀ w857782 hab
  have hcast : ∀ {x y : ℝ} (n : ℕ), 0 ≤ x → x * sc.T ^ n ≤ y → x ≤ y :=
    fun n hx hxy => le_trans (le_mul_of_one_le_right hx (w313674 n)) hxy
  have hpos : ∀ (n : ℕ) [NeZero n], (0 : ℝ) < n := fun n _ => by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have w403380 : ∀ α, (q₃ α : ℝ) ≤ q₂ α := fun α => hcast _ (Nat.cast_nonneg _) (w224368 α)
  have w603552 : ∀ α, Real.log (q₂ α) ≤ U + 30 * Real.log sc.T := fun α => by
    have h1 : (q₂ α : ℝ) ≤ q α := hcast 4 (Nat.cast_nonneg _) (w814248 α)
    have h2 := Real.log_le_log (hpos (q₂ α)) h1
    linarith [hq α]
  have w715069 : ∀ α, Real.log (q₃ α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (hpos (q₃ α)) (w403380 α)).trans (w603552 α)
  have w866857 : ∀ α, zc ≤ Real.log (q₂ α) := fun α =>
    (w623021 α).trans (Real.log_le_log (hpos (q₃ α)) (w403380 α))
  have w805664 : ∀ α, Real.log (Q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [(hQ α).2]
  have w119461 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (w805664 α).trans hU
  have w471919 : ∀ α, (q₂ α : ℝ) * sc.T ^ 10 ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_right (hcast 4 (Nat.cast_nonneg _) (w814248 α)) (pow_nonneg w404670.le _)) (w071167 α)
  have w662712 : ∀ α, (q₃ α : ℝ) * sc.T ^ cc ≤ q₂ α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (w371217 ((le_max_right w246440 cc).trans (le_max_left _ _))) (Nat.cast_nonneg _)) (w224368 α)
  have w985188 : ∀ X : σ → w189047, (∀ α, (X α).v364617 m k₀ k₁) → ∀ α, (w391350 θ X α).v364617 m k₀ k₁ := by
    intro X hX α
    have w112801 := hX α
    simp only [w189047.v364617] at w112801 ⊢
    obtain ⟨h1, h2, h3, h4⟩ := w112801
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k i j hij
      simp only [w391350]
      exact min_le_min_right _ (h1 k hij)
    · intro j k
      simp only [w391350]
      exact (min_le_left _ _).trans (h2 j k)
    · intro j k hj
      simp only [w391350, h3 j k hj]
      exact min_eq_left ((zero_le : (0 : ℝ≥0) ≤ θ))
    · intro j k w713276
      apply h4 j k
      intro h0
      apply w713276
      simp only [w391350, h0]
      exact min_eq_left ((zero_le : (0 : ℝ≥0) ≤ θ))
  have w307267 := w985188 P' w276977
  have w463887 : ∀ α, (fun j μ => w858600 h η K α j μ - θ) = w858600 h η P α := by
    intro α; funext j μ
    simp only [w858600, w189047.w321324]
    split_ifs
    · exact hKP α j _
    · exact zero_tsub θ
  have w255415 : ∀ α, (fun j μ => w858600 h η P' α j μ - θ) = w858600 h η P α := by
    intro α; funext j μ
    simp only [w858600, w189047.w321324]
    split_ifs
    · exact w503590 α j _
    · exact zero_tsub θ
  have w483920 : ∀ (X : σ → w189047) α, w858600 h η (w391350 θ X) α = fun j μ => min (w858600 h η X α j μ) θ := by
    intro X α; funext j μ
    simp only [w858600, w189047.w321324, w391350]
    split_ifs
    · rfl
    · exact (min_eq_left ((zero_le : (0 : ℝ≥0) ≤ θ))).symm
  have w340073 := w483920 P'
  have w809357 : ∀ α, Nonempty (w.w514595 sc (Q α) (w858600 h η P' α)) := fun α =>
    (hsup _ (w276977 α)).1 (Q α) (hQ α).1 (w805664 α)
  have w704989 : ∀ α, Nonempty (w.w514595 sc (Q α) (fun j μ => min (w858600 h η P' α j μ) θ)) := fun α => by
    rw [← w340073 α]; exact (hsup _ (w307267 α)).1 (Q α) (hQ α).1 (w805664 α)
  have w604191 : ∀ α, Nonempty (w.w514595 sc (Q α) (fun j μ => w858600 h η P' α j μ - θ)) := fun α => by
    rw [w255415 α]; exact (hsup _ (w348334 α)).1 (Q α) (hQ α).1 (w805664 α)
  have w882404 : ∀ α (n : ℕ) [NeZero n], zc ≤ Real.log n → Real.log n ≤ U + 30 * Real.log sc.T →
      ∃ ζ : w551197 w sc n (fun j μ => min (w858600 h η P' α j μ) θ), w648824.w464626 ζ := by
    intro α n _ h1 h2
    rw [← w340073 α]
    exact (hsup _ (w307267 α)).2 n h1 h2
  have hex' : ∀ α, ∃ ζ : w551197 w sc (q₂ α) (w858600 h η P' α), w648824.w464626 ζ := fun α =>
    (hsup _ (w276977 α)).2 (q₂ α) (w866857 α) (w603552 α)
  choose ζ' hζ' using hex'
  have w278894 : 0 < w648824.v670591 sc 4 := by
    unfold w648824.v670591; exact Real.rpow_pos_of_pos w404670 _
  have w977415 : Real.sqrt (∑ _α : σ, w648824.v670591 sc 4 ^ 2) = w648824.v670591 sc 4 * Real.sqrt (Fintype.card σ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq w278894.le, mul_comm]
  have w944431 : (2 : ℝ) ≤ sc.T :=
    le_trans (by norm_num) (le_trans (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0)) hT.1)
  have w984787 : ∀ X : σ → w189047, (∀ α, (X α).v364617 m k₀ k₁) →
      ∀ α, w189047.v364617 (fun j k => (1 / 2 : ℝ≥0) * (X α j k + min (X α j k) θ)) m k₀ k₁ := by
    intro X hX α
    have w112801 := hX α
    simp only [w189047.v364617] at w112801 ⊢
    obtain ⟨h1, h2, h3, h4⟩ := w112801
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k i j hij
      exact mul_le_mul_of_nonneg_left (add_le_add (h1 k hij) (min_le_min_right _ (h1 k hij))) zero_le
    · intro j k
      have hp := h2 j k
      have hm : min (X α j k) θ ≤ 1 := (min_le_left _ _).trans hp
      calc (1 / 2 : ℝ≥0) * (X α j k + min (X α j k) θ) ≤ 1 / 2 * (1 + 1) := by gcongr
        _ = 1 := by norm_num
    · intro j k hj
      simp [h3 j k hj, min_eq_left (zero_le : (0 : ℝ≥0) ≤ θ)]
    · intro j k w713276
      apply h4 j k
      intro h0
      apply w713276
      simp [h0, min_eq_left (zero_le : (0 : ℝ≥0) ≤ θ)]
  have w782023 : ∀ (X : σ → w189047) α, w189047.w321324 (fun j k => (1 / 2 : ℝ≥0) * (X α j k + min (X α j k) θ)) h η =
      (1 / 2 : ℝ≥0) • (w858600 h η X α + fun j μ => min (w858600 h η X α j μ) θ) := by
    intro X α; funext j μ
    simp only [w189047.w321324, w858600, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    split_ifs
    · rfl
    · simp [min_eq_left (zero_le : (0 : ℝ≥0) ≤ θ)]
  have w415236 := w984787 P' w276977
  have w072016 := w782023 P'
  have hex : ∀ (Q' : σ → ℕ) [∀ α, NeZero (Q' α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q' α) →
      (∀ α, lo ≤ Real.log (Q' α) ∧ Real.log (Q' α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.w514595 sc (Q' α) (w858600 h η K α)) ∧
        Nonempty (w.w514595 sc (Q' α) (fun m μ => min (w858600 h η K α m μ) θ)) ∧
        Nonempty (w.w514595 sc (Q' α) (fun m μ => w858600 h η K α m μ - θ)) ∧
        Nonempty (w.w514595 sc (Q' α)
          ((1 / 2 : ℝ≥0) • (w858600 h η K α + fun m μ => min (w858600 h η K α m μ) θ))) := by
    intro Q' _ _ hQ' α
    refine ⟨(hsup _ (w753760 α)).1 (Q' α) (hQ' α).1 (hQ' α).2, ?_, ?_, ?_⟩
    · rw [← w483920 K α]; exact (hsup _ (w985188 K w753760 α)).1 (Q' α) (hQ' α).1 (hQ' α).2
    · rw [w463887 α]; exact (hsup _ (w348334 α)).1 (Q' α) (hQ' α).1 (hQ' α).2
    · rw [← w782023 K α]; exact (hsup _ (w984787 K w753760 α)).1 (Q' α) (hQ' α).1 (hQ' α).2
  have w535810 : ∀ (q' : ℕ) [NeZero q'], lo ≤ Real.log q' → Real.log q' ≤ U + 30 * Real.log sc.T →
      ∀ α, ∃ ζ : w551197 w sc q' (fun m μ => min (w858600 h η K α m μ) θ), w648824.w464626 ζ := by
    intro q' _ h1 h2 α
    rw [← w483920 K α]
    exact (hsup _ (w985188 K w753760 α)).2 q' (w275866.trans h1) h2
  have w383780 : lo + ((w032096 : ℝ) + 30) * Real.log sc.T ≤ U := by
    have hc : (w032096 : ℝ) ≤ ((max (max w246440 cc) w032096 : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
    have := mul_le_mul_of_nonneg_right hc w154330
    linarith
  have w118099 : ((w032096 : ℝ) + 30) * Real.log sc.T ≤ U := by
    obtain ⟨α⟩ := (inferInstance : Nonempty σ)
    have hc : (w032096 : ℝ) ≤ ((max (max w246440 cc) w032096 : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
    have h1 : sc.T ^ (max (max w246440 cc) w032096) ≤ (q₂ α : ℝ) :=
      le_trans (le_mul_of_one_le_left (pow_nonneg w404670.le _)
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q₃ α)))) (w224368 α)
    have h2 : (q₂ α : ℝ) ≤ q α := hcast 4 (Nat.cast_nonneg _) (w814248 α)
    have h3 : Real.log (sc.T ^ (max (max w246440 cc) w032096)) ≤ Real.log (q α) :=
      Real.log_le_log (pow_pos w404670 _) (h1.trans h2)
    rw [Real.log_pow] at h3
    have := mul_le_mul_of_nonneg_right hc w154330
    linarith [hq α]
  have w923555 := hca (p := w858600 h η K) hT hσ hU hθ w383780 w118099 u hex w535810 w726839
  have w432598 : (fun α j μ => w858600 h η K α j μ - θ) = w858600 h η P := by
    funext α; exact w463887 α
  have w451563 : w648824.w974681 sc (w858600 h η P) (w145985 θ u) lo (U - 10 * Real.log sc.T) (δ + 3 * w648824.v670591 sc 4) :=
    w432598 ▸ w923555
  have w617717 : ∀ α (w791017 : w551197 w sc (q₂ α) (w858600 h η P α)), w648824.w464626 w791017 →
      w623087 (w145985 θ (ζ' α).tow889322) w791017.tow889322 (w648824.v670591 sc 4) := by
    intro α
    set N : ℕ := ⌈sc.T ^ 10⌉₊ with hN
    have hN1 : sc.T ^ 10 ≤ (N : ℝ) := Nat.le_ceil _
    have hN2 : (N : ℝ) ≤ 2 * sc.T ^ 10 := by
      have := Nat.ceil_lt_add_one (pow_nonneg w404670.le 10 : (0 : ℝ) ≤ sc.T ^ 10)
      linarith [w313674 10]
    have w128625 : 0 < N := Nat.ceil_pos.mpr (pow_pos w404670 10)
    haveI : NeZero (Q α * N) := ⟨Nat.mul_ne_zero (NeZero.ne _) w128625.ne'⟩
    have w307765 := hpos (Q α)
    have w291740 : (0 : ℝ) < N := by exact_mod_cast w128625
    have w855276 : (Q α : ℝ) * sc.T ^ 10 ≤ ((Q α * N : ℕ) : ℝ) := by
      push_cast; exact mul_le_mul_of_nonneg_left hN1 w307765.le
    have w587115 : Real.log (N : ℝ) ≤ Real.log 2 + 10 * Real.log sc.T := by
      calc Real.log (N : ℝ) ≤ Real.log (2 * sc.T ^ 10) := Real.log_le_log w291740 hN2
        _ = Real.log 2 + 10 * Real.log sc.T := by
          rw [Real.log_mul (by norm_num) (pow_pos w404670 10).ne', Real.log_pow]; push_cast; ring
    have w616890 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) w944431
    have w876623 : Real.log ((Q α * N : ℕ) : ℝ) ≤ U + 30 * Real.log sc.T := by
      rw [Nat.cast_mul, Real.log_mul w307765.ne' w291740.ne']
      linarith [(hQ α).2]
    have w769831 : lo ≤ Real.log ((Q α * N : ℕ) : ℝ) := by
      have w359059 : (1 : ℝ) ≤ N := by exact_mod_cast w128625
      rw [Nat.cast_mul, Real.log_mul w307765.ne' w291740.ne']
      linarith [(hQ α).1, Real.log_nonneg w359059]
    have w814200 : Nonempty (w.w514595 sc (Q α * N) (w858600 h η P' α)) :=
      (hsup _ (w276977 α)).1 (Q α * N) w769831 w876623
    have w804891 : Nonempty (w.w514595 sc (Q α * N) (fun j μ => min (w858600 h η P' α j μ) θ)) := by
      rw [← w340073 α]; exact (hsup _ (w307267 α)).1 (Q α * N) w769831 w876623
    have hfH : Nonempty (w.w514595 sc (Q α)
        ((1 / 2 : ℝ≥0) • (w858600 h η P' α + fun j μ => min (w858600 h η P' α j μ) θ))) := by
      rw [← w072016 α]; exact (hsup _ (w415236 α)).1 (Q α) (hQ α).1 (w805664 α)
    have w702812 : ∃ w046715 : w551197 w sc (q₂ α)
        ((1 / 2 : ℝ≥0) • (w858600 h η P' α + fun j μ => min (w858600 h η P' α j μ) θ)), w648824.w464626 w046715 := by
      rw [← w072016 α]; exact (hsup _ (w415236 α)).2 (q₂ α) (w866857 α) (w603552 α)
    have key : ∀ (b : ℕ → ℝ → ℝ≥0), (fun j μ => w858600 h η P' α j μ - θ) = b →
        ∀ w791017 : w551197 w sc (q₂ α) b, w648824.w464626 w791017 → w623087 (w145985 θ (ζ' α).tow889322) w791017.tow889322 (w648824.v670591 sc 4) := by
      intro b hb w791017 w446229
      subst hb
      obtain ⟨w154145, w543378⟩ := w882404 α (q₂ α) (w866857 α) (w603552 α)
      exact hcc (w := w) (sc := sc) (q := q₂ α) (q' := q₃ α) (Q := Q α) (a := w858600 h η P' α) (θ := θ)
        hT hθ (w245895 α) (w662712 α) (w471919 α) (w119461 α) (w809357 α) (w704989 α) (w604191 α)
        (w882404 α (q₃ α) (w623021 α) (w715069 α)) (Q₂ := Q α * N) w855276 (w876623.trans hU) w814200 w804891 hfH w702812
        (hζ' α) w543378 w446229
    exact key _ (w255415 α)
  have w242667 : ∀ ζ : ∀ α, w551197 w sc (q₂ α) (w858600 h η P α), (∀ α, w648824.w464626 (ζ α)) →
      Le w961946 (w145985 θ u) (w889322.v361912 fun α => (ζ α).tow889322)
        ((δ' + 4 * w648824.v670591 sc 4) * Real.sqrt (Fintype.card σ)) := by
    intro ζ hζ
    have h1 := w920738 (hle ζ' hζ') θ
    have w752278 : w623087 (w145985 θ (w889322.v361912 fun α => (ζ' α).tow889322)) (w889322.v361912 fun α => (ζ α).tow889322)
        (w648824.v670591 sc 4 * Real.sqrt (Fintype.card σ)) := by
      intro X hX
      rw [w438825 θ (fun α => (ζ' α).tow889322) X hX, ← w977415]
      exact (w623087.v361912 (e := fun _ => w648824.v670591 sc 4) fun α => w617717 α (ζ α) (hζ α)) X hX
    refine w879698 (w958393 h1 w752278) ?_
    have h0 : 0 ≤ w648824.v670591 sc 4 * Real.sqrt (Fintype.card σ) := mul_nonneg w278894.le (Real.sqrt_nonneg _)
    have e : (δ' + 4 * w648824.v670591 sc 4) * Real.sqrt (Fintype.card σ) =
        δ' * Real.sqrt (Fintype.card σ) + 4 * (w648824.v670591 sc 4 * Real.sqrt (Fintype.card σ)) := by ring
    rw [e]
    linarith
  have w924795 : 0 < w480636 := lt_of_lt_of_le (one_div_pos.mpr (by linarith [w080981.w890057])) w080981.w458423
  have w262360 : 0 ≤ 1 + Real.log (s / w480636) := by
    have h1 : 1 ≤ s / w480636 := (one_le_div w924795).mpr (le_trans w080981.w922889 hs1)
    have := Real.log_nonneg h1
    linarith
  have w663229 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  have w965683 : (0 : ℝ) ≤ θ := θ.2
  have hp1 : 0 ≤ (θ : ℝ) * s * (1 + Real.log (s / w480636)) := mul_nonneg (mul_nonneg w965683 (by linarith)) w262360
  have hp2 : 0 ≤ s * (1 + Real.log (s / w480636)) := mul_nonneg (by linarith) w262360
  have w316332 : 20 * ((θ : ℝ) + 1) * s * (1 + Real.log (s / w480636)) =
      20 * ((θ : ℝ) * s * (1 + Real.log (s / w480636))) + 20 * (s * (1 + Real.log (s / w480636))) := by ring
  have hR : R ≤ S₁ := by linarith
  have hR' : R + 20 * θ * s * (1 + Real.log (s / w480636)) + 1 ≤ S₁ := by
    have e2 : 20 * (θ : ℝ) * s * (1 + Real.log (s / w480636)) = 20 * ((θ : ℝ) * s * (1 + Real.log (s / w480636))) := by ring
    linarith
  have w612204 : 0 ≤ S₁ ^ 6 * Real.log w413510 :=
    mul_nonneg (pow_nonneg (by linarith [w080981.w890057]) _) (Real.log_nonneg (by linarith [w080981.w414919]))
  have hD : D ≤ w413510 / 10 ^ 9 := by linarith
  have hH : Real.log (Fintype.card (∀ α, ZMod (q α))) ≤ s ^ 2 := by
    rw [Fintype.card_pi]
    simp only [ZMod.card]
    push_cast
    exact w142431
  have w073372 := w499848 w080981 θ (w663229.trans (by linarith)) hs1 hsS hH hR hR' hD w775088
  have w758808 : sc.e ≤ (sc.T ^ w246440)⁻¹ := le_trans he (inv_anti₀ (pow_pos w404670 _) (w371217 ((le_max_left w246440 cc).trans (le_max_left _ _))))
  have hRb : R + 20 * θ * s * (1 + Real.log (s / w480636)) + 1 + 20 * s * (1 + Real.log (s / w480636)) + 2 ≤ S₁ := by
    have e2 : 20 * (θ : ℝ) * s * (1 + Real.log (s / w480636)) = 20 * ((θ : ℝ) * s * (1 + Real.log (s / w480636))) := by ring
    have w694113 : 20 * s * (1 + Real.log (s / w480636)) = 20 * (s * (1 + Real.log (s / w480636))) := by ring
    linarith
  have w096862 : w332475 w sc h η m k₀ k₁ lo (U - 10 * Real.log sc.T + 30 * Real.log sc.T) zc := by
    intro X hX
    exact ⟨fun Q' _ h1 h2 => (hsup X hX).1 Q' h1 (by linarith), fun q' _ h1 h2 => (hsup X hX).2 q' h1 (by linarith)⟩
  have w623420 : U - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hqb : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U - 10 * Real.log sc.T := fun α => by
    linarith [hq α]
  have hQb : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U - 10 * Real.log sc.T - 10 * Real.log sc.T :=
    fun α => ⟨(hQ α).1, by linarith [(hQ α).2]⟩
  obtain ⟨st, w860107, w563465⟩ := hcb (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := k₀) (k₁ := k₁)
    (lo := lo) (U := U - 10 * Real.log sc.T) (zc := zc) (P := P) (q := q) (q₂ := q₂) (q'' := q'') (Q := Q)
    (R := R + 20 * θ * s * (1 + Real.log (s / w480636)) + 1) (D := D + S₁ ^ 6 * Real.log w413510)
    (o := o + (2 * θ + 3) * w480636) (δ := δ + 3 * w648824.v670591 sc 4) (δ' := δ' + 4 * w648824.v670591 sc 4) (S := S) (Λ := Λ)
    (e₀ := e₀) (w413510 := w413510) (S₁ := S₁) (w480636 := w480636) (w219439 := w219439) (s := s)
    (w145985 θ u) hT w758808 w096862 w348334 hσ w775035 w285842 w156420 w623420 hqb w578087 w814248 w678380 w071167 hQb w073372 w451563 w254702 w242667
    (w712419 θ w245098) w080981 hs1 hsS w142431 hRb w868476
  have w553280 : w648824.w729643 sc ≤ w648824.v670591 sc 4 := by
    unfold w648824.w729643 w648824.v670591
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w219455 : w648824.w974681 sc (w858600 h η P) st.y lo (U - 20 * Real.log sc.T) (δ + 4 * w648824.v670591 sc 4) := by
    intro Q' _ h1 h2 J
    have h2' : ∀ α, lo ≤ Real.log (Q' α) ∧ Real.log (Q' α) ≤ U - 10 * Real.log sc.T - 10 * Real.log sc.T :=
      fun α => ⟨(h2 α).1, by linarith [(h2 α).2]⟩
    exact w879698 (w563465 Q' h1 h2' J) (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  refine ⟨{ ζ := st.ζ, good := st.good, y := st.y, rat := ?_, w305471 := st.w305471 }, w860107, w219455⟩
  have hr := st.rat
  convert hr using 1 <;> ring

end w920300.v468098
