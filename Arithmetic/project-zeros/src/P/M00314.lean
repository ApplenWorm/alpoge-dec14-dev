module

public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769
public import P.M86618
public import P.M37519
public import P.M88703
public import P.M59365
public import P.M97304
public import P.M31763
public import P.M66596
public import P.M49934

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w248216

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498 w920300.Filter

open Classical

open w920300.w047857 (v617641)

theorem w950973 {Γ : Type} [Fintype Γ] {w : w178017} {y y' y'' : w889322 w Γ} {e e' : ℝ} (h : w623087 y y' e)
    (h' : w623087 y' y'' e') : w623087 y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem w820489 {Γ : Type} [Fintype Γ] {w : w178017} {y y' : w889322 w Γ} {e e' : ℝ} (h : w623087 y y' e)
    (he : e ≤ e') : w623087 y y' e' := fun X hX => (h X hX).trans he

theorem w691148 : w318935 (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by decide, fun v => by simp⟩

theorem w068139 {Γ : Type} [Fintype Γ] {w : w178017} {ϖ : ℝ≥0} (hϖ : 0 < ϖ) (R : ℕ)
    {z z' : v617641 → w889322 w Γ} (h : ∀ v, w623087 (z v) (z' v) 0) :
    w623087 (w966174 ϖ R z) (w966174 ϖ R z') (6 * (ϖ : ℝ)⁻¹) := by
  have h1 := w623087.w482450 w999859 w691148 (by norm_num) hϖ R
    (z := fun i => w889322.smul (w364621 (w071925 i)) (z (w071925 i)))
    (z' := fun i => w889322.smul (w364621 (w071925 i)) (z' (w071925 i))) (e := 0)
    (fun i => by
      have := w623087.smul (w364621 (w071925 i)) (h (w071925 i))
      rw [mul_zero] at this
      exact this)
  intro X hX
  have h2 := w623087.smul 3 h1 X hX
  unfold w966174
  refine h2.trans (le_of_eq ?_)
  push_cast
  ring

theorem w426889 {Γ : Type} [Fintype Γ] {w : w178017} {c : ℝ≥0} (hc : c ≠ 0) {Z P : w889322 w Γ}
    (h : w623087 (w889322.smul c⁻¹ Z) P 0) : w623087 Z (w889322.smul c P) 0 := by
  intro X hX
  have e0 : c⁻¹ • Z.Y X = P.Y X := dist_le_zero.1 (h X hX)
  show dist (Z.Y X) (c • P.Y X) ≤ 0
  rw [← e0, smul_smul, mul_inv_cancel₀ hc, one_smul, dist_self]

theorem w453889 {Y T τ h Q : ℝ} {n c : ℕ} (w722820 : 1 ≤ Y) (w879478 : 100 ≤ T) (w420040 : 100 * T ≤ h) (hc : 2 ≤ c)
    (hτ : T * h⁻¹ ≤ τ) (hQ : Y ^ (3 * n) * (h * T) ^ c ≤ Q) : 10 * Y ^ n * T ≤ τ * Q := by
  have w404670 : 0 < T := by linarith
  have w767044 : 0 < h := by linarith
  have w551961 : 0 ≤ τ := le_trans (by positivity) hτ
  have e1 : Y ^ n ≤ Y ^ (3 * n) := pow_le_pow_right₀ w722820 (by omega)
  have w306346 : (1 : ℝ) ≤ h * T := by nlinarith
  have e2 : (h * T) ^ 2 ≤ (h * T) ^ c := pow_le_pow_right₀ w306346 hc
  have w694113 : 10 * h ≤ (h * T) ^ 2 := by nlinarith
  have w414347 : 0 < Y ^ n := by positivity
  have key : 10 * h * Y ^ n ≤ Y ^ (3 * n) * (h * T) ^ c := by
    calc 10 * h * Y ^ n ≤ (h * T) ^ c * Y ^ (3 * n) := mul_le_mul (w694113.trans e2) e1 w414347.le (by positivity)
      _ = _ := by ring
  calc 10 * Y ^ n * T = (T * h⁻¹) * (10 * h * Y ^ n) := by
        rw [show (T * h⁻¹) * (10 * h * Y ^ n) = 10 * Y ^ n * T * (h * h⁻¹) by ring, mul_inv_cancel₀ w767044.ne',
          mul_one]
    _ ≤ τ * (Y ^ (3 * n) * (h * T) ^ c) := mul_le_mul hτ key (by positivity) w551961
    _ ≤ τ * Q := mul_le_mul_of_nonneg_left hQ w551961

set_option maxHeartbeats 800000 in
theorem w072320 (hH : w416668) (hT : w920300.v193216.w103517) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∀ A : ℝ,
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : w178017) (sc : w816080) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ),
    w665743.w864537 ce c B x sc h → v274379 c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → w211475 η m g → w648824.w841544 sc → Nonempty σ₀ →
    ∀ (Q₁ Q₀ : ℕ) [NeZero Q₁] [NeZero Q₀], (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q₁ →
      Real.log Q₁ + Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) → sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ Q₀ →
    ∀ (J : ∀ a : σ₀, w.w514595 sc Q₁ ((w189047.w225257 (g a)).w321324 h η))
      (J₀ : ∀ α : σ₀ × Fin (r + 1), w.w514595 sc Q₀ ((w476590 r (g α.1) α.2).w321324 h η)),
    ∀ R' : ℕ, 2 / 5 * h * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
      w623087 (w966174 (Real.toNNReal (2 / 5 * h)) (Fintype.card σ₀ * R') fun v =>
      v173046.v493246 (fun _ : σ₀ × Fin (r + 1) => Q₀) v 0 (w255945 r (w889322.v361912 fun a => (J a).tow223076.tow889322)))
        (w889322.smul (10 * r : ℝ≥0) (w889322.v361912 fun α => (J₀ α).tow223076.tow889322))
        (Θ ^ (-A) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨w192488, hN⟩ := w794171.w548665 hH hT
  refine ⟨w192488, fun ce hce A => ?_⟩
  obtain ⟨c1, hN⟩ := hN ce hce (A + 1)
  refine ⟨max c1 (⌈729 * (|A| + 3)⌉₊ + 2000), fun c hc => ?_⟩
  have hc1 : c1 ≤ c := le_trans (le_max_left _ _) hc
  have w009678 : ⌈729 * (|A| + 3)⌉₊ + 2000 ≤ c := le_trans (le_max_right _ _) hc
  intro Θ B x w sc h η m r σ₀ _ _ g w978939 w878374 h1r hrm hmn w531083 w889606 w713276 Q₁ Q₀ _ _ hQ w463900 w686030 J J₀ R' w313588 w062886
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w285456 : (100 : ℝ) ≤ Θ := w878374.ge
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w423507 : (0 : ℝ) < Θ := by linarith
  have w170980 : 2000 ≤ c := by omega
  have w671688 : Θ ^ c ≤ sc.T := w878374.pow_le
  have w893703 : Θ ≤ sc.T := le_trans (le_self_pow₀ w650868 (by omega)) w671688
  have w523725 : sc.T ^ 2 ≤ h := le_trans (pow_le_pow_right₀ w857782 (by omega)) w978939.w712866
  have w420040 : 100 * sc.T ≤ h := by nlinarith
  have w767044 : 0 < h := by linarith
  have w417284 : h ≤ sc.G := by
    have w646872 : (1 : ℝ) ≤ h * sc.T := by nlinarith
    calc h ≤ h * sc.T := le_mul_of_one_le_right w767044.le w857782
      _ ≤ (h * sc.T) ^ c := le_self_pow₀ w646872 (by omega)
      _ ≤ sc.G := w978939.w919198
  set ϖ : ℝ≥0 := Real.toNNReal (2 / 5 * h) with w026115
  have w735639 : (ϖ : ℝ) = 2 / 5 * h := Real.coe_toNNReal _ (by positivity)
  have w845218 : 0 < ϖ := by rw [← NNReal.coe_pos, w735639]; positivity
  have w070453 : sc.T ≤ ϖ := by rw [w735639]; nlinarith
  have w482701 : (ϖ : ℝ) ≤ sc.G := by rw [w735639]; nlinarith
  have w775561 : Fintype.card (σ₀ × Fin (r + 1)) = Fintype.card σ₀ * (r + 1) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have w346004 : 0 < Fintype.card σ₀ := Fintype.card_pos
  have hrM : r + 1 ≤ Fintype.card (σ₀ × Fin (r + 1)) := by rw [w775561]; nlinarith
  have w573236 : Fintype.card σ₀ ≤ Fintype.card (σ₀ × Fin (r + 1)) := by rw [w775561]; nlinarith
  have w812362 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ Θ := w878374.names
  have w717674 : (Fintype.card σ₀ : ℝ) ≤ Θ := le_trans (by exact_mod_cast w573236) w812362
  have w156941 : (r : ℝ) + 1 ≤ Θ := le_trans (by exact_mod_cast hrM) w812362
  have w155282 : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ 2) ^ (1000 : ℕ) ≤ sc.T := by
      rw [← pow_mul]; exact (pow_le_pow_right₀ w650868 (by omega)).trans w671688
    have e : ((Θ ^ 2) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) = Θ ^ 2 := by
      rw [show (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    calc Θ ^ 2 = ((Θ ^ 2) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := e.symm
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have w327485 : Θ + 3 ≤ Θ ^ 2 := by nlinarith
  have hnm : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have w062960 : (r : ℝ) + ((0 : ℕ) : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [Nat.cast_zero, add_zero]; linarith
  have w901280 : sc.ω.S.Nonempty := Finset.nonempty_iff_ne_empty.2 fun hS => by
    have h1 := sc.ω.w654244
    rw [hS, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨P, hP⟩ := w901280
  have w180309 : (7 : ℝ) ≤ sc.Y := le_trans (by exact_mod_cast sc.ω.w899016 P hP) (sc.w694196 P hP).2
  have hq' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q₀ :=
    w453889 (by linarith) w879478 w420040 (by omega) w978939.w849148 w686030
  have hQ' : 3 ^ r * ((r : ℝ) + 1) * (Q₀ : ℝ) * sc.T ^ 10 ≤ Q₁ := by
    have : 3 ^ r * ((r : ℝ) + 1) * (Q₀ : ℝ) * sc.T ^ 10 = (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
    rw [this]; exact hQ
  have w951216 : (ϖ : ℝ) * sc.G ^ 2 ≤ R' := by rw [w735639]; exact w313588
  have hB := v359527.w150441 w889606 (fun a => (J a).w321324) (fun a => (J a).le_one) J w062960 hnm hQ'
    w463900 hq' w070453 w482701 w951216 (le_refl (Fintype.card σ₀ * R'))
  have hρ : ∀ v, v359527.w794213 0 v = 0 := by intro v; cases v <;> simp [v359527.w794213]
  have hA := w068139 w845218 (Fintype.card σ₀ * R')
    (z := fun v => v173046.v493246 (fun _ : σ₀ × Fin (r + 1) => Q₀) v 0
      (w255945 r (w889322.v361912 fun a => (J a).tow223076.tow889322)))
    (z' := fun v => v173046.v493246 (fun _ : σ₀ × Fin (r + 1) => Q₀) v (v359527.w794213 0 v)
      (v173046.w782227 (Q := fun _ : σ₀ × Fin (r + 1) => Q₁) (v359527.w794213 0 v) fun α => J α.1))
    (fun v => by
      dsimp only
      rw [hρ v]
      exact v173046.w074270 v 0 (w470689.w462082 w r J))
  have w776071 : ∀ a, w623087 (v359527.w002081 r 0 (J a) Q₀ ϖ R')
      (w889322.smul (10 * r : ℝ≥0) (w889322.v361912 fun β : Unit × Fin (r + 1) => (J₀ (a, β.2)).tow223076.tow889322))
      (Θ ^ (-(A + 1))) := fun a =>
    hN c hc1 Θ B x w sc h η m r (Fintype.card (σ₀ × Fin (r + 1))) (g a) w978939 w878374 hrM h1r hrm hmn
      ⟨fun _ k => w531083.1 a k, fun _ k => w531083.2 a k⟩ w889606 Q₁ Q₀ hQ w463900 w686030 (J a) (fun l => J₀ (a, l)) R'
      w313588 w062886
  have w284140 : (10 * r : ℝ≥0) ≠ 0 := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast h1r
    positivity
  have hE := w426889 w284140
    (w470689.w767239 w r h1r (q' := Q₀) fun a l => (J₀ (a, l)).tow223076.tow889322)
  set ε : ℝ := sc.T ^ (-((1 / 3 : ℝ) ^ 6)) with w262948
  have w439291 : w648824.v670591 sc 6 = ε := rfl
  have hu : (ϖ : ℝ)⁻¹ ≤ ε := by
    have h1 : (ϖ : ℝ)⁻¹ ≤ sc.T⁻¹ := inv_anti₀ w404670 w070453
    have h2 : sc.T⁻¹ ≤ ε := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    linarith
  have w120135 : ε * 10 ^ 6 ≤ Θ ^ (-A) := by
    have h1 : ε ≤ (Θ ^ c) ^ (-((1 / 3 : ℝ) ^ 6)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) w671688 (by norm_num)
    have h2 : (Θ ^ c) ^ (-((1 / 3 : ℝ) ^ 6)) = Θ ^ (-((c : ℝ) * (1 / 3) ^ 6)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul w423507.le]; ring_nf
    have w970366 : (729 * (|A| + 3) : ℝ) ≤ c :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈729 * (|A| + 3)⌉₊ ≤ c by omega))
    have h3 : Θ ^ (-((c : ℝ) * (1 / 3) ^ 6)) ≤ Θ ^ (-(A + 3)) :=
      Real.rpow_le_rpow_of_exponent_le w650868 (by have := le_abs_self A; nlinarith)
    have hsplit : Θ ^ (-A) = Θ ^ (-(A + 3)) * Θ ^ ((3 : ℕ) : ℝ) := by
      rw [← Real.rpow_add w423507]; congr 1; push_cast; ring
    rw [Real.rpow_natCast] at hsplit
    have w134156 : (10 : ℝ) ^ 6 ≤ Θ ^ 3 := by
      calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
        _ ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) w285456 3
    have hp : 0 ≤ Θ ^ (-(A + 3)) := (Real.rpow_pos_of_pos w423507 _).le
    rw [h2] at h1
    nlinarith
  have hxA : Θ ^ (-(A + 1)) * 100 ≤ Θ ^ (-A) := by
    have hsplit : Θ ^ (-A) = Θ ^ (-(A + 1)) * Θ ^ ((1 : ℕ) : ℝ) := by
      rw [← Real.rpow_add w423507]; congr 1; push_cast; ring
    rw [Real.rpow_natCast, pow_one] at hsplit
    have hp : 0 ≤ Θ ^ (-(A + 1)) := (Real.rpow_pos_of_pos w423507 _).le
    nlinarith
  have hsq : Real.sqrt (∑ _a : σ₀, (Θ ^ (-(A + 1))) ^ 2) = Real.sqrt (Fintype.card σ₀) * Θ ^ (-(A + 1)) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq (Real.rpow_pos_of_pos w423507 _).le]
  have hD := w623087.v663963 (v477383.w546029 (v173046.w919121 fun _ : σ₀ × Fin (r + 1) => Q₀))
    (w820489 (w623087.v361912 w776071) (le_of_eq hsq))
  have w797443 : Real.sqrt (Fintype.card σ₀) ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) :=
    Real.sqrt_le_sqrt (by exact_mod_cast w573236)
  have w889257 : 1 ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) :=
    Real.one_le_sqrt.2 (by exact_mod_cast (le_trans (by omega) hrM))
  have hx0 : 0 ≤ Θ ^ (-(A + 1)) := (Real.rpow_pos_of_pos w423507 _).le
  have w671926 : 0 ≤ Θ ^ (-A) := (Real.rpow_pos_of_pos w423507 _).le
  have hε0 : 0 ≤ ε := (Real.rpow_pos_of_pos w404670 _).le
  have w456038 : Real.sqrt (Fintype.card σ₀) * Θ ^ (-(A + 1)) ≤
      Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) * (Θ ^ (-A) / 100) :=
    mul_le_mul w797443 (by linarith) hx0 (by positivity)
  have w475049 : Θ ^ (-A) ≤ Θ ^ (-A) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) :=
    le_mul_of_one_le_right w671926 w889257
  have w264725 := w950973 (w950973 (w950973 hA hB.1) hD) hE
  intro X hX
  refine (w264725 X hX).trans ?_
  linarith

end w920300.v599355.w248216
