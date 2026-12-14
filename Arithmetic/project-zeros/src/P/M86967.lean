module

public import P.M22682
public import P.M47972
public import P.M51577
public import P.M11065
public import P.M51302
public import P.M01786
public import P.M61922
public import P.M48652
public import P.M03106
public import P.M85872
public import P.M95202

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Pair

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.v477383 w920300.v173046 w920300.v173046.w811983

variable {w : w883580.w178017}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

private theorem w741824 (v : v617641) (X : w131897 → ∀ α, ZMod (Q' α)) (A : w131897 → ∀ α, ZMod (Q α))
    (w493827 : w369767 (v908891 X A)) (α : Φ × Fin (r + 1)) :
    w369767 (fun o => w177996 (A o) (w927692 v (lift (X o))) α) := by
  obtain ⟨-, hA, w333243⟩ := w250976.1 w493827
  have w238798 : w369767 fun o => A o α := ((w834876 (E := fun α o => A o α)).1 hA).1 α
  have hi : Indep (fun o => A o α) X :=
    v724198.w838602 (Y := fun o => A o α) w333243.symm (fun ω ω' h => congrFun h α)
  exact (Indep.w381272 w238798 hi fun x => Equiv.addRight (((w927692 v (lift x) α : ℤ)) : ZMod (Q α))).1

private theorem w380501 {T : ℝ} (hT : 100 ≤ T) : w001460 (2 * (3 * (T ^ 4)⁻¹)) T ≤ T⁻¹ / 2 := by
  have w404670 : 0 < T := by linarith
  unfold w001460
  have r : (2 * (3 * (T ^ 4)⁻¹)) ^ ((3 : ℝ) / 4) ≤ 6 * (T ^ 3)⁻¹ := by
    rw [show 2 * (3 * (T ^ 4)⁻¹) = 6 * (T ^ 4)⁻¹ by ring, Real.mul_rpow (by norm_num) (by positivity)]
    have e1 : (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 := by
      calc (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 6 := Real.rpow_one 6
    have e2 : ((T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) = (T ^ 3)⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast T 4, ← Real.rpow_mul w404670.le]
      norm_num
    rw [e2]; exact mul_le_mul_of_nonneg_right e1 (by positivity)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have w694113 : 2 * (3 * (T ^ 4)⁻¹) * T = 6 * (T ^ 3)⁻¹ := by field_simp; ring
  have w033666 : (T⁻¹ / 2) ^ 2 = (T ^ 3)⁻¹ * (T / 4) := by field_simp; ring
  rw [w694113, w033666]
  have h3 : 0 < (T ^ 3)⁻¹ := by positivity
  have h4 := mul_le_mul_of_nonneg_left (show (24 : ℝ) ≤ T / 4 by linarith) h3.le
  linarith

private theorem w843638 {sc : w816080} (w890153 : w648824.w841544 sc) {N : ℝ} (hN : N ≤ sc.T ^ (1 / 1000 : ℝ)) :
    N * sc.e ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have he := w890153.2.2
  have he0 := sc.w126749
  rcases le_or_gt N 0 with w595136 | w595136
  · have : N * sc.e ≤ 0 := mul_nonpos_of_nonpos_of_nonneg w595136 he0.le
    exact this.trans (Real.rpow_nonneg w404670.le _)
  calc N * sc.e ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-20 : ℝ) := mul_le_mul hN he he0.le (by positivity)
    _ = sc.T ^ ((1 / 1000 : ℝ) + (-20)) := (Real.rpow_add w404670 _ _).symm
    _ ≤ sc.T ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

theorem w951057 {sc : w816080} (w890153 : w648824.w841544 sc) (v : v617641) (ρ₀ : ℝ≥0)
    (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.w514595 sc (Q α) (g α)) (w463900 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : w131897 → ∀ α, ZMod (Q' α)) (A : w131897 → ∀ α, ZMod (Q α)) (w493827 : w369767 (v908891 X A)) :
    sc.ω.w953472 (sc.T ^ (-(1 / 2 : ℝ))) fun P =>
      dist (w.A.w420401 P (w667609 v ρ₀ (w122678 ρ₀ J) (v908891 X A)))
        (w381257 Finset.univ (fun α => wt ρ₀ α •
            w.A.w420401 P ((J α).Y fun o => w177996 (A o) (w927692 v (lift (X o))) α)) ⊞₂
          w392675 (w.A.res P) (fun α o => A o α) (wt ρ₀)) ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
  classical
  have hT := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w743664 : sc.T ≤ sc.G := sc.w935568
  have he0 := sc.w126749
  have hu1 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow w857782 (by norm_num)
  have w070823 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
  obtain ⟨-, hA, -⟩ := w250976.1 w493827
  obtain ⟨w238798, hAI⟩ := (w834876 (E := fun α o => A o α)).1 hA
  have hB := w741824 v X A w493827
  have hwt : ∀ α : Φ × Fin (r + 1), (wt ρ₀ α : ℝ) ≤ sc.T := by
    intro α
    have h1 : ((r - (α.2 : ℕ) : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le r _
    simp only [wt, NNReal.coe_add, NNReal.coe_natCast]
    linarith
  have w957931 : (10 : ℝ) ^ 10 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) w890153.1
  have w251178 : sc.e * sc.T ^ 20 ≤ 1 := by
    have h := w890153.2.2
    have w739633 : sc.T ^ (20 : ℝ) = sc.T ^ (20 : ℕ) := by exact_mod_cast Real.rpow_natCast sc.T 20
    rw [Real.rpow_neg w404670.le, w739633] at h
    calc sc.e * sc.T ^ 20 ≤ (sc.T ^ 20)⁻¹ * sc.T ^ 20 := mul_le_mul_of_nonneg_right h (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have w706548 : sc.T * sc.e ≤ 1 := by
    have h := w876219 w857782 he0 w251178
    calc sc.T * sc.e ≤ sc.T * sc.T⁻¹ := mul_le_mul_of_nonneg_left h w404670.le
      _ = 1 := mul_inv_cancel₀ w404670.ne'
  obtain ⟨w762939, w932139, w842380, w972073, he1⟩ := w559600 w857782 w743664 he0 w251178
  have w417284 : (1 : ℝ) ≤ sc.G := w857782.trans w743664
  have hΛ : (sc.G / sc.e) ^ 20 ≤ sc.ω.Λ := sc.w659948
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) + 1 with w902749
  have hN1 : (1 : ℝ) ≤ N := by simp [w902749]; positivity
  have hN2 : (N : ℝ) ≤ 2 * sc.T := by
    have : (N : ℝ) = Fintype.card (Φ × Fin (r + 1)) + 1 := by simp [w902749]
    linarith
  set B := fun α : Φ × Fin (r + 1) => fun o => w177996 (A o) (w927692 v (lift (X o))) α with w332491
  have hentry : w667609 v ρ₀ (w122678 ρ₀ J) (v908891 X A) =
      (w381257 Finset.univ fun α => wt ρ₀ α • (J α).Y (B α)) ⊞₂ w392675 w.A.tow058570 (fun α o => A o α) (wt ρ₀) := by
    rw [← w955252 w.A.tow058570 ⟨2, by norm_num, by norm_num⟩ ρ₀ A hA]
    rfl
  have w582587 : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))),
      w.v090508 (wt ρ₀ α • (J α).Y (B α)) (sc.T * sc.G) (sc.T * sc.G) (sc.T * sc.e) := by
    intro α _
    refine w178017.v090508.mono (w := w) (w178017.v090508.smul w ((J α).approx _ (hB α)) (wt ρ₀ α)) ?_ ?_ ?_
    · exact mul_le_mul_of_nonneg_right (hwt α) (by linarith)
    · exact mul_le_mul_of_nonneg_right (hwt α) (by linarith)
    · exact mul_le_mul_of_nonneg_right (hwt α) he0.le
  have w665477 : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), (wt ρ₀ α • (J α).Y (B α)).v463997 = 0 := by
    intro α _
    rw [w560912.w064075, (J α).mean _ (hB α), mul_zero]
  obtain ⟨w112085, w812727⟩ := w.w250156 Finset.univ (N := N) (by simp [w902749]) (by simp [w902749])
    (fun α => wt ρ₀ α • (J α).Y (B α)) (fun _ => 1) sc.ω (e₁ := sc.e) w665477 w582587 (fun _ _ => le_rfl)
    (by nlinarith) (mul_nonneg w404670.le (by linarith)) (mul_pos w404670 he0) w706548 he0 rfl
    (w829121 w857782 w706548 w762939 w932139 w842380 he0 (le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) (w957931.trans w762939)) hN1
      (by linarith) w417284 hΛ)
  have w145429 : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))),
      w.v090508 (wt ρ₀ α • w851296 w.A.tow058570 (fun o => A o α)) (10 * sc.T ^ 6) (4000 * sc.T ^ 2)
        (sc.T * (sc.T ^ 3)⁻¹) := by
    intro α _
    have hH : H (fun o => A o α) ≤ sc.T ^ 2 := by
      refine (w883580.w340130 (w238798 α).1).trans ?_
      rw [ZMod.card]
      nlinarith [w463900 α]
    have w828013 : (sc.T ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ w857782)
    refine w178017.v090508.mono (w := w) (w178017.v090508.smul w (w443747 w (w238798 α).1 w857782 (by positivity) w828013 hH)
      (wt ρ₀ α)) ?_ ?_ ?_
    · rw [div_inv_eq_mul]
      calc (wt ρ₀ α : ℝ) * (10 * sc.T ^ 2 * sc.T ^ 3) ≤ sc.T * (10 * sc.T ^ 2 * sc.T ^ 3) :=
            mul_le_mul_of_nonneg_right (hwt α) (by positivity)
        _ = 10 * sc.T ^ 6 := by ring
    · calc (wt ρ₀ α : ℝ) * (2000 * (sc.T + 1)) ≤ sc.T * (2000 * (sc.T + 1)) :=
            mul_le_mul_of_nonneg_right (hwt α) (by positivity)
        _ ≤ 4000 * sc.T ^ 2 := by nlinarith
    · exact mul_le_mul_of_nonneg_right (hwt α) (by positivity)
  have w978589 : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))),
      (wt ρ₀ α • w851296 w.A.tow058570 (fun o => A o α)).v463997 = 0 := by
    intro α _
    have h0 : (w851296 w.A.tow058570 fun o => A o α).v463997 = 0 := (w.A.tow058570.w292090 (w437213 (w238798 α).1)).1
    rw [w560912.w064075, h0, mul_zero]
  obtain ⟨hPa, -⟩ := w.w250156 Finset.univ (N := N) (by simp [w902749]) (by simp [w902749])
    (fun α => wt ρ₀ α • w851296 w.A.tow058570 (fun o => A o α)) (fun _ => 1) sc.ω (e₁ := 1) w978589 w145429
    (fun _ _ => le_rfl) (by nlinarith [pow_le_pow_left₀ (by norm_num) w857782 6]) (by positivity) (by positivity)
    (by rw [mul_inv_le_iff₀ (by positivity)]; nlinarith [one_le_pow₀ w857782 (n := 2)]) one_pos rfl
    (w803398 w957931 hN1 hN2 w972073 hΛ)
  simp only [one_smul] at w112085 w812727 hPa
  have w556777 : w.v090508 (w392675 w.A.tow058570 (fun α o => A o α) (wt ρ₀)) _ _ _ := hPa
  set S₁ : ℝ := N * (sc.T * sc.G + 2) with hS₁
  set S₂ : ℝ := N * (10 * sc.T ^ 6 + 2) with hS₂
  set w508236 : ℝ := 2 * S₁ + 2 * S₂ + 2 with w773264
  set L : ℝ := sc.G / sc.e with hL
  have w807230 : 0 ≤ S₁ := mul_nonneg (Nat.cast_nonneg _) (by nlinarith)
  have w470871 : 0 ≤ S₂ := mul_nonneg (Nat.cast_nonneg _) (by positivity)
  have hK : 0 < (L ^ 10)⁻¹ := inv_pos.2 (pow_pos (div_pos (by linarith) he0) 10)
  have h3 := w.w950564 w112085 w556777 he0 (S := w508236) (by linarith) (by linarith) hK sc.ω
  have w264725 := v052466.w953472.v873474 sc.ω w812727 h3
  refine v052466.w953472.mono sc.ω w264725 ?_ ?_
  · exact w745615 w957931 w706548 w251178 w762939 w972073 w932139 w842380 he0 hN1 hN2 w417284 hΛ
  · intro P _ ⟨hPJ, w169846⟩
    have w387345 : (w381257 Finset.univ fun α => w.A.w420401 P (wt ρ₀ α • (J α).Y (B α))) =
        w381257 Finset.univ fun α => wt ρ₀ α • w.A.w420401 P ((J α).Y (B α)) := by
      congr 1
      funext α
      exact v746865.w817772 P _ _
    rw [w387345] at hPJ
    have w978027 : w.A.w420401 P (w392675 w.A.tow058570 (fun α o => A o α) (wt ρ₀)) =
        w392675 (w.A.res P) (fun α o => A o α) (wt ρ₀) := w679288 w P hAI (fun α => (w238798 α).1) (wt ρ₀)
    rw [w978027] at w169846
    rw [hentry]
    refine (dist_triangle _ (w.A.w420401 P (w381257 Finset.univ fun α => wt ρ₀ α • (J α).Y (B α)) ⊞₂
      w392675 (w.A.res P) (fun α o => A o α) (wt ρ₀)) _).trans ?_
    refine (add_le_add w169846 ((w933315 _ _ _ _).trans (add_le_add hPJ (le_of_eq (dist_self _))))).trans ?_
    exact w595755 w957931 w706548 w251178 he0 w762939 w972073 w932139 w842380 hN1 hN2 w417284

theorem w140006 {sc : w816080} (w890153 : w648824.w841544 sc) (v : v617641) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.w514595 sc (Q α) (g α)) (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : w131897 → ∀ α, ZMod (Q' α)) (A : w131897 → ∀ α, ZMod (Q α)) (w493827 : w369767 (v908891 X A)) :
    sc.ω.w953472 (sc.T ^ (-(1 / 2 : ℝ))) fun P => ∀ α, ∀ E' : w131897 → ZMod ((P : ℕ) ^ sc.n), w369767 E' →
      v780494 (fun o => E' o ≠ w398963 _ (w136914 fun o' => w177996 (A o') (w927692 v (lift (X o'))) α) o) ≤ 3 * (sc.T ^ 4)⁻¹ →
      dist (w.A.w420401 P ((J α).Y fun o => w177996 (A o) (w927692 v (lift (X o))) α)) (w.v439092 P sc.n (g α) E') ≤
        3 / sc.T := by
  classical
  have hT := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have w179835 : 0 < sc.T⁻¹ := by positivity
  have hτ' : sc.τ ≤ 3 * (sc.T ^ 4)⁻¹ := by
    have h0 : 0 ≤ sc.e / sc.T := div_nonneg sc.w126749.le w404670.le
    have h1 : sc.e / sc.T ≤ sc.T⁻¹ := by
      rw [div_le_iff₀ w404670]
      have : sc.T⁻¹ * sc.T = 1 := inv_mul_cancel₀ w404670.ne'
      have := sc.w174030
      rw [one_div] at this
      nlinarith
    have h2 := pow_le_pow_left₀ h0 h1 4
    have h3 : (0 : ℝ) ≤ (sc.T ^ 4)⁻¹ := by positivity
    rw [← inv_pow] at h3 ⊢
    linarith [sc.w840497]
  have hτ2 : 2 * (3 * (sc.T ^ 4)⁻¹) ≤ 1 := by
    have : (sc.T ^ 4)⁻¹ ≤ sc.T⁻¹ := by
      rw [← inv_pow]; exact pow_le_of_le_one w179835.le (by rw [inv_le_one₀ w404670]; linarith) (by norm_num)
    have : sc.T⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hT
    linarith
  have hP0 : ∀ P ∈ sc.ω.S, (0 : ℝ) < ((P : ℕ) : ℝ) := fun P _ => by exact_mod_cast P.prop.pos
  have w768970 : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := fun P hP =>
    pow_le_pow_left₀ (hP0 P hP).le (sc.w694196 P hP).2 _
  have hq : ∀ (q : ℕ) [NeZero q], 10 * sc.Y ^ sc.n ≤ sc.τ * q →
      ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / q ≤ sc.τ := by
    intro q _ hq P hP
    have w190203 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [div_le_iff₀ w190203]
    have := w768970 P hP
    have : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by have := hP0 P hP; positivity
    linarith
  have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
    intro P hP
    have h1 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (hP0 P hP) (sc.w694196 P hP).2
    have h2 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    calc (sc.n : ℝ) * Real.log P ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left h1 h2
      _ ≤ sc.T := sc.w746105
  have hN : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), sc.ω.w953472 sc.e fun P =>
      ∀ E' : w131897 → ZMod ((P : ℕ) ^ sc.n),
        w239044 (3 * (sc.T ^ 4)⁻¹) E' (w136914 fun o => w177996 (A o) (w927692 v (lift (X o))) α) →
        dist (w.A.w420401 P ((J α).Y fun o => w177996 (A o) (w927692 v (lift (X o))) α)) (w.v439092 P sc.n (g α) E') ≤
          sc.e + 4 * w001460 (2 * (3 * (sc.T ^ 4)⁻¹)) sc.T := by
    intro α _
    obtain ⟨J', hJ'⟩ := w178017.w223076.w124723 w (J α).tow223076 (J α).w321324 (J α).le_one hτ' hτ2
      (hq (Q α) (J α).hat) hh
    have h := J'.names _ (w741824 v X A w493827 α)
    rw [hJ'] at h
    exact h
  have w264725 := v052466.w600634 sc.ω Finset.univ (fun _ => sc.e) _ hN
  refine v052466.w953472.mono sc.ω w264725 ?_ ?_
  · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    exact w843638 w890153 hnm
  · intro P _ hP α E' w745764 hpr
    have h := hP α (Finset.mem_univ _) E' ⟨w745764, hpr⟩
    have hk := w380501 hT
    have he1 : sc.e ≤ sc.T⁻¹ := by have := sc.w174030; rwa [one_div] at this
    rw [div_eq_mul_inv]
    linarith


end w920300.Pair
