module
public import P.M47972
public import P.M63690
public import P.M30227
public import P.M03106
public import P.M34394
public import P.M65340
public import P.M61614
public import P.M06724

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w903466

theorem w101841.w928858 {Y : Type} [MetricSpace Y] [w903466 Y] [v767560 Y] {κ : Type} (s : Finset κ) (a v' M : Y)
    (u : κ → Y) {γ e : ℝ} (hu : ∀ k ∈ s, γ - e ≤ w530770 a (u k)) (hM : w381257 s u ⊞₂ v' = M) :
    s.card * (γ - e) ≤ (w225675 a ^ 2 + w225675 M ^ 2) / 2 - w530770 a v' := by
  have h1 : ∑ k ∈ s, (γ - e) ≤ ∑ k ∈ s, w530770 a (u k) := Finset.sum_le_sum hu
  have h2 := w667358 a s u
  have h3 := w828581 a (w381257 s u) v'
  rw [hM] at h3
  have h4 : w530770 a M ≤ (w225675 a ^ 2 + w225675 M ^ 2) / 2 := by
    have := v758105 a M
    nlinarith [sq_nonneg (dist a M)]
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  linarith

theorem w101841.w961742 {Y : Type} [MulAction ↥w328301 Y] [MetricSpace Y] [w903466 Y] [v767560 Y] [IsIsometricSMul ↥w328301 Y]
    [SMulCommClass ↥w328301 ℝ≥0 Y] {Γ : Type} {Z : w131897 → Γ} {x y : Y} (hx : w080701.v050344 Z x)
    (hy : w080701.v050344 Z y) : w080701.v050344 Z (x ⊞₂ y) := fun g hg => by rw [w497732, hx g hg, hy g hg]

theorem w101841.w542168 {Y : Type} [MulAction ↥w328301 Y] [MetricSpace Y] [w903466 Y] [v767560 Y] [IsIsometricSMul ↥w328301 Y]
    [SMulCommClass ↥w328301 ℝ≥0 Y] {Γ : Type} {Z : w131897 → Γ} {x : Y} (c : ℝ≥0) (hx : w080701.v050344 Z x) :
    w080701.v050344 Z (c • x) := fun g hg => by rw [smul_comm, hx g hg]

theorem w101841.w310088 {Y : Type} [MulAction ↥w328301 Y] [MetricSpace Y] [w903466 Y] [v767560 Y] [IsIsometricSMul ↥w328301 Y]
    [SMulCommClass ↥w328301 ℝ≥0 Y] {Γ : Type} {Z : w131897 → Γ} {ι : Type} (s : Finset ι) (u : ι → Y)
    (hu : ∀ i, w080701.v050344 Z (u i)) : w080701.v050344 Z (w381257 s u) := fun g hg => by
  rw [w093033]; congr 1; funext i; exact hu i g hg

theorem w101841.w648343 {K : Type} [Field K] (W : w058570 K) {ι : Type} (s : Finset ι) (u : ι → W.M.F)
    (hu : ∀ i, (u i).v463997 = 0) : (w381257 s u).v463997 = 0 := by
  unfold w381257
  induction s.toList with
  | nil => simp [w560912.w745794]
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, w560912.w115079, ih, hu, add_zero]

theorem w101841.w665673 {Γ Δ : Type} {Y : w131897 → Δ} {Z : w131897 → Γ} (f : Γ → Δ) (h : ∀ ω, Y ω = f (Z ω)) : w704569 Y Z :=
  fun ω ω' e => by rw [h, h, e]

theorem w101841.w805896 {σ : Type} [Fintype σ] (n : ℕ) (hn : 1 ≤ n) {T w689893 σ₀ w425015 κ₁ κ₂ A B G F w586492 : ℝ}
    (Lv w649985 w924442 : σ → ℝ) (s : σ → ℝ) (hT : 1 / 4 ≤ T) (w013688 : 0 ≤ w689893) (hLP : w689893 ≤ T) 
    (w980278 : ∀ α, Lv α ≤ T) (hs0 : ∀ α, 0 ≤ s α) (hκ₁ : 0 ≤ κ₁) (w645331 : 0 ≤ σ₀)
    (w018247 : 0 ≤ w425015) (hS2 : ∀ α, w649985 α ≤ 4 * T) (w346592 : ∀ α, w924442 α ≤ κ₂) (w985184 : ∀ α, |w924442 α| ≤ 2 * T)
    (hA : A ^ 2 = ∑ α, (w649985 α + (n : ℝ) ^ 2 * Lv α + 2 * n * w924442 α + n * w689893))
    (hB : B ≤ √((Fintype.card σ : ℝ) * T))
    (w130404 : (n : ℝ) * (G - (√(Fintype.card σ : ℝ) * (σ₀ + n * w425015) * B + A * (√(Fintype.card σ : ℝ) * w425015))) ≤
      (A ^ 2 + ∑ α, ((n : ℝ) * w689893 + (n : ℝ) ^ 2 * Lv α)) / 2 - F)
    (hF : ∑ α, (1 - s α) * (((n : ℝ) - 2) * w689893 + (n : ℝ) ^ 2 * Lv α - 2 * n * κ₁) ≤ F) (hg : w586492 ≤ G) :
    w586492 ≤ ∑ α, s α * (w689893 + n * Lv α) +
      (Fintype.card σ : ℝ) * (κ₂ + 2 * κ₁ + 4 * T / n + 10 * n * T * (σ₀ + w425015)) := by
  set C : ℝ := (Fintype.card σ : ℝ) with w517777
  have w819175 : 0 ≤ C := by positivity
  have w404670 : 0 ≤ T := by linarith
  have w143865 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsum : (A ^ 2 + ∑ α, ((n : ℝ) * w689893 + (n : ℝ) ^ 2 * Lv α)) / 2 -
      ∑ α, (1 - s α) * (((n : ℝ) - 2) * w689893 + (n : ℝ) ^ 2 * Lv α - 2 * n * κ₁) ≤
      n * ∑ α, s α * (w689893 + n * Lv α) + C * (n * κ₂ + 2 * n * κ₁ + 4 * T) := by
    rw [hA, ← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
    have hCK : n * ∑ α, s α * (w689893 + n * Lv α) + C * (n * κ₂ + 2 * n * κ₁ + 4 * T) =
        ∑ α, ((n : ℝ) * (s α * (w689893 + n * Lv α)) + (n * κ₂ + 2 * n * κ₁ + 4 * T)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hCK]
    refine Finset.sum_le_sum fun α _ => ?_
    have w759487 : ((n : ℝ) * (s α * (w689893 + n * Lv α)) + (n * κ₂ + 2 * n * κ₁ + 4 * T)) -
        ((w649985 α + (n : ℝ) ^ 2 * Lv α + 2 * n * w924442 α + n * w689893 + (n * w689893 + (n : ℝ) ^ 2 * Lv α)) / 2 -
          (1 - s α) * (((n : ℝ) - 2) * w689893 + (n : ℝ) ^ 2 * Lv α - 2 * n * κ₁)) =
        2 * (T - w689893) + 2 * (s α * w689893) + n * (κ₂ - w924442 α) + 2 * (n * s α * κ₁) + (2 * T - w649985 α / 2) := by ring
    have p1 : 0 ≤ s α * w689893 := mul_nonneg (hs0 α) w013688
    have p2 : 0 ≤ (n : ℝ) * (κ₂ - w924442 α) := mul_nonneg w143865.le (sub_nonneg.mpr (w346592 α))
    have w042049 : 0 ≤ (n : ℝ) * s α * κ₁ := mul_nonneg (mul_nonneg w143865.le (hs0 α)) hκ₁
    linarith [hS2 α]
  have key : G - (√C * (σ₀ + n * w425015) * B + A * (√C * w425015)) ≤ ∑ α, s α * (w689893 + n * Lv α) +
      C * (κ₂ + 2 * κ₁ + 4 * T / n) := by
    rw [← mul_le_mul_iff_of_pos_left w143865]
    have h : (n : ℝ) * (∑ α, s α * (w689893 + n * Lv α) + C * (κ₂ + 2 * κ₁ + 4 * T / n)) =
        n * ∑ α, s α * (w689893 + n * Lv α) + C * (n * κ₂ + 2 * n * κ₁ + 4 * T) := by
      field_simp
    rw [h]; linarith
  have w010422 : A ≤ (n + 3) * (√C * √T) := by
    have hA2 : A ^ 2 ≤ ((n + 3) * (√C * √T)) ^ 2 := by
      rw [hA, mul_pow, mul_pow, Real.sq_sqrt w819175, Real.sq_sqrt w404670]
      have hCK : ((n : ℝ) + 3) ^ 2 * (C * T) = ∑ _α : σ, ((n : ℝ) + 3) ^ 2 * T := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      rw [hCK]
      refine Finset.sum_le_sum fun α _ => ?_
      have w759487 : ((n : ℝ) + 3) ^ 2 * T - (w649985 α + (n : ℝ) ^ 2 * Lv α + 2 * n * w924442 α + n * w689893) =
          (4 * T - w649985 α) + (n : ℝ) ^ 2 * (T - Lv α) + 2 * n * (2 * T - w924442 α) + n * (T - w689893) + n * T + 5 * T := by
        ring
      have p1 : 0 ≤ (n : ℝ) ^ 2 * (T - Lv α) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (w980278 α))
      have p2 : 0 ≤ 2 * (n : ℝ) * (2 * T - w924442 α) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr (abs_le.mp (w985184 α)).2)
      have w042049 : 0 ≤ (n : ℝ) * (T - w689893) := mul_nonneg w143865.le (sub_nonneg.mpr hLP)
      have w182631 : 0 ≤ (n : ℝ) * T := mul_nonneg w143865.le w404670
      linarith [hS2 α]
    have hb : 0 ≤ (n + 3) * (√C * √T) := by positivity
    nlinarith
  have hr : √T ≤ 2 * T := by
    have h12 : 1 / 2 ≤ √T := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith [Real.sq_sqrt w404670]
  have w522544 : 0 ≤ √C * (σ₀ + n * w425015) := by positivity
  have he : √C * (σ₀ + n * w425015) * B + A * (√C * w425015) ≤ C * (10 * n * T * (σ₀ + w425015)) := by
    have h1 : √C * (σ₀ + n * w425015) * B ≤ √C * (σ₀ + n * w425015) * (√C * √T) := by
      rw [← Real.sqrt_mul w819175]; exact mul_le_mul_of_nonneg_left hB w522544
    have h2 : A * (√C * w425015) ≤ (n + 3) * (√C * √T) * (√C * w425015) :=
      mul_le_mul_of_nonneg_right w010422 (by positivity)
    calc √C * (σ₀ + n * w425015) * B + A * (√C * w425015)
        ≤ √C * (σ₀ + n * w425015) * (√C * √T) + (n + 3) * (√C * √T) * (√C * w425015) := add_le_add h1 h2
      _ = (√C * √C) * √T * (σ₀ + (2 * n + 3) * w425015) := by ring
      _ = C * √T * (σ₀ + (2 * n + 3) * w425015) := by rw [Real.mul_self_sqrt w819175]
      _ ≤ C * (2 * T) * (σ₀ + (2 * n + 3) * w425015) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr w819175) (by positivity)
      _ ≤ C * (10 * n * T * (σ₀ + w425015)) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ w819175
        have w087246 : 0 ≤ T * σ₀ * ((n : ℝ) - 1) := mul_nonneg (mul_nonneg w404670 w645331) (sub_nonneg.mpr hn1)
        have w105579 : 0 ≤ T * w425015 * ((n : ℝ) - 1) := mul_nonneg (mul_nonneg w404670 w018247) (sub_nonneg.mpr hn1)
        have w358612 : 0 ≤ T * σ₀ := mul_nonneg w404670 w645331
        nlinarith
  have hsplit : C * (κ₂ + 2 * κ₁ + 4 * T / n + 10 * n * T * (σ₀ + w425015)) =
      C * (κ₂ + 2 * κ₁ + 4 * T / n) + C * (10 * n * T * (σ₀ + w425015)) := by ring
  rw [hsplit]
  linarith

variable (w : w178017)

theorem w877536 {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (v α)]
    (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (w131897 → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α))
    (hS0 : ∀ α X, w369767 X → (S α X).v463997 = 0) {X : ∀ α, w131897 → ZMod (q α)} (hX : w369767 fun ω α => X α ω)
    (P : Nat.Primes) (w233073 : σ → ℝ≥0) (hsi : ∀ α, w233073 α ≤ 1) (n : ℕ) (hn : 1 ≤ n) {T τ σ₀ κ₁ κ₂ : ℝ}
    (hT : ∀ α, Real.log ((P : ℕ) * q α) ≤ T) (hτ : ∀ α, (P : ℝ) / Ω α ≤ τ) (w682388 : τ ≤ 1 / 4)
    (hnorm : ∀ α, w225675 (S α (X α)) ≤ 2 * √T)
    (hshift : ∀ α (Δ : Type) [Fintype Δ] (Z : w131897 → Δ) (κ : Δ → ℤ), Indep (X α) Z → Loc Z →
      H Z ≤ n * Real.log P → (∀ c, 0 ≤ κ c ∧ κ c < P) →
      dist (S α (v156606 (X α) (κ ∘ Z)) ⊞₂ w851296 w.A.tow058570 Z) (S α (X α) ⊞₂ w851296 w.A.tow058570 Z) ≤ σ₀)
    (hpos : ∀ α (Δ : Type) (Z : w131897 → Δ), Loc Z → H Z ≤ T → -κ₁ ≤ w530770 (S α (X α)) (w851296 w.A.tow058570 Z))
    (w346592 : ∀ α, w530770 (S α (X α)) (w851296 w.A.tow058570 (w659160 (Ω α) (v α) (X α))) ≤ κ₂) :
    w530770 (w.A.w420401 P (w381257 Finset.univ (fun α => S α (X α)) ⊞₂
          (n : ℝ≥0) • w851296 w.A.tow058570 (fun ω α => w659160 (Ω α) (v α) (X α) ω)))
             (w381257 Finset.univ fun α => w233073 α • w851296 (w.A.res P)
               (v908891 (w398963 (P : ℕ) (w136914 (X α))) (w659160 (Ω α) (v α) (X α)))) ≤
      ∑ α, (w233073 α : ℝ) * (Real.log P + n * Real.log (v α)) +
        Fintype.card σ * (κ₂ + 2 * κ₁ + 4 * T / n + 10 * n * T * (σ₀ + 2 * w176568 (2 * τ) T)) := by
  classical
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α₀⟩⟩
  · simp [w381257, Finset.univ_eq_empty]
  have hPz : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  obtain ⟨w815779, hXI⟩ := w834876.mp hX
  obtain ⟨w654877, w527015, w894875⟩ := w264918 (Fin n → σ → ZMod (P : ℕ)) hX.1
  have w300802 : Indep (fun ω α => X α ω) w654877 := w894875.symm
  have w335131 : w369767 (v908891 (fun ω α => X α ω) w654877) := w250976.mpr ⟨hX, w527015, w300802⟩
  have hK : ∃ a : w637941 P, a ≠ 0 ∧ a ≠ 1 := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (w637941 P))
    exact ⟨a, fun h => ha (by simp [h]), fun h => ha (by simp [h])⟩
  have hP2 : (2 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.two_le
  have w094685 : ∀ α, (1 : ℝ) ≤ (q α : ℝ) := fun α => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q α))
  have hv1 : ∀ α, (1 : ℝ) ≤ (v α : ℝ) := fun α => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (v α))
  have w008990 : ∀ α, (v α : ℝ) ≤ q α := by
    intro α
    have w976298 : 1 ≤ Ω α := by
      rcases Nat.eq_zero_or_pos (Ω α) with h | h
      · exact absurd (by rw [hq α, h, zero_mul]) (NeZero.ne (q α))
      · exact h
    have : v α ≤ q α := by rw [hq α]; exact Nat.le_mul_of_pos_left _ w976298
    exact_mod_cast this
  have hLP : Real.log P ≤ T :=
    le_trans (Real.log_le_log (by linarith) (by nlinarith [w094685 α₀])) (hT α₀)
  have w980278 : ∀ α, Real.log (v α) ≤ T := fun α =>
    le_trans (Real.log_le_log (by linarith [hv1 α]) (by nlinarith [w008990 α, hv1 α])) (hT α)
  have w013688 : 0 ≤ Real.log P := Real.log_nonneg (by linarith)
  have w387506 : ∀ α, 0 ≤ Real.log (v α) := fun α => Real.log_nonneg (hv1 α)
  have w749456 : 1 / 4 ≤ T := by
    have h2 : Real.log 2 ≤ Real.log ((P : ℕ) * q α₀) :=
      Real.log_le_log (by norm_num) (by nlinarith [w094685 α₀])
    linarith [Real.log_two_gt_d9, hT α₀]
  have w404670 : 0 ≤ T := by linarith
  have hLc : Loc (fun _ : w131897 => ()) := (w815779 α₀).1.comp (fun _ => ())
  have hκ₁ : 0 ≤ κ₁ := by
    have h := hpos α₀ Unit (fun _ => ()) hLc (by
      have := w340130 (Γ := Unit) hLc
      simp at this; linarith)
    rw [w246748, w087532] at h; linarith
  have w795201 : ∀ α, Indep (X α) w654877 := fun α => w300802.mono (fun _ _ h => congrFun h α) (fun _ _ h => h)
  have w645331 : 0 ≤ σ₀ := by
    have h := hshift α₀ Unit (fun _ => ()) (fun _ => 0) ((w795201 α₀).mono (fun _ _ h => h) (fun _ _ _ => rfl))
      hLc (by
        have := w340130 (Γ := Unit) hLc
        simp at this; nlinarith [w013688])
      (fun _ => ⟨le_refl _, by exact_mod_cast P.2.pos⟩)
    exact le_trans dist_nonneg h
  set w060009 : w131897 → ∀ α, ZMod (q α) := fun ω α => X α ω with w071188
  set y := w381257 Finset.univ (fun α => S α (X α)) ⊞₂
    (n : ℝ≥0) • w851296 w.A.tow058570 (fun ω α => w659160 (Ω α) (v α) (X α) ω) with w198322
  have w403742 : Loc (fun ω α => w659160 (Ω α) (v α) (X α) ω) :=
    Loc.v361912 fun α => (w815779 α).1.comp (fun x : ZMod (q α) => (((x.val / Ω α : ℕ)) : ZMod (v α)))
  have w043907 : w080701.v050344 w060009 y := by
    refine w101841.w961742 (w101841.w310088 _ _ fun α => ?_) (w101841.w542168 _ ?_)
    · exact ((hS α).v062926 (w815779 α)).mono (w101841.w665673 (fun x => x α) fun _ => rfl)
    · exact (w866599 w403742).mono (w101841.w665673 (fun x α => (((x α).val / Ω α : ℕ) : ZMod (v α))) fun _ => rfl)
  have hy0 : y.v463997 = 0 := by
    have hV0 : (w851296 w.A.tow058570 (fun ω α => w659160 (Ω α) (v α) (X α) ω)).v463997 = 0 :=
      (w.A.tow058570.w292090 (w437213 w403742)).1
    rw [w560912.w115079, w560912.w064075, w101841.w648343 w.A.tow058570 _ _ fun α => hS0 α _ (w815779 α), hV0]
    simp
  set w683382 := w101841.w788184 w Ω v S X w654877 with w465220
  have hreg : y ⊞₂ w851296 w.A.tow058570 w654877 = w381257 Finset.univ w683382 := w101841.w154686 w hq S hS hS0 w335131
  set ω := w381257 Finset.univ w683382 with w151379
  set v0 := w381257 Finset.univ fun α => w233073 α • w851296 (w.A.res P) (v908891 (w398963 (P : ℕ) (w136914 (X α))) (w659160 (Ω α) (v α) (X α)))
    with w974897
  set w425015 := 2 * w176568 (2 * τ) T with w018247
  set C : ℝ := (Fintype.card σ : ℝ) with w517777
  set δ := √C * (σ₀ + n * w425015) with w930953
  have hγ : w530770 (w.A.w420401 P y) v0 ≤ w530770 (w.A.w420401 P ω) v0 := by
    have hr := w794591 P w043907 hy0 w300802 w527015.1 1
    rw [one_smul, one_smul, hreg] at hr
    rw [hr, w044525 (w.A.w420401 P y ⊞₂ _), w044525 (w.A.w420401 P y)]
    have h1 := w828581 v0 (w.A.w420401 P y) (w851296 (w.A.res P) w654877)
    have h2 : 0 ≤ w530770 v0 (w851296 (w.A.res P) w654877) := by
      rw [w044525]
      refine le_trans ?_ (w667358 (w851296 (w.A.res P) w654877) Finset.univ _)
      refine Finset.sum_nonneg fun α _ => ?_
      rw [w659468, (w878789 (Z' := v908891 (w398963 (P : ℕ) (w136914 (X α))) (w659160 (Ω α) (v α) (X α))) (w300802.symm.mono (fun _ _ h => h) (w101841.w665673
        (fun x => Prod.mk ((((x α).val : ℕ) : ℤ) : ZMod (P : ℕ)) (((x α).val / Ω α : ℕ) : ZMod (v α))) fun _ => rfl))).2]
      simp
    linarith
  choose g hg using fun k : Fin n => w493543 hX w300802 k
  set u : Fin n → (w.A.res P).M.F := fun k => w381257 Finset.univ fun α =>
    w233073 α • w851296 (w.A.res P) (v908891 (w948005 (P : ℕ) n Ω v X w654877 (.inl (k, α))) (w948005 (P : ℕ) n Ω v X w654877 (.inr α)))
    with w657862
  have w399197 : ∀ k, dist (g k • ω) ω ≤ δ := fun k =>
    w101841.w496003 w hq S hS hS0 P w335131 hT hτ w682388 hshift k (g k) (hg k)
  have w210360 : w225675 v0 ≤ √(C * T) := w101841.w735748 (w.A.res P) hK hq hX P w233073 hsi hT
  have w631324 : ∀ k, dist (g k • v0) (u k) ≤ √C * w425015 := fun k =>
    w101841.w758443 (w.A.res P) hK hq P w335131 w233073 hsi hT hτ w682388 k (g k) (hg k)
  have hgn : ∀ k, w225675 (g k • v0) = w225675 v0 := fun k => by
    have h := w446982 (g k) v0 v0
    rw [w206583, w206583] at h
    exact (sq_eq_sq₀ (w603083 _) (w603083 _)).mp h
  have w522544 : 0 ≤ δ := le_trans dist_nonneg (w399197 ⟨0, hn⟩)
  have hu : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      w530770 (w.A.w420401 P ω) v0 - (δ * w225675 v0 + w225675 ω * (√C * w425015)) ≤ w530770 (w.A.w420401 P ω) (u k) := by
    intro k _
    have e1 : w530770 (w.A.w420401 P ω) v0 = w530770 (w.A.w420401 P (g k • ω)) (g k • v0) := by
      rw [w484024, w446982]
    have e2 := w000746 (g k • v0) (w.A.w420401 P (g k • ω)) (w.A.w420401 P ω)
    have w694113 : dist (w.A.w420401 P (g k • ω)) (w.A.w420401 P ω) ≤ δ := le_trans (w.w429674 P _ _) (w399197 k)
    have w033666 := w000746 (w.A.w420401 P ω) (g k • v0) (u k)
    rw [v746865.w466093] at w033666
    rw [w044525 (g k • v0), w044525 (g k • v0), hgn] at e2
    have h5 : w225675 v0 * dist (w.A.w420401 P (g k • ω)) (w.A.w420401 P ω) ≤ δ * w225675 v0 := by
      rw [mul_comm δ]; exact mul_le_mul_of_nonneg_left w694113 (w603083 _)
    have w911673 : w225675 ω * dist (g k • v0) (u k) ≤ w225675 ω * (√C * w425015) :=
      mul_le_mul_of_nonneg_left (w631324 k) (w603083 _)
    linarith
  have hM := w101841.w016139 (w.A.res P) hK hq w335131 w233073 hsi
  have w509288 := w101841.w171369 (w.A.res P) hK hq (X := X) (P := (P : ℕ)) w335131
  have hv' := w101841.w951626 w hq S hS hS0 P hn w335131 w233073 hsi hκ₁ hT hpos
  have w897446 := w101841.w892211 w hq S hS hS0 w335131
  have w130404 := w101841.w928858 Finset.univ (w.A.w420401 P ω) _ _ u hu hM
  rw [Finset.card_univ, Fintype.card_fin, v746865.w466093, w509288] at w130404
  have w819175 : 0 ≤ C := by positivity
  have w143865 : (0 : ℝ) < n := by exact_mod_cast hn
  have w176120 : 0 ≤ w425015 := by rw [w018247, w176568]; positivity
  have w433115 : w225675 ω ^ 2 = ∑ α, (w225675 (S α (X α)) ^ 2 + (n : ℝ) ^ 2 * Real.log (v α) +
      2 * n * w530770 (S α (X α)) (w851296 w.A.tow058570 (w659160 (Ω α) (v α) (X α))) + n * Real.log P) := w897446
  have hS2 : ∀ α, w225675 (S α (X α)) ^ 2 ≤ 4 * T := fun α => by
    have h := pow_le_pow_left₀ (w603083 (S α (X α))) (hnorm α) 2
    rwa [mul_pow, Real.sq_sqrt w404670, show (2 : ℝ) ^ 2 = 4 by norm_num] at h
  have w737560 : ∀ α, w225675 (w851296 w.A.tow058570 (w659160 (Ω α) (v α) (X α))) ≤ √T := fun α => by
    have hL : Loc (w659160 (Ω α) (v α) (X α)) :=
      (w815779 α).1.comp (fun x : ZMod (q α) => (((x.val / Ω α : ℕ)) : ZMod (v α)))
    rw [← Real.sqrt_sq (w603083 _), w761826 hL]
    refine Real.sqrt_le_sqrt (le_trans (w340130 hL) ?_)
    rw [ZMod.card]; exact w980278 α
  have w939350 : ∀ α, |w530770 (S α (X α)) (w851296 w.A.tow058570 (w659160 (Ω α) (v α) (X α)))| ≤ 2 * T := fun α => by
    refine le_trans (w248048 _ _) ?_
    calc w225675 (S α (X α)) * w225675 (w851296 w.A.tow058570 (w659160 (Ω α) (v α) (X α)))
        ≤ (2 * √T) * √T := mul_le_mul (hnorm α) (w737560 α) (w603083 _) (by positivity)
      _ = 2 * T := by rw [mul_assoc, Real.mul_self_sqrt w404670]
  exact w101841.w805896 n hn (Lv := fun α => Real.log (v α)) (w649985 := fun α => w225675 (S α (X α)) ^ 2)
    (w924442 := fun α => w530770 (S α (X α)) (w851296 w.A.tow058570 (w659160 (Ω α) (v α) (X α)))) (s := fun α => (w233073 α : ℝ))
    w749456 w013688 hLP w980278 (fun α => (w233073 α).2) hκ₁ w645331 w176120 hS2 w346592 w939350 w433115 w210360 w130404 hv' hγ

end w883580
