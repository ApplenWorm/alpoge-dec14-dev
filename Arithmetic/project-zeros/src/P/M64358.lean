module

public import P.M48366
import P.M17583
import P.M44968
import P.M19271
import P.M08298

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824.w540824

open w883580 w357961 w357961.w080701 w903466

variable {w : w883580.w178017} {sc : w816080}

private theorem w541478 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.w514595 sc q a)
    {X : w131897 → ZMod q} (hX : w369767 X) {Δ : Type} [Fintype Δ] {Z : w131897 → Δ} (w512847 : Loc Z) (hXZ : Indep X Z)
    (hH : H Z ≤ sc.G) (w568087 : Δ → ℤ) {τ₀ : ℝ} (w242663 : τ₀ ≤ 1 / 4) (hκ : ∀ c, |(w568087 c : ℝ)| ≤ τ₀ * q) {ϱ : ℝ≥0} (w041845 : ϱ ≤ 1) (w891735 : ∀ μ, a 0 μ ≤ ϱ) :
    dist (J.Y (v156606 X (w568087 ∘ Z)) ⊞₂ ϱ • w851296 w.A.tow058570 Z) (J.Y X ⊞₂ ϱ • w851296 w.A.tow058570 Z) ≤
      50 * sc.e + 20 * w176568 (2 * τ₀ + 2 * sc.τ) sc.T := by
  have hX' : w369767 (v156606 X (w568087 ∘ Z)) :=
    (Indep.w381272 hX hXZ fun c => Equiv.addRight ((w568087 c : ℤ) : ZMod q)).1
  have hτ : 0 < sc.τ := sc.w282656
  have w190203 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hT : 100 ≤ sc.T := sc.w487912
  have he : 0 < sc.e := sc.w126749
  have he1 : sc.e ≤ 1 := le_trans sc.w174030 (by rw [div_le_one (by linarith)]; linarith)
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have h1 : sc.e / sc.T ≤ 1 / 100 := by
      rw [div_le_iff₀ (by linarith)]; linarith only [he1, hT]
    have h2 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
      pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
    linarith [sc.w840497]
  have w012677 : 0 ≤ w176568 (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  by_cases hε : 2 * τ₀ + 2 * sc.τ ≤ 1 / 2
  swap
  ·
    push_neg at hε
    have hn₁ := w178017.w514595.w847700 w J hX'
    have hn₂ := w178017.w514595.w847700 w J hX
    have hd : dist (J.Y (v156606 X (w568087 ∘ Z)) ⊞₂ ϱ • w851296 w.A.tow058570 Z) (J.Y X ⊞₂ ϱ • w851296 w.A.tow058570 Z) ≤
        4 * √sc.T := by
      refine le_trans (w933315 _ _ _ _) ?_
      rw [dist_self, add_zero]
      refine le_trans (dist_triangle _ 0 _) ?_
      rw [dist_comm 0]
      change w225675 _ + w225675 _ ≤ _
      linarith
    have w316566 : 2 * τ₀ + 2 * sc.τ ≤ 1 := by linarith
    have w427748 : 0 ≤ Real.binEntropy (2 * τ₀ + 2 * sc.τ) := Real.binEntropy_nonneg (by linarith) w316566
    have hs : √(sc.T / 4) ≤ w176568 (2 * τ₀ + 2 * sc.τ) sc.T :=
      Real.sqrt_le_sqrt (by nlinarith only [w427748, hε, hT])
    have w122819 : √(sc.T / 4) = √sc.T / 2 := by
      rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have w941848 : 0 ≤ √sc.T := Real.sqrt_nonneg _
    linarith
  have w892596 : sc.ω.w953472 (1 / 2) fun P =>
      dist (w.A.w420401 P (J.Y (v156606 X (w568087 ∘ Z))) ⊞₂ w.A.w420401 P (ϱ • w851296 w.A.tow058570 Z))
        (w.A.w420401 P (J.Y X) ⊞₂ w.A.w420401 P (ϱ • w851296 w.A.tow058570 Z)) ≤
          2 * sc.e + 4 * w176568 (2 * τ₀ + 2 * sc.τ) sc.T := by
    have n₁ : sc.ω.w953472 sc.e _ := J.names _ hX'
    have n₂ : sc.ω.w953472 sc.e _ := J.names X hX
    refine v052466.w953472.mono sc.ω (v052466.w953472.v873474 sc.ω n₁ n₂)
      (by linarith [le_trans sc.w174030 (one_div_le_one_div_of_le (by norm_num) sc.w487912)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have w768970 : (P : ℝ) ≤ sc.Y := (sc.w694196 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.w899016 P hP
    obtain ⟨E, w904687, w478534, hE, w745764⟩ := w467527 hX hXZ w568087 hκ ((P : ℕ) ^ sc.n)
    obtain ⟨E'', w005286⟩ := w104564 (m := ((P : ℕ) ^ sc.n)) hX'
    have w125084 : ((((P : ℕ) ^ sc.n) : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ w190203]; push_cast
      have w773064 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) w768970 _
      linarith only [w773064, J.hat]
    have w710847 : τ₀ * q / q = τ₀ := by field_simp
    rw [w710847] at w745764
    have w783851 : w369767 (fun ω => E ω + ((w568087 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) :=
      (Indep.w381272 w904687 w478534 fun c => Equiv.addRight ((w568087 c : ℤ) : ZMod ((P : ℕ) ^ sc.n))).1
    have d₁ := h₁ E'' ⟨w005286.1, by linarith [w005286.2]⟩
    have d₂ := h₂ E ⟨w904687, by linarith⟩
    have hcone : w.v439092 P sc.n a (fun ω => E ω + ((w568087 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂
        ϱ • w851296 (w.A.res P) Z = w.v439092 P sc.n a E ⊞₂ ϱ • w851296 (w.A.res P) Z := by
      simp only [w178017.v439092, dif_pos h7]
      rw [← (w.core P).w740514 w512847, ← (w.core P).w460046, ← (w.core P).w046540, ← (w.core P).w046540]
      congr 1
      have := w883580.Cone.w465249 (w.sys P h7) (fun c => ((w568087 c : ℤ) : ZMod ((P : ℕ) ^ sc.n))) J.w321324
        (ϱ := ϱ) (fun μ _ => w891735 μ) w904687 w478534
      exact this
    have hp : v780494 (fun ω => E'' ω - (E ω + ((w568087 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) ≤ 2 * τ₀ + 2 * sc.τ := by
      have h0 := v724198.w814336 (fun ω => E ω + ((w568087 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) ≠
        w398963 ((P : ℕ) ^ sc.n) (w136914 (v156606 X (w568087 ∘ Z))) ω)
      have : v780494 (fun ω => E'' ω - (E ω + ((w568087 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) ≤
          v780494 (fun ω => E'' ω ≠ w398963 ((P : ℕ) ^ sc.n) (w136914 (v156606 X (w568087 ∘ Z))) ω) +
            v780494 (fun ω => E ω + ((w568087 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) ≠ w398963 ((P : ℕ) ^ sc.n) (w136914 (v156606 X (w568087 ∘ Z))) ω) :=
        v724198.w268309 (fun ω h1 h2 h3 => h3 (by push_neg at h1 h2; rw [h1, h2, sub_self]))
      linarith [w005286.2]
    have w496657 : Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) ≤ sc.T := by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have w011886 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by positivity) w768970
      have w143865 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
      linarith only [sc.w746105, mul_le_mul_of_nonneg_left w011886 w143865]
    have w132612 : 0 ≤ Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hH : H (fun ω => E'' ω - (E ω + ((w568087 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)))) ≤
        Real.binEntropy (v780494 fun ω => E'' ω - (E ω + ((w568087 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) +
          (v780494 fun ω => E'' ω - (E ω + ((w568087 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) *
            Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      w304879 (v724198.w863886 w005286.1.1 w783851.1 (fun a b => a - b)) 0
    have hp0 := v724198.w814336 (fun ω => E'' ω - (E ω + ((w568087 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0)
    have w427748 : Real.binEntropy (v780494 fun ω => E'' ω - (E ω + ((w568087 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) ≤
        Real.binEntropy (2 * τ₀ + 2 * sc.τ) :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, by linarith⟩ ⟨by linarith, by linarith⟩ hp
    have hmul := mul_le_mul hp w496657 w132612 (by linarith)
    have w245098 : dist (w.v439092 P sc.n a E'') (w.v439092 P sc.n a (fun ω => E ω + ((w568087 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)))) ≤
        4 * w176568 (2 * τ₀ + 2 * sc.τ) sc.T := by
      simp only [w178017.v439092, dif_pos h7]
      rw [(w.core P).w188693.dist_eq]
      refine le_trans (w883580.Cone.w575372 (w.sys P h7) J.w321324 (ϱ := ϱ) (fun μ _ => w891735 μ) w005286.1 w783851) ?_
      have hs := Real.sqrt_le_sqrt (show H (fun ω => E'' ω - (E ω + ((w568087 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)))) ≤
        Real.binEntropy (2 * τ₀ + 2 * sc.τ) + (2 * τ₀ + 2 * sc.τ) * sc.T by linarith)
      have w213400 : (ϱ : ℝ) ≤ 1 := by exact_mod_cast w041845
      have hs0 := Real.sqrt_nonneg (H fun ω => E'' ω - (E ω + ((w568087 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))))
      have w729198 : (0 : ℝ) ≤ ϱ := ϱ.coe_nonneg
      unfold w176568
      nlinarith
    rw [w.A.w817772, w405871 P w512847]
    calc dist (w.A.w420401 P (J.Y (v156606 X (w568087 ∘ Z))) ⊞₂ ϱ • w851296 (w.A.res P) Z) (w.A.w420401 P (J.Y X) ⊞₂ ϱ • w851296 (w.A.res P) Z)
        ≤ dist (w.A.w420401 P (J.Y (v156606 X (w568087 ∘ Z))) ⊞₂ ϱ • w851296 (w.A.res P) Z) (w.v439092 P sc.n a E'' ⊞₂ ϱ • w851296 (w.A.res P) Z) +
          dist (w.v439092 P sc.n a E'' ⊞₂ ϱ • w851296 (w.A.res P) Z)
            (w.v439092 P sc.n a (fun ω => E ω + ((w568087 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ ϱ • w851296 (w.A.res P) Z) +
          dist (w.v439092 P sc.n a (fun ω => E ω + ((w568087 (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ ϱ • w851296 (w.A.res P) Z)
            (w.A.w420401 P (J.Y X) ⊞₂ ϱ • w851296 (w.A.res P) Z) := dist_triangle4 _ _ _ _
      _ ≤ (sc.e + 0) + (4 * w176568 (2 * τ₀ + 2 * sc.τ) sc.T + 0) + (sc.e + 0) := by
          refine add_le_add (add_le_add (le_trans (w933315 _ _ _ _) ?_) (le_trans (w933315 _ _ _ _) ?_)) ?_
          · rw [dist_self]; exact add_le_add d₁ le_rfl
          · rw [dist_self]; exact add_le_add w245098 le_rfl
          · rw [hcone]
            refine le_trans (w933315 _ _ _ _) ?_
            rw [dist_self, dist_comm]; exact add_le_add d₂ le_rfl
      _ = 2 * sc.e + 4 * w176568 (2 * τ₀ + 2 * sc.τ) sc.T := by ring
  have hG : 100 ≤ sc.G := le_trans sc.w487912 sc.w935568
  have hF0 : (w851296 w.A.tow058570 Z).v463997 = 0 := (w.A.tow058570.w292090 (w437213 w512847)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have w922682 : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := w443747 w w512847 hsq he he1 (by rw [w922682]; exact hH)
  rw [w922682] at hFa
  have hsG : √sc.G ≤ sc.G :=
    calc √sc.G = √sc.G * 1 := by ring
      _ ≤ √sc.G * √sc.G := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = sc.G := Real.mul_self_sqrt (by linarith)
  have w213400 : (ϱ : ℝ) ≤ 1 := by exact_mod_cast w041845
  have w206081 := w178017.v090508.mono w (w178017.v090508.smul w hFa ϱ) (mul_le_of_le_one_left (by positivity) w213400)
    (mul_le_of_le_one_left (by positivity) w213400) (mul_le_of_le_one_left he.le w213400)
  have w378510 : (ϱ • w851296 w.A.tow058570 Z).v463997 = 0 := by rw [w560912.w064075, hF0, mul_zero]
  have key := w.w560566 sc (J.approx _ hX') (J.approx X hX) w378510 w206081
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _)) (by positivity)
    (by linarith only [hsG, hG]) w892596
  linarith

private theorem w918485 {x T : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ x) (hx : x ≤ 4 / T ^ 4) :
    w176568 x T ≤ 4 / (T * √T) := by
  have w404670 : 0 < T := by linarith
  have w216720 : 0 < T ^ 4 := pow_pos w404670 4
  have w828013 : 0 < T ^ 3 := pow_pos w404670 3
  have hx1 : x ≤ 1 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 4
    exact hx.trans (by rw [div_le_one w216720]; norm_num at h; linarith)
  have hb := w423174 h0 hx1
  have w341115 : x ^ ((3 : ℝ) / 4) ≤ 3 / T ^ 3 := by
    have h1 := Real.rpow_le_rpow h0 hx (by norm_num : (0 : ℝ) ≤ 3 / 4)
    rw [Real.div_rpow (by norm_num) w216720.le] at h1
    have h2 : (T ^ 4 : ℝ) ^ ((3 : ℝ) / 4) = T ^ 3 := by
      rw [← Real.rpow_natCast T 4, ← Real.rpow_mul w404670.le]
      norm_num
    have h3 : (4 : ℝ) ^ ((3 : ℝ) / 4) ≤ 3 := by
      have h4 : ((4 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) = 64 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      have h5 : 0 ≤ (4 : ℝ) ^ ((3 : ℝ) / 4) := by positivity
      by_contra hc
      push_neg at hc
      have w911673 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num : (4 : ℕ) ≠ 0)
      rw [h4] at w911673
      norm_num at w911673
    rw [h2] at h1
    exact h1.trans (div_le_div_of_nonneg_right h3 w828013.le)
  have w254762 : x * T ≤ 4 / T ^ 3 := by
    have w172530 : T ≠ 0 := w404670.ne'
    calc x * T ≤ 4 / T ^ 4 * T := mul_le_mul_of_nonneg_right hx w404670.le
      _ = 4 / T ^ 3 := by field_simp
  have hs : (4 / (T * √T)) ^ 2 = 16 / T ^ 3 := by
    rw [div_pow, mul_pow, Real.sq_sqrt w404670.le]
    ring
  have hsum : Real.binEntropy x + x * T ≤ (4 / (T * √T)) ^ 2 := by
    rw [hs]
    have e1 : 3 * (3 / T ^ 3) = 9 / T ^ 3 := by ring
    have e2 : 9 / T ^ 3 + 4 / T ^ 3 ≤ 16 / T ^ 3 := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) w828013.le
    nlinarith
  unfold w176568
  calc √(Real.binEntropy x + x * T) ≤ √((4 / (T * √T)) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = 4 / (T * √T) := Real.sqrt_sq (div_nonneg (by norm_num) (mul_nonneg w404670.le (Real.sqrt_nonneg _)))

theorem w116403 (hT : w841544 sc) {Q : ℕ} [NeZero Q] (w869645 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    {a : ℕ → ℝ → ℝ≥0} (J : w.w514595 sc Q a) {θ : ℝ≥0} (w328182 : ∀ m μ, a m μ ≤ θ) {A : w131897 → ZMod Q}
    (hA : w369767 A) {Δ : Type} [Fintype Δ] {β : w131897 → Δ} (hβ : Loc β) (w610600 : Indep A β)
    (hH : H β ≤ sc.T ^ (1 / 1000 : ℝ)) (κ : Δ → ℤ) (hκ : ∀ d, |(κ d : ℝ)| * sc.T ^ 4 ≤ Q) :
    dist (J.Y (v156606 A (κ ∘ β)) ⊞₂ θ • w851296 w.A.tow058570 β) (J.Y A ⊞₂ θ • w851296 w.A.tow058570 β) ≤
      v670591 sc 1 := by
  have w404670 : 0 < sc.T := by linarith [sc.w487912]
  have w879478 : 100 ≤ sc.T := sc.w487912
  have he := sc.w126749
  have w224057 : (10 : ℝ) ^ 12 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  obtain ⟨s, w333378⟩ : ∃ s : ℝ, s = sc.T ^ ((1 : ℝ) / 6) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [w333378]; exact Real.rpow_nonneg w404670.le _
  have w940935 : s ^ 6 = sc.T := by
    rw [w333378, ← Real.rpow_mul_natCast w404670.le]
    norm_num
  have w245923 : 100 ≤ s := by
    by_contra hlt
    push_neg at hlt
    have h := pow_lt_pow_left₀ hlt hs0 (by norm_num : (6 : ℕ) ≠ 0)
    rw [w940935] at h
    have : (100 : ℝ) ^ 6 = 10 ^ 12 := by norm_num
    linarith
  have w533691 : 0 < s := by linarith
  have w977415 : √sc.T = s ^ 3 := by
    rw [← w940935, show s ^ 6 = (s ^ 3) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have w032394 : v670591 sc 1 = (s ^ 2)⁻¹ := by
    unfold v670591
    rw [pow_one, Real.rpow_neg w404670.le]
    congr 1
    rw [w333378, ← Real.rpow_mul_natCast w404670.le]
    norm_num
  have w683786 : sc.e ≤ (s ^ 9)⁻¹ := by
    have w739633 : sc.T ^ (-20 : ℝ) = (s ^ 120)⁻¹ := by
      rw [Real.rpow_neg w404670.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← w940935, ← pow_mul]
    have h := hT.2.2
    rw [w739633] at h
    exact h.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num)))
  obtain ⟨τ₀, w235452⟩ : ∃ τ₀ : ℝ, τ₀ = 1 / sc.T ^ 4 := ⟨_, rfl⟩
  have w216720 : 0 < sc.T ^ 4 := pow_pos w404670 4
  have w647906 : 0 ≤ τ₀ := by rw [w235452]; positivity
  have hκ' : ∀ d, |(κ d : ℝ)| ≤ τ₀ * Q := fun d => by
    have h := hκ d
    rw [w235452, one_div, ← div_eq_inv_mul, le_div_iff₀ w216720]
    linarith
  have w242663 : τ₀ ≤ 1 / 4 := by
    rw [w235452]
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) w879478 4
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by norm_num at h; linarith)
  have hx : 2 * τ₀ + 2 * sc.τ ≤ 4 / sc.T ^ 4 := by
    have hτ := sc.w840497
    have he1 : sc.e ≤ 1 := le_trans sc.w174030 (by rw [div_le_one w404670]; linarith)
    have h1 : (sc.e / sc.T) ^ 4 ≤ 1 / sc.T ^ 4 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right (pow_le_one₀ he.le he1) w216720.le
    have h2 : 2 * (1 / sc.T ^ 4) + 2 * (1 / sc.T ^ 4) = 4 / sc.T ^ 4 := by ring
    rw [w235452]
    linarith
  have hf := w918485 w879478 (by linarith [sc.w282656]) hx
  have w636585 : 50 * sc.e + 20 * w176568 (2 * τ₀ + 2 * sc.τ) sc.T ≤ 130 * (s ^ 9)⁻¹ := by
    have h : 4 / (sc.T * √sc.T) = 4 * (s ^ 9)⁻¹ := by
      rw [w977415, ← w940935, ← pow_add]
      ring
    rw [h] at hf
    linarith
  have w837062 : H β ≤ sc.T := by
    have h := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ sc.T) (by norm_num : (1 / 1000 : ℝ) ≤ 1)
    rw [Real.rpow_one] at h
    exact hH.trans h
  have hHG : H β ≤ sc.G := w837062.trans sc.w935568
  have hA' : w369767 (v156606 A (κ ∘ β)) := (Indep.w381272 hA w610600 fun c => Equiv.addRight ((κ c : ℤ) : ZMod Q)).1
  have hinv : ∀ k : ℕ, (s ^ k)⁻¹ = s⁻¹ ^ k := fun k => (inv_pow s k).symm
  have hu0 : 0 < s⁻¹ := inv_pos.2 w533691
  have hu : s⁻¹ ≤ 1 / 100 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) w245923
  rw [w032394]
  rcases le_or_gt θ 1 with hθ | hθ
  · have h := w541478 J hA hβ w610600 hHG κ w242663 hκ' hθ (fun μ => w328182 0 μ)
    have h7 : 130 * s⁻¹ ^ 7 ≤ 1 := by
      have := pow_le_pow_left₀ hu0.le hu 7
      nlinarith
    have key : 130 * (s ^ 9)⁻¹ ≤ (s ^ 2)⁻¹ := by
      rw [hinv, hinv]
      have h2 := pow_pos hu0 2
      calc 130 * s⁻¹ ^ 9 = (130 * s⁻¹ ^ 7) * s⁻¹ ^ 2 := by ring
        _ ≤ 1 * s⁻¹ ^ 2 := mul_le_mul_of_nonneg_right h7 h2.le
        _ = s⁻¹ ^ 2 := one_mul _
    linarith
  · have h1 := w178017.w514595.w703757 w J hA hβ w610600 hHG κ w242663 hκ'
    have hn : |w225675 (J.Y (v156606 A (κ ∘ β))) ^ 2 - w225675 (J.Y A) ^ 2| ≤ 0 := by
      rw [show w225675 (J.Y (v156606 A (κ ∘ β))) = w225675 (J.Y A) from w920300.v477383.w414997 J.tow223076.tow889322 _ _ hA' hA]
      simp
    have hr := w920300.v476208.w191884 w.A.tow058570 hβ hA.1 w610600 (J.mean _ hA') (J.mean _ hA)
      (w755866 w.A.prod (J.mean _ hA)) (J.fix _ hA) w837062 (w178017.w514595.w847700 w J hA')
      (w178017.w514595.w847700 w J hA) h1 hn hθ.le
    rw [w977415] at hr
    have w081106 : 0 ≤ 50 * sc.e + 20 * w176568 (2 * τ₀ + 2 * sc.τ) sc.T := by
      have := Real.sqrt_nonneg (Real.binEntropy (2 * τ₀ + 2 * sc.τ) + (2 * τ₀ + 2 * sc.τ) * sc.T)
      unfold w176568
      linarith
    have h3 : 4 * (50 * sc.e + 20 * w176568 (2 * τ₀ + 2 * sc.τ) sc.T) * s ^ 3 ≤ 520 * s⁻¹ ^ 6 := by
      have h := mul_le_mul_of_nonneg_right w636585 (by positivity : (0 : ℝ) ≤ 4 * s ^ 3)
      have e1 : 130 * (s ^ 9)⁻¹ * (4 * s ^ 3) = 520 * s⁻¹ ^ 6 := by
        rw [hinv]
        field_simp
        ring
      nlinarith
    have h4 : 520 * s⁻¹ ^ 6 ≤ (s⁻¹ ^ 2) ^ 2 := by
      have h2 : 520 * s⁻¹ ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ hu0.le hu 2
        nlinarith
      have h5 := pow_pos hu0 4
      calc 520 * s⁻¹ ^ 6 = (520 * s⁻¹ ^ 2) * s⁻¹ ^ 4 := by ring
        _ ≤ 1 * s⁻¹ ^ 4 := mul_le_mul_of_nonneg_right h2 h5.le
        _ = (s⁻¹ ^ 2) ^ 2 := by ring
    rw [hinv]
    have hsq : dist (J.Y (v156606 A (κ ∘ β)) ⊞₂ θ • w851296 w.A.tow058570 β) (J.Y A ⊞₂ θ • w851296 w.A.tow058570 β) ^ 2 ≤
        (s⁻¹ ^ 2) ^ 2 := by linarith
    exact (pow_le_pow_iff_left₀ dist_nonneg (pow_pos hu0 2).le two_ne_zero).1 hsq

end w920300.w648824.w540824
