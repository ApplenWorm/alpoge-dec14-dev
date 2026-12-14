module

public import P.M24752
public import P.M30227
public import P.M23836
public import P.M38826
public import P.M61922
public import P.M01786
public import P.M07095
public import P.M48199
public import P.M24400
public import P.M33631

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v476208.w686663

open w883580 w357961 w357961.w080701 w903466

variable (w : w883580.w178017) {σ : Type} [Fintype σ] [DecidableEq σ]

set_option maxHeartbeats 800000 in
theorem w198584 {sc : w816080} {q : σ → ℕ} [∀ α, NeZero (q α)] {s : σ → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.w514595 sc (q α) (s α)) {B : ∀ α, w131897 → ZMod (q α)} (hB : w369767 fun ω α => B α ω)
    (hq : ∀ α, (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / q α) ≤ sc.τ / 4)
    (hN : 10 * (Fintype.card σ : ℝ) ≤ sc.T) {Γ : Type} {V : w131897 → Γ}
    (hV : Loc V) (w760078 : H V ≤ sc.T) (x : w.A.M.F) {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hP : sc.ω.w953472 (1 / 4) fun P =>
      ∀ E : σ → w131897 → ZMod ((P : ℕ) ^ sc.n), w369767 (fun ω α => E α ω) →
        (∀ α, v780494 (fun ω => E α ω ≠ w398963 _ (w136914 (B α)) ω) ≤ sc.τ) →
        w530770 (w.A.w420401 P x) (w851296 (w.A.res P) V) ≤
          A * w530770 (w381257 Finset.univ fun α => w.v439092 P sc.n (s α) (E α)) (w851296 (w.A.res P) V) + δ) :
    w530770 x (w851296 w.A.tow058570 V) ≤
      A * w530770 (w.v377735 J B) (w851296 w.A.tow058570 V) + δ + 100 * A * sc.e * sc.T * Fintype.card σ := by
  classical
  set N := Fintype.card σ with w204067
  have hT : 100 ≤ sc.T := sc.w487912
  have w743664 : sc.T ≤ sc.G := sc.w935568
  have he : 0 < sc.e := sc.w126749
  have w251178 : sc.e ≤ 1 / sc.T := sc.w174030
  have he1 : sc.e ≤ 1 / 100 := w251178.trans (one_div_le_one_div_of_le (by norm_num) hT)
  have hG : 100 ≤ sc.G := hT.trans w743664
  have w054511 : √sc.T ^ 2 = sc.T := Real.sq_sqrt (by linarith)
  have w234203 : 0 ≤ √sc.T := Real.sqrt_nonneg _
  have w941848 : 1 ≤ √sc.T := by nlinarith only [w054511, w234203, hT]
  have hsq : √sc.T ≤ sc.T := by nlinarith only [w941848, w234203, w054511]
  set f := w851296 w.A.tow058570 V with w059655
  have w706527 : w225675 f ^ 2 = H V := w761826 hV
  have w900305 : 0 ≤ w225675 f := w603083 f
  have w581550 : w225675 f ≤ √sc.T := by nlinarith only [w706527, w760078, w054511, w900305, w234203]
  have w127870 : ∀ (P : Nat.Primes) (a b : w.A.M.F), w530770 a b ≤ w530770 (w.A.w420401 P a) (w.A.w420401 P b) := by
    intro P a b
    have h1 := v758105 a b
    have h2 := v758105 (w.A.w420401 P a) (w.A.w420401 P b)
    rw [v746865.w466093, v746865.w466093] at h2
    have h3 := w.w429674 P a b
    have h4 := dist_nonneg (x := w.A.w420401 P a) (y := w.A.w420401 P b)
    nlinarith
  have w059889 : ∀ P ∈ sc.ω.S, ∃ E : σ → w131897 → ZMod ((P : ℕ) ^ sc.n), w369767 (fun ω α => E α ω) ∧
      ∀ α, v780494 (fun ω => E α ω ≠ w398963 _ (w136914 (B α)) ω) ≤ sc.τ := by
    intro P hP
    haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have w768970 : (P : ℝ) ≤ sc.Y := (sc.w694196 P hP).2
    have hP0 : (0 : ℝ) ≤ P := by positivity
    have w773064 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
      push_cast
      exact pow_le_pow_left₀ hP0 w768970 _
    have w597482 : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) w773064
    have hle : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.τ * q α := fun α => by
      have := (J α).hat
      linarith
    have hm : ∀ α, (P : ℕ) ^ sc.n ≤ q α := fun α => by
      have h1 := hle α
      have w190203 : (0 : ℝ) ≤ q α := Nat.cast_nonneg _
      have w551961 := sc.w282656
      have hτ1 : sc.τ ≤ 1 := by
        have h0 : 0 ≤ sc.e / sc.T := div_nonneg he.le (by linarith)
        have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        exact sc.w840497.trans (pow_le_one₀ h0 h1)
      have h2 : sc.τ * q α ≤ q α := by nlinarith
      have h3 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ q α := h1.trans h2
      exact_mod_cast h3
    obtain ⟨E, w904687, w748464⟩ := w177933 hB hm
    refine ⟨E, w904687, fun α => (w748464 α).trans ?_⟩
    have w190203 : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    rw [div_le_iff₀ w190203]
    exact hle α
  rcases isEmpty_or_nonempty σ with hσ | hσ
  ·
    have w719483 : w.v377735 J B = 0 := by
      unfold w178017.v377735 w381257
      simp [Finset.univ_eq_empty]
    obtain ⟨P, w572634, w717890⟩ := v052466.w953472.exists sc.ω hP (by norm_num)
    obtain ⟨E, w904687, w748464⟩ := w059889 P w572634
    have w819175 : (w381257 Finset.univ fun α => w.v439092 P sc.n (s α) (E α)) = 0 := by
      unfold w381257
      simp [Finset.univ_eq_empty]
    have h1 := w717890 E w904687 w748464
    rw [w819175] at h1
    have h2 : w530770 (0 : (w.A.res P).M.F) (w851296 (w.A.res P) V) = 0 := by simp
    have h3 : w530770 (0 : w.A.M.F) f = 0 := by simp
    have h4 : w530770 x f ≤ w530770 (w.A.w420401 P x) (w851296 (w.A.res P) V) := by
      rw [← w405871 P hV]
      exact w127870 P x f
    have w595136 : (N : ℝ) = 0 := by simp [w204067, Fintype.card_eq_zero]
    rw [w719483, h3, w595136]
    rw [h2] at h1
    linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Fintype.card_pos
  have w842823 : sc.e ≤ N * sc.e := le_mul_of_one_le_left he.le hN1
  have hNe : (N : ℝ) * sc.e ≤ 1 / 10 := by
    have h1 : (N : ℝ) * sc.e ≤ N * (1 / sc.T) := mul_le_mul_of_nonneg_left w251178 (by positivity)
    have h2 : (N : ℝ) * (1 / sc.T) ≤ 1 / 10 := by
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have w729139 : 10 * (N : ℝ) ≤ sc.G := hN.trans w743664
  have w145841 : ∀ α, w369767 (B α) := w644756 hB
  obtain ⟨w595570, hcomm⟩ := w.w250156 Finset.univ (N := N) le_rfl Fintype.card_pos
    (fun α => (J α).Y (B α)) (fun _ => 1) sc.ω (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e) (e₁ := sc.e / 4)
    (S := N * (sc.G + 2)) (fun α _ => (J α).mean _ (w145841 α)) (fun α _ => (J α).approx _ (w145841 α))
    (fun _ _ => le_rfl) (by linarith) (by linarith) he (by linarith) (by positivity) rfl
    (w071776 hG he he1 hN1 w729139 sc.w659948)
  simp only [one_smul] at w595570 hcomm
  obtain ⟨w912200, w790301⟩ : ∃ b : ℝ, b = (N : ℝ) * sc.G + 2000 * N * (N * (sc.G + 2)) *
      Real.log (2 * (N * (sc.G + 2)) / sc.e) := ⟨_, rfl⟩
  have w363308 : w.v090508 (w.v377735 J B) (2 * (N * (sc.G + 2))) w912200 (20 * N * sc.e) := by
    rw [w790301]
    exact w595570
  obtain ⟨w439279, hBf⟩ : ∃ b : ℝ, b = 2000 * (√sc.T + 1) := ⟨_, rfl⟩
  have hf : w.v090508 f (10 * √sc.T ^ 2 / sc.e) w439279 sc.e := by
    rw [hBf]
    exact w443747 w hV w941848 he (by linarith) (by rw [w054511]; exact w760078)
  have w647859 : w225675 (w.v377735 J B) ≤ 2 * N * √sc.T := by
    have h1 := w883580.w175431.w954858 Finset.univ fun α => (J α).Y (B α)
    have h2 : ∑ α ∈ Finset.univ, w225675 ((J α).Y (B α)) ≤ ∑ _α ∈ Finset.univ, 2 * √sc.T :=
      Finset.sum_le_sum fun α _ => (J α).w847700 w (w145841 α)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← w204067] at h2
    have h3 : w225675 (w.v377735 J B) = w225675 (w381257 Finset.univ fun α => (J α).Y (B α)) := rfl
    linarith
  obtain ⟨u, w428303⟩ : ∃ u, u = sc.G / sc.e := ⟨_, rfl⟩
  have w219420 : u * sc.e = sc.G := by rw [w428303, div_mul_cancel₀ _ he.ne']
  have hu : 10 ^ 4 ≤ u := by rw [w428303, le_div_iff₀ he]; linarith only [he1, hG]
  have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu
  have hΛ : u ^ 20 ≤ sc.ω.Λ := by rw [w428303]; exact sc.w659948
  have w690464 : 100 * sc.G ≤ u := by nlinarith [w219420, he1, hu0]
  have hu2 : 10 ^ 8 ≤ u ^ 2 := by nlinarith [hu]
  have w409883 : (N : ℝ) * (sc.G + 2) ≤ sc.G * sc.G := by
    have h1 := mul_le_mul (show (N : ℝ) ≤ sc.G / 10 by linarith) (show sc.G + 2 ≤ 2 * sc.G by linarith)
      (by linarith) (by linarith)
    have h2 := mul_self_nonneg sc.G
    linarith
  have w694443 : sc.G * sc.G ≤ u ^ 2 := by
    have w356173 : sc.G ≤ u := by linarith
    have h1 := mul_le_mul w356173 w356173 (by linarith) (by linarith)
    nlinarith only [h1]
  have w619914 : (N : ℝ) * (sc.G + 2) ≤ u ^ 2 := w409883.trans w694443
  obtain ⟨w467740, hSp⟩ : ∃ S : ℝ, S = 3 * u ^ 2 := ⟨_, rfl⟩
  obtain ⟨w764377, w697374⟩ : ∃ d : ℝ, d = sc.e / 100 := ⟨_, rfl⟩
  have w742940 : 0 < w764377 := by rw [w697374]; positivity
  have hS1 : 2 * (N * (sc.G + 2)) + 2 * w764377 ≤ w467740 := by rw [hSp, w697374]; linarith
  have w897961 : 10 * √sc.T ^ 2 / sc.e ≤ 10 * u := by
    rw [w054511, w428303, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right w743664 he.le) (by norm_num)
  have hS2 : 10 * √sc.T ^ 2 / sc.e + 2 * w764377 ≤ w467740 := by
    have h1 := mul_le_mul_of_nonneg_left hu hu0.le
    have h2 : u * u = u ^ 2 := by ring
    rw [hSp, w697374]; linarith
  obtain ⟨y, z, hy, hz, -, -, -, hrp⟩ := w.w063073 w363308 hf w742940 hS1 hS2
  obtain ⟨K, w347109⟩ : ∃ K : ℝ, K = sc.e / (8 * w467740) := ⟨_, rfl⟩
  have w337369 : 0 < w467740 := by rw [hSp]; positivity
  have hK : 0 < K := by rw [w347109]; positivity
  have w361449 : 8 * w467740 * K = sc.e := by rw [w347109]; field_simp
  have w531659 : (w912200 + w439279 + 2000 * w467740 * (2 * w467740 / w764377)) / (K * sc.ω.Λ) ≤ 1 / 10 := by
    have hpos : 0 < 2 * (N * (sc.G + 2)) / sc.e := by positivity
    have w463900 := Real.log_le_sub_one_of_pos hpos
    have w823810 : 0 ≤ Real.log (2 * (N * (sc.G + 2)) / sc.e) :=
      Real.log_nonneg (by
        have h1 := mul_le_mul hN1 hG (by norm_num) (by linarith)
        rw [le_div_iff₀ he]; linarith)
    have w015907 : u ^ 3 * sc.e = u ^ 2 * sc.G := by rw [← w219420]; ring
    have hA : 2 * (N * (sc.G + 2)) / sc.e ≤ 2 * u ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_left hG (sq_nonneg u)
      rw [div_le_iff₀ he]; linarith
    have w070485 : (N : ℝ) ≤ u := by linarith
    have hB1 : 2000 * N * (N * (sc.G + 2)) * Real.log (2 * (N * (sc.G + 2)) / sc.e) ≤
        2000 * u * u ^ 2 * (2 * u ^ 3) := by
      have a1 : 2000 * (N : ℝ) ≤ 2000 * u := by linarith
      have a2 : 2000 * (N : ℝ) * (N * (sc.G + 2)) ≤ 2000 * u * u ^ 2 :=
        mul_le_mul a1 w619914 (by positivity) (by positivity)
      exact mul_le_mul a2 (by linarith) w823810 (by positivity)
    have w347809 : (N : ℝ) * sc.G ≤ u ^ 2 := by
      have h0 : (0 : ℝ) ≤ N := by positivity
      linarith
    have w623182 : w912200 ≤ u ^ 2 + 4000 * u ^ 6 := by
      rw [w790301]
      have : 2000 * u * u ^ 2 * (2 * u ^ 3) = 4000 * u ^ 6 := by ring
      linarith
    have w079947 : w439279 ≤ 4000 * u := by rw [hBf]; linarith
    have hq3 : 2 * w467740 / w764377 ≤ 600 * u ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_left hG (sq_nonneg u)
      rw [div_le_iff₀ w742940, hSp, w697374]; linarith
    have w578794 : 2000 * w467740 * (2 * w467740 / w764377) ≤ 3600000 * u ^ 5 := by
      have := mul_le_mul_of_nonneg_left hq3 (by positivity : (0 : ℝ) ≤ 2000 * w467740)
      have w574061 : 2000 * (3 * u ^ 2) * (600 * u ^ 3) = 3600000 * u ^ 5 := by ring
      rw [hSp] at this ⊢
      linarith
    have hp2 : u ^ 2 ≤ u ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hp1 : u ^ 1 ≤ u ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have w729210 : u ^ 5 ≤ u ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    rw [pow_one] at hp1
    have hHs : w912200 + w439279 + 2000 * w467740 * (2 * w467740 / w764377) ≤ 10 ^ 7 * u ^ 6 := by linarith
    have w007448 : K * u ^ 20 ≤ K * sc.ω.Λ := mul_le_mul_of_nonneg_left hΛ hK.le
    have w455298 : K * u ^ 20 = sc.G * u ^ 17 / 24 := by
      rw [w347109, hSp, ← w219420]; field_simp; ring
    have w063739 : 10 ^ 8 ≤ u ^ 11 := by
      have := pow_le_pow_left₀ (by norm_num) hu 11
      norm_num at this
      linarith
    have w911673 : 0 ≤ u ^ 6 := by positivity
    have w299581 : u ^ 6 * 10 ^ 8 ≤ u ^ 17 := by
      have := mul_le_mul_of_nonneg_left w063739 w911673
      have w672676 : u ^ 6 * u ^ 11 = u ^ 17 := by ring
      linarith
    have w755086 : 100 * u ^ 17 ≤ sc.G * u ^ 17 := mul_le_mul_of_nonneg_right hG (by positivity)
    rw [div_le_iff₀ (mul_pos hK (lt_of_lt_of_le (by positivity) hΛ))]
    linarith
  have w599502 : sc.ω.w953472 (∑ _α ∈ Finset.univ, sc.e) fun P => ∀ α ∈ Finset.univ,
      ∀ E : w131897 → ZMod ((P : ℕ) ^ sc.n), w239044 sc.τ E (w136914 (B α)) →
        dist (w.A.w420401 P ((J α).Y (B α))) (w.v439092 P sc.n (s α) E) ≤ sc.e :=
    v052466.w600634 sc.ω Finset.univ (fun _ => sc.e)
      (fun α P => ∀ E : w131897 → ZMod ((P : ℕ) ^ sc.n), w239044 sc.τ E (w136914 (B α)) →
        dist (w.A.w420401 P ((J α).Y (B α))) (w.v439092 P sc.n (s α) E) ≤ sc.e)
      fun α _ => (J α).names (B α) (w145841 α)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← w204067] at w599502
  have w264725 := v052466.w953472.v873474 sc.ω (v052466.w953472.v873474 sc.ω (v052466.w953472.v873474 sc.ω hP w599502) hcomm)
    (v052466.w953472.mono sc.ω (hrp sc.ω K hK) w531659 fun _ _ h => h)
  obtain ⟨P, w572634, ⟨⟨w717890, w773064⟩, hPc⟩, w513159⟩ := v052466.w953472.exists sc.ω w264725 (by linarith)
  obtain ⟨E, w904687, w748464⟩ := w059889 P w572634
  set w568150 := w851296 (w.A.res P) V with w575380
  have hrf : w.A.w420401 P f = w568150 := w405871 P hV
  have w778100 : w225675 w568150 = w225675 f := by rw [← hrf, v746865.w466093]
  set pop := w.v377735 J B with w109048
  set C := w381257 Finset.univ fun α => w.v439092 P sc.n (s α) (E α) with w328731
  set w661631 := w381257 Finset.univ fun α => w.A.w420401 P ((J α).Y (B α)) with w139107
  have s1 : w530770 x f ≤ w530770 (w.A.w420401 P x) w568150 := by rw [← hrf]; exact w127870 P x f
  have s2 : w530770 (w.A.w420401 P x) w568150 ≤ A * w530770 C w568150 + δ := w717890 E w904687 w748464
  have w784561 : dist C w661631 ≤ N * sc.e := by
    have h1 := w920300.w568902.w196889 Finset.univ
      (fun α => w.v439092 P sc.n (s α) (E α)) (fun α => w.A.w420401 P ((J α).Y (B α)))
    have h2 : ∑ α ∈ Finset.univ, dist (w.v439092 P sc.n (s α) (E α)) (w.A.w420401 P ((J α).Y (B α))) ≤
        ∑ _α ∈ Finset.univ, sc.e := Finset.sum_le_sum fun α hα => by
      rw [dist_comm]
      exact w773064 α hα (E α) ⟨w644756 w904687 α, w748464 α⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← w204067] at h2
    linarith only [h1, h2]
  have w467552 : dist w661631 (w.A.w420401 P pop) ≤ 20 * N * sc.e + sc.e / 4 := by
    rw [dist_comm]; exact hPc
  have w385885 : dist C (w.A.w420401 P pop) ≤ 22 * (N * sc.e) := by
    refine (dist_triangle C w661631 (w.A.w420401 P pop)).trans ((add_le_add w784561 w467552).trans ?_)
    linarith only [w842823, he]
  have w624511 : w530770 C w568150 ≤ w530770 (w.A.w420401 P pop) w568150 + w225675 w568150 * dist C (w.A.w420401 P pop) := by
    have h1 := w000746 w568150 C (w.A.w420401 P pop)
    rw [w044525 w568150, w044525 w568150] at h1
    exact sub_le_iff_le_add'.mp h1
  have hd := w513159.2
  rw [w361449] at hd
  have u1 : w530770 (w.A.w420401 P pop) w568150 ≤
      w530770 (w.A.w420401 P y) w568150 + w225675 w568150 * dist (w.A.w420401 P pop) (w.A.w420401 P y) := by
    have h1 := w000746 w568150 (w.A.w420401 P pop) (w.A.w420401 P y)
    rw [w044525 w568150, w044525 w568150] at h1
    exact sub_le_iff_le_add'.mp h1
  have w780697 : w530770 (w.A.w420401 P y) w568150 ≤
      w530770 (w.A.w420401 P y) (w.A.w420401 P z) + w225675 (w.A.w420401 P y) * dist w568150 (w.A.w420401 P z) := by
    have h1 := w000746 (w.A.w420401 P y) w568150 (w.A.w420401 P z)
    exact sub_le_iff_le_add'.mp h1
  have w991243 : w530770 (w.A.w420401 P y) (w.A.w420401 P z) ≤ w530770 y z + sc.e / 2 := by
    have h1 := v758105 y z
    have h2 := v758105 (w.A.w420401 P y) (w.A.w420401 P z)
    rw [v746865.w466093, v746865.w466093] at h2
    linarith only [h1, h2, hd]
  have u4 : w530770 y z ≤ w530770 pop z + w225675 z * dist y pop := by
    have h1 := w000746 z y pop
    rw [w044525 z, w044525 z] at h1
    exact sub_le_iff_le_add'.mp h1
  have w801816 : w530770 pop z ≤ w530770 pop f + w225675 pop * dist z f := by
    have h1 := w000746 pop z f
    exact sub_le_iff_le_add'.mp h1
  have w690640 : (N : ℝ) ≤ N * sc.T := le_mul_of_one_le_right (by linarith) (by linarith)
  have w239729 : (N : ℝ) * sc.e ≤ N / 100 := by
    have := mul_le_mul_of_nonneg_left he1 (by positivity : (0 : ℝ) ≤ N)
    linarith only [this]
  have w316566 : dist y pop ≤ 21 * (N * sc.e) := by rw [w697374] at hy; exact hy.trans (by linarith only [w842823, he])
  have hε2 : dist z f ≤ 2 * sc.e := by rw [w697374] at hz; exact hz.trans (by linarith only [he])
  have hb1 : dist (w.A.w420401 P pop) (w.A.w420401 P y) ≤ 21 * (N * sc.e) := by
    rw [dist_comm]; exact (w.w429674 P y pop).trans w316566
  have hb2 : dist w568150 (w.A.w420401 P z) ≤ 2 * sc.e := by
    rw [← hrf]; exact (w.w429674 P f z).trans (by rw [dist_comm]; exact hε2)
  have w664361 : w225675 pop ≤ 2 * N * sc.T := by
    have : 2 * (N : ℝ) * √sc.T ≤ 2 * N * sc.T := mul_le_mul_of_nonneg_left hsq (by positivity)
    linarith only [this, w647859]
  have hny : w225675 (w.A.w420401 P y) ≤ 3 * N * sc.T := by
    rw [v746865.w466093]
    have h1 := dist_triangle y pop 0
    have h2 : w225675 y = dist y 0 := rfl
    have h3 : w225675 pop = dist pop 0 := rfl
    linarith only [h1, h2, h3, w664361, w316566, w239729, w690640, hN1]
  have hnz : w225675 z ≤ 2 * sc.T := by
    have h1 := dist_triangle z f 0
    have h2 : w225675 z = dist z 0 := rfl
    have h3 : w225675 f = dist f 0 := rfl
    linarith only [h1, h2, h3, w581550, hε2, hsq, he1, hT]
  have w075623 : w225675 w568150 ≤ sc.T := by rw [w778100]; linarith only [w581550, hsq]
  have w404670 : 0 ≤ sc.T := by linarith only [hT]
  have w047994 : w225675 w568150 * dist C (w.A.w420401 P pop) ≤ 22 * (N * sc.e * sc.T) := by
    have := mul_le_mul w075623 w385885 dist_nonneg w404670
    linarith only [this]
  have w260135 : w225675 w568150 * dist (w.A.w420401 P pop) (w.A.w420401 P y) ≤ 21 * (N * sc.e * sc.T) := by
    have := mul_le_mul w075623 hb1 dist_nonneg w404670
    linarith only [this]
  have w645496 : w225675 (w.A.w420401 P y) * dist w568150 (w.A.w420401 P z) ≤ 6 * (N * sc.e * sc.T) := by
    have := mul_le_mul hny hb2 dist_nonneg (by positivity)
    linarith only [this]
  have w239012 : w225675 z * dist y pop ≤ 42 * (N * sc.e * sc.T) := by
    have := mul_le_mul hnz w316566 dist_nonneg (by positivity)
    linarith only [this]
  have w210908 : w225675 pop * dist z f ≤ 4 * (N * sc.e * sc.T) := by
    have := mul_le_mul w664361 hε2 dist_nonneg (by positivity)
    linarith only [this]
  have w881752 : sc.e / 2 ≤ N * sc.e * sc.T := by
    have : N * sc.e ≤ N * sc.e * sc.T := le_mul_of_one_le_right (by positivity) (by linarith)
    linarith only [this, w842823, he]
  have hchain : w530770 C w568150 ≤ w530770 pop f + 100 * (N * sc.e * sc.T) := by
    have h0 : 0 ≤ N * sc.e * sc.T := by positivity
    linarith only [w624511, u1, w780697, w991243, u4, w801816, w047994, w260135, w645496, w239012, w210908, w881752, h0]
  have hA' := mul_le_mul_of_nonneg_left hchain hA
  linarith only [s1, s2, hA']

end w920300.v476208.w686663
