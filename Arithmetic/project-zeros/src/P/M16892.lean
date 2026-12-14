module

public import P.M24752
public import P.M30227
public import P.M23836
public import P.M38826
public import P.M61922
public import P.M30471
public import P.M14253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v476208

open w883580 w357961 w357961.w080701 w903466

variable (w : w883580.w178017)

theorem w934199 (P : Nat.Primes) (a b : w.A.M.F) :
    w530770 a b ≤ w530770 (w.A.w420401 P a) (w.A.w420401 P b) := by
  have h1 := v758105 a b
  have h2 := v758105 (w.A.w420401 P a) (w.A.w420401 P b)
  rw [v746865.w466093, v746865.w466093] at h2
  have h3 := w.w429674 P a b
  have h4 := dist_nonneg (x := w.A.w420401 P a) (y := w.A.w420401 P b)
  nlinarith

theorem w542868 (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {ξ η : ℕ → ℝ → ℝ≥0} (hξ : w849085 n ξ)
    (hη : w849085 n η) (hle : ∀ m μ, ξ m μ ≤ η m μ) {E : w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 E)
    {Γ : Type} {V : w131897 → Γ} (hV : Loc V) :
    w530770 (w.v439092 P n ξ E) (w851296 (w.A.res P) V) ≤ w530770 (w.v439092 P n η E) (w851296 (w.A.res P) V) := by
  unfold w178017.v439092
  rw [dif_pos h7, dif_pos h7, ← (w.core P).w740514 hV, ((w.core P).w870966 _ _).1,
    ((w.core P).w870966 _ _).1]
  exact w674235 (w.sys P h7) hξ hη hle hE hV

theorem w555643 {sc : w816080} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.w514595 sc q a)
    {X : w131897 → ZMod q} (hX : w369767 X) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    ∃ E : w131897 → ZMod ((P : ℕ) ^ sc.n), w239044 sc.τ E (w136914 X) := by
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E, hE⟩ := w104564 (m := (P : ℕ) ^ sc.n) hX
  refine ⟨E, hE.mono ?_⟩
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have w768970 : (P : ℝ) ≤ sc.Y := (sc.w694196 P hP).2
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have w773064 : ((P : ℕ) ^ sc.n : ℕ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ hP0 w768970 _
  have w046396 := J.hat
  have hτ := sc.w282656
  rw [div_le_iff₀ hq]
  have w597482 : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) w773064
  push_cast at w773064 ⊢
  nlinarith

theorem w443139 {sc : w816080} {q : ℕ} [NeZero q] {ξ η : ℕ → ℝ → ℝ≥0} (J : w.w514595 sc q ξ)
    (J' : w.w514595 sc q η) (hle : ∀ m μ, ξ m μ ≤ η m μ) {X : w131897 → ZMod q} (hX : w369767 X) {Γ : Type}
    {V : w131897 → Γ} (hV : Loc V) (w760078 : H V ≤ sc.T) :
    w530770 (J.Y X) (w851296 w.A.tow058570 V) ≤ w530770 (J'.Y X) (w851296 w.A.tow058570 V) + 1000 * sc.e * sc.T := by
  have hT : 100 ≤ sc.T := sc.w487912
  have w743664 : sc.T ≤ sc.G := sc.w935568
  have he : 0 < sc.e := sc.w126749
  have w251178 : sc.e ≤ 1 / sc.T := sc.w174030
  have he1 : sc.e ≤ 1 / 100 :=
    le_trans w251178 (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hG : 100 ≤ sc.G := le_trans hT w743664
  have hΛ : (sc.G / sc.e) ^ 20 ≤ sc.ω.Λ := sc.w659948
  obtain ⟨t, w467053⟩ : ∃ t, t = sc.G / sc.e := ⟨_, rfl⟩
  rw [← w467053] at hΛ
  have w449538 : t * sc.e = sc.G := by rw [w467053, div_mul_cancel₀ _ he.ne']
  have ht : 10 ^ 4 ≤ t := by rw [w467053, le_div_iff₀ he]; linarith only [he1, hG]
  have w112793 : sc.G ≤ t := by
    rw [w467053, le_div_iff₀ he]
    have h1 := mul_le_mul_of_nonneg_left he1 (by linarith : (0 : ℝ) ≤ sc.G)
    linarith only [h1, hG]
  have w846707 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have w000344 : t ≤ t ^ 3 := by
    have h1 : (1 : ℝ) ≤ t := by linarith
    nlinarith [mul_nonneg (mul_nonneg w846707.le (sub_nonneg.2 h1)) (by linarith : (0 : ℝ) ≤ t + 1)]
  have w054511 : √sc.T ^ 2 = sc.T := Real.sq_sqrt (by linarith)
  have w234203 : 0 ≤ √sc.T := Real.sqrt_nonneg _
  have w941848 : 1 ≤ √sc.T := by nlinarith only [w054511, w234203, hT]
  have hsq : √sc.T ≤ sc.T := by nlinarith only [w941848, w234203, w054511]
  set f := w851296 w.A.tow058570 V with w059655
  have w706527 : w225675 f ^ 2 = H V := w761826 hV
  have w900305 : 0 ≤ w225675 f := w603083 f
  have w581550 : w225675 f ≤ √sc.T := by nlinarith only [w706527, w760078, w054511, w900305, w234203]
  have hf : w.v090508 f (10 * √sc.T ^ 2 / sc.e) (2000 * (√sc.T + 1)) sc.e :=
    w443747 w hV w941848 he (by linarith) (by rw [w054511]; exact w760078)
  have hx' : w.v090508 (J'.Y X) sc.G sc.G sc.e := J'.approx X hX
  have w719159 : w225675 (J'.Y X) ≤ 2 * √sc.T := J'.w847700 w hX
  obtain ⟨δ, w276276⟩ : ∃ δ, δ = sc.e / 100 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [w276276]; positivity
  have hS1 : sc.G + 2 * δ ≤ 12 * t := by rw [w276276]; linarith
  have w421401 : sc.T / sc.e ≤ t := by rw [w467053]; exact div_le_div_of_nonneg_right w743664 he.le
  have hS2 : 10 * √sc.T ^ 2 / sc.e + 2 * δ ≤ 12 * t := by
    have w754179 : 10 * √sc.T ^ 2 / sc.e = 10 * (sc.T / sc.e) := by rw [w054511]; ring
    rw [w754179, w276276]; linarith
  obtain ⟨y, z, hy, hz, -, -, -, hm⟩ := w.w063073 hx' hf hδ hS1 hS2
  obtain ⟨K, w347109⟩ : ∃ K, K = sc.e ^ 2 / (8 * (12 * t)) := ⟨_, rfl⟩
  have hK : 0 < K := by rw [w347109]; positivity
  have hSK : 8 * (12 * t) * K = sc.e ^ 2 := by rw [w347109]; field_simp
  have hq : 2 * (12 * t) / δ ≤ 2400 * t ^ 2 := by
    have h1 : 2400 * t ^ 2 * δ = 24 * t * sc.G := by rw [w276276, ← w449538]; ring
    rw [div_le_iff₀ hδ, h1]; nlinarith only [w846707, hG]
  have hH : sc.G + 2000 * (√sc.T + 1) + 2000 * (12 * t) * (2 * (12 * t) / δ) ≤ 10 ^ 8 * t ^ 3 := by
    have h1 : 2000 * (12 * t) * (2 * (12 * t) / δ) ≤ 2000 * (12 * t) * (2400 * t ^ 2) :=
      mul_le_mul_of_nonneg_left hq (by linarith)
    have h2 : 2000 * (12 * t) * (2400 * t ^ 2) = 57600000 * t ^ 3 := by ring
    linarith only [h1, h2, hsq, w743664, w112793, w000344, w846707, ht]
  have w216465 : 1 ≤ K * t ^ 4 := by
    have h1 : K * t ^ 4 = sc.G ^ 2 * t / 96 := by rw [w347109, ← w449538]; field_simp; ring
    have w688451 : (10 : ℝ) ^ 4 ≤ sc.G ^ 2 := by nlinarith only [hG]
    rw [h1, le_div_iff₀ (by norm_num)]; nlinarith only [w688451, ht]
  have w531659 := w968767 ht (by norm_num) hH w216465 hΛ
  have w892596 := v052466.w953472.v873474 sc.ω (v052466.w953472.v873474 sc.ω (J.names X hX) (J'.names X hX)) (hm sc.ω K hK)
  obtain ⟨P, hP, ⟨w273250, w567046⟩, -, hd⟩ := v052466.w953472.exists sc.ω w892596 (by linarith)
  rw [hSK] at hd
  obtain ⟨E, hE⟩ := w555643 w J hX hP
  have h7 : 7 ≤ (P : ℕ) := sc.ω.w899016 P hP
  set w568150 := w851296 (w.A.res P) V with w575380
  have hrf : w.A.w420401 P f = w568150 := w405871 P hV
  have w778100 : w225675 w568150 = w225675 f := by rw [← hrf, v746865.w466093]
  have hx := w273250 E hE
  have w800127 := w567046 E hE
  have s1 : w530770 (J.Y X) f ≤ w530770 (w.A.w420401 P (J.Y X)) w568150 := by
    rw [← hrf]; exact w934199 w P _ _
  have s2 : w530770 (w.A.w420401 P (J.Y X)) w568150 ≤ w530770 (w.v439092 P sc.n ξ E) w568150 + w225675 w568150 * sc.e := by
    have h1 := w000746 w568150 (w.A.w420401 P (J.Y X)) (w.v439092 P sc.n ξ E)
    rw [w044525 w568150, w044525 w568150] at h1
    have h2 := mul_le_mul_of_nonneg_left hx (w603083 w568150)
    linarith only [h1, h2]
  have w624511 := w542868 w P h7 J.w321324 J'.w321324 hle hE.w405995 hV
  have w886459 : w530770 (w.v439092 P sc.n η E) w568150 ≤ w530770 (w.A.w420401 P (J'.Y X)) w568150 + w225675 w568150 * sc.e := by
    have h1 := w000746 w568150 (w.v439092 P sc.n η E) (w.A.w420401 P (J'.Y X))
    rw [w044525 w568150, w044525 w568150, dist_comm] at h1
    have h2 := mul_le_mul_of_nonneg_left w800127 (w603083 w568150)
    linarith only [h1, h2]
  have w932241 : dist (w.A.w420401 P y) (w.A.w420401 P (J'.Y X)) ≤ sc.e + 2 * δ :=
    (w.w429674 P y _).trans hy
  have w505982 : dist (w.A.w420401 P z) w568150 ≤ sc.e + 2 * δ := by
    rw [← hrf]; exact (w.w429674 P z f).trans hz
  have w226916 : dist (w.A.w420401 P y) (w.A.w420401 P z) ≤
      dist (w.A.w420401 P (J'.Y X)) w568150 + 2 * (sc.e + 2 * δ) := by
    have h1 := dist_triangle4 (w.A.w420401 P y) (w.A.w420401 P (J'.Y X)) w568150 (w.A.w420401 P z)
    rw [dist_comm w568150] at h1
    linarith
  have hD0 : 0 ≤ dist (w.A.w420401 P (J'.Y X)) w568150 := dist_nonneg
  have hyz : dist y z ≤ dist (w.A.w420401 P (J'.Y X)) w568150 + 2 * (sc.e + 2 * δ) + sc.e := by
    have h0 : 0 ≤ dist y z := dist_nonneg
    have h1 : 0 ≤ dist (w.A.w420401 P y) (w.A.w420401 P z) := dist_nonneg
    have h2 : dist (w.A.w420401 P y) (w.A.w420401 P z) ^ 2 ≤
        (dist (w.A.w420401 P (J'.Y X)) w568150 + 2 * (sc.e + 2 * δ)) ^ 2 := pow_le_pow_left₀ h1 w226916 2
    have hc0 : 0 ≤ dist (w.A.w420401 P (J'.Y X)) w568150 + 2 * (sc.e + 2 * δ) := by linarith only [hD0, he, hδ]
    have hc : (dist (w.A.w420401 P (J'.Y X)) w568150 + 2 * (sc.e + 2 * δ)) ^ 2 + sc.e ^ 2 ≤
        (dist (w.A.w420401 P (J'.Y X)) w568150 + 2 * (sc.e + 2 * δ) + sc.e) ^ 2 := by
      nlinarith only [mul_nonneg hc0 he.le]
    have h3 : dist y z ^ 2 ≤ (dist (w.A.w420401 P (J'.Y X)) w568150 + 2 * (sc.e + 2 * δ) + sc.e) ^ 2 := by
      linarith only [hd, h2, hc]
    nlinarith only [h3, h0, hc0, he]
  have hdx : dist (J'.Y X) f ≤ dist (w.A.w420401 P (J'.Y X)) w568150 + 6 * sc.e := by
    have h1 := dist_triangle4 (J'.Y X) y z f
    rw [dist_comm (J'.Y X) y] at h1
    rw [w276276] at hy hz hyz
    linarith only [h1, hy, hz, hyz, he]
  have w296089 : dist (w.A.w420401 P (J'.Y X)) w568150 ≤ dist (J'.Y X) f := by
    rw [← hrf]; exact w.w429674 P _ _
  have hdn : dist (J'.Y X) f ≤ 3 * √sc.T := by
    have h1 := dist_triangle (J'.Y X) 0 f
    have h2 : w225675 (J'.Y X) = dist (J'.Y X) 0 := rfl
    have h3 : w225675 f = dist f 0 := rfl
    rw [dist_comm 0 f] at h1
    linarith only [h1, h2, h3, w719159, w581550]
  have hI1 : 2 * w530770 (w.A.w420401 P (J'.Y X)) w568150 =
      w225675 (J'.Y X) ^ 2 + w225675 f ^ 2 - dist (w.A.w420401 P (J'.Y X)) w568150 ^ 2 := by
    have h1 := v758105 (w.A.w420401 P (J'.Y X)) w568150
    rw [v746865.w466093, w778100] at h1
    linarith
  have hI2 : 2 * w530770 (J'.Y X) f = w225675 (J'.Y X) ^ 2 + w225675 f ^ 2 - dist (J'.Y X) f ^ 2 := by
    have h1 := v758105 (J'.Y X) f
    linarith
  have w728137 : (dist (J'.Y X) f - dist (w.A.w420401 P (J'.Y X)) w568150) *
      (dist (J'.Y X) f + dist (w.A.w420401 P (J'.Y X)) w568150) ≤ 6 * sc.e * (6 * √sc.T) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have w945951 : (dist (J'.Y X) f - dist (w.A.w420401 P (J'.Y X)) w568150) *
      (dist (J'.Y X) f + dist (w.A.w420401 P (J'.Y X)) w568150) =
        dist (J'.Y X) f ^ 2 - dist (w.A.w420401 P (J'.Y X)) w568150 ^ 2 := by ring
  have w407511 : w530770 (w.A.w420401 P (J'.Y X)) w568150 ≤ w530770 (J'.Y X) f + 18 * sc.e * √sc.T := by
    linarith only [hI1, hI2, w728137, w945951]
  have hfe : w225675 w568150 * sc.e ≤ √sc.T * sc.e := by rw [w778100]; exact mul_le_mul_of_nonneg_right w581550 he.le
  have w706548 : √sc.T * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right hsq he.le
  have w373315 : 0 ≤ sc.T * sc.e := mul_nonneg (by linarith) he.le
  linarith only [s1, s2, w624511, w886459, w407511, hfe, w706548, w373315]

end w920300.v476208
