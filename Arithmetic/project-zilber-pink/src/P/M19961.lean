import Mathlib
import P.M38989
import P.M16718
import P.M99989

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.A.w897250

open Polynomial Metric w099071.A.w112753

noncomputable section

section

variable {ι : Type} [Fintype ι] {J : ι → Type} [∀ a, Fintype (J a)] {N δ : ℕ}

def w188202 (K : ℕ) (g : Fin N → ℂ → ℂ) (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) (a : ι)
    (l : Fin (K + 1)) : ℝ :=
  ∑ α, ∑ i, ‖w875187 K g (w a α) l i‖

def w101355 (K : ℕ) (g : Fin N → ℂ → ℂ) (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) (a : ι) (α : J a)
    (l : Fin (K + 1)) : ℂ[X] :=
  w278636 (fun i => w875187 K g (w a α) l i)

def w048403 (K : ℕ) (g : Fin N → ℂ → ℂ) (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) : Finset ℂ := by
  classical
  exact insert 0 (Finset.univ.biUnion fun x : (Σ a, J a × Fin (K + 1)) =>
    (w101355 K g w x.1 x.2.1 x.2.2).roots.toFinset)

def w534867 (K : ℕ) : Fin (K + 1) → ℤ := fun l => ((l : ℕ) : ℤ)

def w119303 (K : ℕ) (g : Fin N → ℂ → ℂ) (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) (L Y : ℝ) : Set ℂ :=
  {u | u ∈ R ∧ u.im ≤ Y ∧ L * ‖w221971 u‖ ≤ 1 ∧
    (∀ a, w767388 (w188202 K g w a) (w534867 K) L (-2 * Real.pi * u.im)) ∧ ∀ z ∈ w048403 K g w, 1 ≤ ‖u - z‖}

theorem w773007 {K : ℕ} (b : Fin (K + 1) → ℝ) (L : ℝ) (u : ℂ) (k : Fin (K + 1))
    (h : ∀ l, l ≠ k → L * b l * Real.exp ((w534867 K l : ℝ) * (-2 * Real.pi * u.im)) ≤
      b k * Real.exp ((w534867 K k : ℝ) * (-2 * Real.pi * u.im))) :
    ∀ l, l ≠ k → L * b l * ‖w221971 u‖ ^ (l : ℕ) ≤ b k * ‖w221971 u‖ ^ (k : ℕ) := by
  intro l hl
  rw [w682405, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  simpa [w534867] using h l hl

theorem w932817 {K : ℕ} (g : Fin N → ℂ → ℂ) (v : Fin (δ + 1) → Fin N → ℂ) (u : ℂ) :
    v118388 K g v u = ∑ l : Fin (K + 1), w221971 u ^ (l : ℕ) * ∑ i, w875187 K g v l i * u ^ (i : ℕ) := by
  unfold v118388 w833456
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [w938619]
  ring

theorem w666999 (w133273 : w771673) {K : ℕ} (g : Fin N → ℂ → ℂ) (c : ∀ a, ℂ → J a → ℂ)
    (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) (r η L w825489 Y : ℝ) (m : ℕ)
    (hr0 : 0 < r) (w458178 : 0 ≤ η) (w229907 : 4 ≤ L) (w364377 : 0 ≤ w825489) (hY : 1 ≤ Y)
    (w513829 : ∀ a, Fintype.card (J a) ≤ m)
    (w313478 : (w825489 + K) * m * (δ + 1) * 2 ^ δ * (Y + 2) ^ (2 * δ) ≤ η * L)
    (hT : ∀ a α, ∀ u, ‖w221971 u‖ ≤ 1 / 4 → ‖w806145 g (w a α) u - v118388 K g (w a α) u‖ ≤
      w825489 * ‖w875187 K g (w a α)‖ * ‖w221971 u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ)
    (w713276 : ∀ a, ∃ α, w875187 K g (w a α) ≠ 0)
    (hc : ∀ a α, ∀ u ∈ v017302, c a u α = w806145 g (w a α) u) :
    w310941 c r η (w119303 K g w L Y) ((w048403 K g w).card * (Real.log (Y + 1) / Real.log 2 + 2) *
      (K + 1) ^ Fintype.card ι * (8 / (r * (1 / (2 * (δ : ℝ) + 2))) + 2) ^ 2) := by
  classical
  have w732630 : 0 < 1 / (2 * (δ : ℝ) + 2) := by positivity
  have w275582 : (0 : ℂ) ∈ w048403 K g w := by unfold w048403; exact Finset.mem_insert_self _ _
  have w815933 : ∀ a α l, ∀ z ∈ (w101355 K g w a α l).roots, z ∈ w048403 K g w := by
    intro a α l z hz
    unfold w048403
    exact Finset.mem_insert_of_mem
      (Finset.mem_biUnion.2 ⟨⟨a, (α, l)⟩, Finset.mem_univ _, Multiset.mem_toFinset.2 hz⟩)
  have w159613 : ∀ u : ℂ, ∃ z ∈ w048403 K g w, ∀ z' ∈ w048403 K g w, ‖u - z‖ ≤ ‖u - z'‖ := fun u =>
    (w048403 K g w).exists_min_image (fun z => ‖u - z‖) ⟨0, w275582⟩
  choose w622489 w172296 w057127 using w159613
  let kf : ℂ → ι → Fin (K + 1) := fun u a =>
    if h : w767388 (w188202 K g w a) (w534867 K) L (-2 * Real.pi * u.im) then h.choose else 0
  have w203211 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨w679800, w789863, w829532⟩ := w804458 (Real.log 2) 0 (Real.log (Y + 1)) w203211
  have w055743 : ∀ a l, 0 ≤ w188202 K g w a l := fun a l =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have w120745 : ∀ u ∈ w119303 K g w L Y, ‖u‖ ≤ Y + 1 := by
    rintro u ⟨⟨h1, h2, h3⟩, h4, -⟩
    refine (Complex.norm_le_abs_re_add_abs_im u).trans ?_
    rw [abs_of_nonneg h1, abs_of_nonneg (by linarith)]
    linarith
  have w830699 : ∀ u ∈ w119303 K g w L Y, 1 ≤ ‖u - w622489 u‖ ∧ ‖u - w622489 u‖ ≤ Y + 1 := fun u hu =>
    ⟨hu.2.2.2.2 _ (w172296 u), (w057127 u 0 w275582).trans (by simpa using w120745 u hu)⟩
  have hq : ∀ u ∈ w119303 K g w L Y, 0 < ‖w221971 u‖ ∧ ‖w221971 u‖ ≤ 1 / 4 := by
    intro u hu
    have h3 := hu.2.2.1
    have hp : 0 < ‖w221971 u‖ := by rw [w682405]; exact Real.exp_pos _
    refine ⟨hp, ?_⟩
    nlinarith
  have hkf : ∀ u ∈ w119303 K g w L Y, ∀ a, ∀ l, l ≠ kf u a →
      L * w188202 K g w a l * ‖w221971 u‖ ^ (l : ℕ) ≤ w188202 K g w a (kf u a) * ‖w221971 u‖ ^ (kf u a : ℕ) := by
    intro u hu a
    have h := hu.2.2.2.1 a
    have : kf u a = h.choose := by simp only [kf, dif_pos h]
    rw [this]
    exact w773007 _ L u _ h.choose_spec
  have w743982 : ∀ u ∈ w119303 K g w L Y, ∀ a, 0 < w188202 K g w a (kf u a) := by
    intro u hu a
    obtain ⟨α0, hα0⟩ := w713276 a
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hα0
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hl
    have hbl : 0 < w188202 K g w a l := by
      refine lt_of_lt_of_le (norm_pos_iff.2 hi) ?_
      exact (Finset.single_le_sum (f := fun i => ‖w875187 K g (w a α0) l i‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun α => ∑ i, ‖w875187 K g (w a α) l i‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ α0))
    by_cases hlk : l = kf u a
    · rw [← hlk]; exact hbl
    · have h1 := hkf u hu a l hlk
      have hqp := (hq u hu).1
      have h2 : 0 < L * w188202 K g w a l * ‖w221971 u‖ ^ (l : ℕ) := by positivity
      have h3 : 0 < w188202 K g w a (kf u a) * ‖w221971 u‖ ^ (kf u a : ℕ) := lt_of_lt_of_le h2 h1
      exact pos_of_mul_pos_left h3 (by positivity)

  have hFn : ∀ a (k : Fin (K + 1)) (u0 : ℂ), (∀ z ∈ w048403 K g w, 1 ≤ ‖u0 - z‖) →
      w188202 K g w a k ≤ (Fintype.card (J a) : ℝ) * (((δ : ℝ) + 1) *
        (2 ^ δ * (1 + ‖u0‖) ^ δ * ‖(fun α => (w101355 K g w a α k).eval u0)‖)) := by
    intro a k u0 w965006
    have w220495 : ∀ α i, ‖w875187 K g (w a α) k i‖ ≤
        2 ^ δ * (1 + ‖u0‖) ^ δ * ‖(fun α => (w101355 K g w a α k).eval u0)‖ := by
      intro α i
      have hc' : (w101355 K g w a α k).coeff i = w875187 K g (w a α) k i := w322869 _ i
      rw [← hc']
      refine (w678121 _ u0 (fun z hz => w965006 z (w815933 a α k z hz)) _).trans ?_
      have hd : (w101355 K g w a α k).natDegree ≤ δ := w569494 _
      have hu1 : (1 : ℝ) ≤ 1 + ‖u0‖ := by linarith [norm_nonneg u0]
      have e1 : (2 : ℝ) ^ (w101355 K g w a α k).natDegree ≤ 2 ^ δ := pow_le_pow_right₀ (by norm_num) hd
      have e2 : (1 + ‖u0‖) ^ (w101355 K g w a α k).natDegree ≤ (1 + ‖u0‖) ^ δ := pow_le_pow_right₀ hu1 hd
      have w694113 : ‖(w101355 K g w a α k).eval u0‖ ≤ ‖(fun α => (w101355 K g w a α k).eval u0)‖ :=
        norm_le_pi_norm (fun α => (w101355 K g w a α k).eval u0) α
      have : (0 : ℝ) ≤ (1 + ‖u0‖) ^ (w101355 K g w a α k).natDegree := by positivity
      calc _ ≤ 2 ^ δ * (1 + ‖u0‖) ^ (w101355 K g w a α k).natDegree * ‖(w101355 K g w a α k).eval u0‖ := by
            gcongr
        _ ≤ 2 ^ δ * (1 + ‖u0‖) ^ δ * ‖(w101355 K g w a α k).eval u0‖ := by gcongr
        _ ≤ _ := by gcongr
    unfold w188202
    refine (Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun i _ => w220495 α i).trans ?_
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine w324747 c r η _ (fun u => (w622489 u, ⌊Real.log ‖u - w622489 u‖ / Real.log 2⌋, kf u))
    (w048403 K g w ×ˢ w679800 ×ˢ Finset.univ) _ _ ?_ ?_ (by positivity) ?_
  · intro u hu
    obtain ⟨w110546, w469865⟩ := w830699 u hu
    simp only [Finset.mem_product, Finset.mem_univ, and_true]
    exact ⟨w172296 u, w829532 _ (Real.log_nonneg w110546) (Real.log_le_log (by linarith) w469865)⟩
  · simp only [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_pow]
    have h1 : max (Real.log (Y + 1) - 0) 0 = Real.log (Y + 1) := by
      rw [sub_zero]
      exact max_eq_left (Real.log_nonneg (by linarith))
    rw [h1] at w789863
    push_cast
    have : (0 : ℝ) ≤ (w048403 K g w).card := by positivity
    have : (0 : ℝ) ≤ ((K : ℝ) + 1) ^ Fintype.card ι := by positivity
    calc ((w048403 K g w).card : ℝ) * ((w679800.card : ℝ) * ((K : ℝ) + 1) ^ Fintype.card ι)
        ≤ (w048403 K g w).card * ((Real.log (Y + 1) / Real.log 2 + 2) * ((K : ℝ) + 1) ^ Fintype.card ι) := by
          gcongr
      _ = _ := by ring
  · rintro ⟨ζ, n, w392221⟩ -
    set h := Real.exp (n * Real.log 2) with hh
    have w423081 : ∀ u ∈ {u | u ∈ w119303 K g w L Y ∧
        (w622489 u, ⌊Real.log ‖u - w622489 u‖ / Real.log 2⌋, kf u) = (ζ, n, w392221)},
        u ∈ w119303 K g w L Y ∧ w622489 u = ζ ∧ kf u = w392221 ∧ h ≤ ‖u - ζ‖ ∧ ‖u - ζ‖ < 2 * h := by
      rintro u ⟨hu, hf⟩
      simp only [Prod.mk.injEq] at hf
      obtain ⟨hz, hn, hk⟩ := hf
      refine ⟨hu, hz, hk, ?_⟩
      have w110546 := (w830699 u hu).1
      have w350140 : 0 < ‖u - w622489 u‖ := by linarith
      have hfl := Int.floor_le (Real.log ‖u - w622489 u‖ / Real.log 2)
      have hlt := Int.lt_floor_add_one (Real.log ‖u - w622489 u‖ / Real.log 2)
      rw [hn] at hfl hlt
      rw [le_div_iff₀ w203211] at hfl
      rw [div_lt_iff₀ w203211] at hlt
      rw [← hz]
      constructor
      · rw [hh, ← Real.exp_log w350140]
        exact Real.exp_le_exp.2 hfl
      · rw [hh, ← Real.exp_log w350140]
        have : Real.exp ((n + 1) * Real.log 2) = 2 * Real.exp (n * Real.log 2) := by
          rw [add_mul, one_mul, Real.exp_add, Real.exp_log two_pos]
          ring
        rw [← this]
        exact Real.exp_lt_exp.2 hlt
    have w965006 : ∀ u ∈ {u | u ∈ w119303 K g w L Y ∧
        (w622489 u, ⌊Real.log ‖u - w622489 u‖ / Real.log 2⌋, kf u) = (ζ, n, w392221)},
        ∀ a α, ∀ z ∈ (w101355 K g w a α (w392221 a)).roots, h ≤ ‖u - z‖ := by
      intro u hu a α z hz
      obtain ⟨-, hz', -, w420040, -⟩ := w423081 u hu
      rw [← hz'] at w420040
      exact w420040.trans (w057127 u z (w815933 a α _ z hz))
    apply w133273 ι J c (fun a z α => (w101355 K g w a α (w392221 a)).eval z) _ ζ h (1 / (2 * (δ : ℝ) + 2)) r η
      (Real.exp_pos _) w732630 hr0 w458178
    · intro u hu
      rw [mem_ball, dist_eq_norm]
      exact (w423081 u hu).2.2.2.2
    · intro u0 hu0 a
      obtain ⟨hH, -, hk, -⟩ := w423081 u0 hu0
      have w800715 := hFn a (w392221 a) u0 hH.2.2.2.2
      refine ⟨differentiableOn_pi.2 fun α => (Polynomial.differentiable _).differentiableOn, ?_, ?_⟩
      · intro h0
        have w539633 := w743982 u0 hH a
        rw [hk] at w539633
        have w918091 : (fun α => (w101355 K g w a α (w392221 a)).eval u0) = 0 := h0
        rw [w918091, norm_zero] at w800715
        simp at w800715
        linarith
      · intro z hz
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun α => ?_
        refine (w205888 (w101355 K g w a α (w392221 a)) (w569494 _) u0 z h
          (fun ρ' w694965 => w965006 u0 hu0 a α ρ' w694965) hz).trans ?_
        exact mul_le_mul_of_nonneg_left
          (norm_le_pi_norm (fun α => (w101355 K g w a α (w392221 a)).eval u0) α) (by norm_num)
    · intro u hu u0 hu0 a
      obtain ⟨hH, -, hk, -⟩ := w423081 u hu
      obtain ⟨w152520, -, -, -⟩ := w423081 u0 hu0
      have w800715 := hFn a (w392221 a) u0 w152520.2.2.2.2
      obtain ⟨hqp, hq4⟩ := hq u hH
      refine ⟨(w221971 u ^ (w392221 a : ℕ))⁻¹, ?_⟩
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun α => ?_
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hc a α u (w788328 hH.1), w101355, w981238]
      have w926297 := hkf u hH a
      rw [hk] at w926297
      have hest := w596958 (w875187 K g (w a α)) (w188202 K g w a) (w392221 a) L w825489 (w221971 u) u (w806145 g (w a α) u)
        (fun l => Finset.single_le_sum (f := fun α => ∑ i, ‖w875187 K g (w a α) l i‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ α))
        (by linarith) w364377 (norm_pos_iff.1 hqp) (by linarith) hH.2.2.1 w926297
        (by rw [← w932817]; exact hT a α u hq4)
      refine hest.trans ?_
      set X := ‖(fun α => (w101355 K g w a α (w392221 a)).eval u0)‖ with hX
      have w966046 : 0 ≤ X := norm_nonneg _
      have w594193 : ∀ v ∈ w119303 K g w L Y, (1 + ‖v‖) ^ δ ≤ (Y + 2) ^ δ := fun v w573381 =>
        pow_le_pow_left₀ (by positivity) (by linarith [w120745 v w573381]) δ
      have w262360 : 0 < L := by linarith
      rw [div_le_iff₀ w262360]
      have w421561 := w055743 a (w392221 a)
      have w130709 : w188202 K g w a (w392221 a) ≤ (m : ℝ) * (((δ : ℝ) + 1) * (2 ^ δ * (Y + 2) ^ δ * X)) := by
        refine w800715.trans ?_
        have : (Fintype.card (J a) : ℝ) ≤ m := by exact_mod_cast w513829 a
        have := w594193 u0 w152520
        gcongr
      have w462571 : (Y + 2) ^ (2 * δ) = (Y + 2) ^ δ * (Y + 2) ^ δ := by rw [two_mul, pow_add]
      rw [w462571] at w313478
      have hK0 : (0 : ℝ) ≤ w825489 + K := by positivity
      calc (1 + ‖u‖) ^ δ * w188202 K g w a (w392221 a) * (w825489 + K)
          ≤ (Y + 2) ^ δ * ((m : ℝ) * (((δ : ℝ) + 1) * (2 ^ δ * (Y + 2) ^ δ * X))) * (w825489 + K) := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul (w594193 u hH) w130709 w421561 (by positivity)) hK0
        _ = ((w825489 + K) * m * (δ + 1) * 2 ^ δ * ((Y + 2) ^ δ * (Y + 2) ^ δ)) * X := by ring
        _ ≤ (η * L) * X := mul_le_mul_of_nonneg_right w313478 w966046
        _ = η * X * L := by ring

end

end

end w099071.A.w897250
