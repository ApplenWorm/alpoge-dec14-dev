module

public import P.M26907
public import P.M57494
public import P.M92226
public import P.M09991
public import P.M82972
public import P.M68632
public import P.M59877

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem w497097.w652467 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ w402844 : ℕ, c₀ ≤ w402844 → ∀ (w908345 w066321 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
    ∀ (X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q) (w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q'), R.w903134 X w698149 →
      (R.w654339 X).v463997 = 0 ∧ (R.w350316 X w698149).v463997 = 0 ∧ (R.w367924 X w698149).v463997 = 0 ∧
      (∀ v : R.supp → Fin w231743.I → w541013.w556548 L, (∀ p b, (R.L' p).w933530 w231743.w246276 (w231743.w226739 p.1) (v p b)) →
        ∀ p : R.supp, (R.w131330 p.1 p.2 (v p) X w698149).v463997 = 0) ∧
      w225675 (R.w654339 X ⊞₂ R.w350316 X w698149) ^ 2 ≤ w231743.I * w231743.x ^ 4 ∧ w225675 (R.w367924 X w698149) ^ 2 ≤ w231743.I * w231743.x ^ 4 := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, hc₁⟩ := w117123.w050328 (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₂, hc₂⟩ := w117123.v632250 (L := L) β₀ A a K₀ Q cH
  refine ⟨max c₁ c₂, fun w402844 w380836 w908345 w066321 c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hc₁ w402844 (le_of_max_le_left w380836) w908345 w066321 c B
  obtain ⟨x₂, hx₂⟩ := hc₂ w402844 (le_of_max_le_right w380836) w908345 w066321 c B
  obtain ⟨x₃, hx₃⟩ := Filter.eventually_atTop.1
    ((Real.isLittleO_pow_log_id_atTop (n := 3)).bound (c := 1 / (3 * |B| + 1)) (by positivity))
  obtain ⟨x₄, w198760⟩ := Filter.eventually_atTop.1
    ((Real.isLittleO_pow_log_id_atTop (n := 3)).bound (c := 1 / (32 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * w908345 *
      |40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))| *
      |6 + 2 * ((a + 12) * cH + 10 * (a + 8))| + 1)) (by positivity))
  refine ⟨max (max x₄ (16 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * |6 + 2 * ((a + 12) * cH + 10 * (a + 8))|))
    (max (max x₁ x₂) (max (max 3 x₃) (2 * Fintype.card (L ≃ₐ[ℚ] L) * (6 + 2 * ((a + 12) * cH + 10 * (a + 8)))))),
    fun w231743 R hx X w698149 w073787 => ?_⟩
  have w254376 := le_of_max_le_left hx
  replace hx := le_of_max_le_right hx
  have hxd : 2 * Fintype.card (L ≃ₐ[ℚ] L) * (6 + 2 * ((a + 12) * cH + 10 * (a + 8))) ≤ w231743.x :=
    le_trans (le_max_right _ _) (le_of_max_le_right hx)
  replace hx : max (max x₁ x₂) (max 3 x₃) ≤ w231743.x :=
    max_le (le_of_max_le_left hx) (le_trans (le_max_left _ _) (le_of_max_le_right hx))
  have hx3 : (3 : ℝ) ≤ w231743.x := le_trans (le_max_left _ _) (le_of_max_le_right hx)
  have w848370 : x₃ ≤ w231743.x := le_trans (le_max_right _ _) (le_of_max_le_right hx)
  have hT := hx₁ w231743 R (le_trans (le_max_left _ _) (le_of_max_le_left hx))
  have hS := hx₂ w231743 R (le_trans (le_max_right _ _) (le_of_max_le_left hx))
  have hx1 : (1 : ℝ) ≤ w231743.x := by linarith
  have w463900 : 0 ≤ Real.log w231743.x := Real.log_nonneg hx1
  have w922451 : Real.log w231743.x ≤ w231743.x := le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
  have w125084 : w231743.x * Real.log w231743.x ^ 2 ≤ w231743.x ^ 3 := by
    have : Real.log w231743.x ^ 2 ≤ w231743.x ^ 2 := pow_le_pow_left₀ w463900 w922451 2
    nlinarith
  have h1 : 1 ≤ w231743.w246276 := by
    show 1 ≤ ⌈w231743.x * Real.log w231743.x ^ 2⌉₊
    have hl : 0 < Real.log w231743.x := Real.log_pos (by linarith)
    exact Nat.one_le_iff_ne_zero.2 (by
      rw [Ne, Nat.ceil_eq_zero, not_le]; positivity)
  have h2 : w231743.w246276 ≤ R.sc'.n := by
    rw [R.n'_eq]
    apply Nat.ceil_mono
    have w190203 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
      one_le_pow₀ (by exact_mod_cast R.w639599.one_lt.le)
    have hxp : w231743.x ^ (3 : ℝ) ≤ w231743.x ^ (4 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [R.w128842])
    have h3 : w231743.x ^ (3 : ℝ) = w231743.x ^ 3 := by exact_mod_cast Real.rpow_natCast w231743.x 3
    have hpos : 0 ≤ w231743.x ^ (4 * (a + 30)) := Real.rpow_nonneg (by linarith) _
    calc w231743.x * Real.log w231743.x ^ 2 ≤ w231743.x ^ 3 := w125084
      _ = w231743.x ^ (3 : ℝ) := h3.symm
      _ ≤ w231743.x ^ (4 * (a + 30)) := hxp
      _ ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * w231743.x ^ (4 * (a + 30)) := le_mul_of_one_le_left hpos w190203
      _ ≤ R.Z := R.w357577
  have hlo : (1 : ℝ) ≤ w231743.sc.lo := by
    have w081952 : (1 : ℝ) ≤ R.Z := le_trans (by norm_num) R.w472339
    have hh : (1 : ℝ) ≤ w231743.h := le_trans (one_le_pow₀ w081952) R.w723118
    have w857782 : (1 : ℝ) ≤ w231743.sc.T := le_trans (by norm_num) w231743.sc.w487912
    exact le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hh w857782)) w231743.w370779.w406919
  have w402867 : (R.q' : ℝ) ≤ w231743.q := by
    have hc : (R.q' : ℝ) = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ w231743.sc.n := by simp [w497097.q']
    have w944487 : (0 : ℝ) ≤ R.q' := Nat.cast_nonneg _
    have w491648 : (1 : ℝ) ≤ w231743.sc.lo ^ 3 := one_le_pow₀ hlo
    calc (R.q' : ℝ) ≤ R.q' * w231743.sc.lo ^ 3 := le_mul_of_one_le_right w944487 w491648
      _ = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ w231743.sc.n * w231743.sc.lo ^ 3 := by rw [hc]
      _ ≤ w231743.q := R.w488351
  have w081952 : (1 : ℝ) ≤ R.Z := le_trans (by norm_num) R.w472339
  have hZT : R.Z ≤ R.sc'.T := by
    rw [R.w120267]
    rcases Nat.eq_zero_or_pos w908345 with h0 | h0
    · subst h0
      have := R.sc'.w487912
      rw [R.w120267, pow_zero] at this
      norm_num at this
    · exact le_self_pow₀ w081952 h0.ne'
  have w522437 : (Fintype.card w231743.w.D : ℝ) * (2 * w231743.x ^ 2) ≤ R.Z := by
    have hd : Fintype.card w231743.w.D = Fintype.card (L ≃ₐ[ℚ] L) := w953319.w320291 w231743.w.tov166225
    rw [hd]
    set d := Fintype.card (L ≃ₐ[ℚ] L)
    have w469865 : (d : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * d) := by
      have h2 : (d : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast (Nat.lt_two_pow_self).le
      have w423175 : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.w639599.two_le
      calc (d : ℝ) ≤ (2 : ℝ) ^ d := h2
        _ ≤ (2 : ℝ) ^ (10 * d) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ (R.q₀ : ℝ) ^ (10 * d) := pow_le_pow_left₀ (by norm_num) w423175 _
    have hx2 : 2 * w231743.x ^ 2 ≤ w231743.x ^ (4 * (a + 30)) := by
      have hxp : w231743.x ^ (3 : ℝ) ≤ w231743.x ^ (4 * (a + 30)) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [R.w128842])
      have h3 : w231743.x ^ (3 : ℝ) = w231743.x ^ 3 := by exact_mod_cast Real.rpow_natCast w231743.x 3
      have h23 : 2 * w231743.x ^ 2 ≤ w231743.x ^ 3 := by nlinarith
      calc 2 * w231743.x ^ 2 ≤ w231743.x ^ 3 := h23
        _ = w231743.x ^ (3 : ℝ) := h3.symm
        _ ≤ w231743.x ^ (4 * (a + 30)) := hxp
    calc (d : ℝ) * (2 * w231743.x ^ 2) ≤ (R.q₀ : ℝ) ^ (10 * d) * w231743.x ^ (4 * (a + 30)) :=
          mul_le_mul w469865 hx2 (by positivity) (by positivity)
      _ ≤ R.Z := R.w357577
  have hlq : Real.log w231743.q ≤ 2 * w231743.x ^ 2 := w231743.w141350
  have hA2 : (Fintype.card w231743.w.D : ℝ) * Real.log w231743.q ≤ R.sc'.T := by
    have : (Fintype.card w231743.w.D : ℝ) * Real.log w231743.q ≤ (Fintype.card w231743.w.D : ℝ) * (2 * w231743.x ^ 2) :=
      mul_le_mul_of_nonneg_left hlq (Nat.cast_nonneg _)
    linarith
  have hA' : ∀ p : R.supp, w668408 w231743.w R.sc' w231743.w246276 R.q' := by
    intro p
    refine ⟨?_, ?_⟩
    · have hSd := (hS.1 p).2.1.1
      have w747623 : (1 : ℝ) ≤ ((R.L' p).Υ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
      have w667311 : R.sc'.lo ^ 2 ≤ ((R.L' p).Υ : ℝ) := by
        have := (R.pl p.1 p.2).w512968
        simpa [w541013.Υ, w497097.L', w497097.v807956, w129336.w659842] using this
      have w888618 : (1 : ℝ) ≤ R.sc'.lo := by rw [R.w830005]; exact hlo
      have w983297 : R.sc'.lo ≤ ((R.L' p).Υ : ℝ) ^ 2 := by nlinarith
      rcases le_or_gt 0 (R.sc'.Y ^ w231743.w246276) with hY | hY
      · exact le_trans (mul_le_mul_of_nonneg_left w983297 hY) hSd
      · have : R.sc'.Y ^ w231743.w246276 * R.sc'.lo ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hY.le (by linarith)
        exact le_trans this (Nat.cast_nonneg _)
    · have hpos : (0 : ℝ) < R.q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have : Real.log R.q' ≤ Real.log w231743.q := Real.log_le_log hpos w402867
      have : (Fintype.card w231743.w.D : ℝ) * Real.log R.q' ≤ (Fintype.card w231743.w.D : ℝ) * Real.log w231743.q :=
        mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
      linarith
  have hA : w668408 w231743.w R.sc' w231743.w246276 w231743.q := by
    refine ⟨?_, hA2⟩
    rw [R.Y'_eq, R.w830005]
    set m := w231743.w246276
    set Y := w231743.sc.Y
    set lo := w231743.sc.lo
    have w190203 : (0 : ℝ) ≤ w231743.q := Nat.cast_nonneg _
    have w049930 : lo ^ 3 ≤ w231743.q := by
      have w860464 : (1 : ℝ) ≤ (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ w231743.sc.n :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast R.w325845.one_lt.le))
          (one_le_pow₀ (by exact_mod_cast R.w639599.one_lt.le))
      have w308160 : 0 ≤ lo ^ 3 := by positivity
      calc lo ^ 3 ≤ (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ w231743.sc.n * lo ^ 3 := le_mul_of_one_le_left w308160 w860464
        _ ≤ w231743.q := R.w488351
    have w036682 : 3 * B * Real.log w231743.x ^ 3 ≤ w231743.x := by
      have h := hx₃ w231743.x w848370
      simp only [Real.norm_eq_abs, id] at h
      rw [abs_of_nonneg (show 0 ≤ Real.log w231743.x ^ 3 by positivity),
        abs_of_nonneg (show (0 : ℝ) ≤ w231743.x by linarith)] at h
      have hB : 3 * B ≤ 3 * |B| := by linarith [le_abs_self B]
      have w491648 : 0 ≤ Real.log w231743.x ^ 3 := by positivity
      have hc : 3 * |B| * (1 / (3 * |B| + 1)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]; linarith
      calc 3 * B * Real.log w231743.x ^ 3 ≤ 3 * |B| * Real.log w231743.x ^ 3 := mul_le_mul_of_nonneg_right hB w491648
        _ ≤ 3 * |B| * (1 / (3 * |B| + 1) * w231743.x) := mul_le_mul_of_nonneg_left h (by positivity)
        _ = (3 * |B| * (1 / (3 * |B| + 1))) * w231743.x := by ring
        _ ≤ 1 * w231743.x := mul_le_mul_of_nonneg_right hc (by linarith)
        _ = w231743.x := one_mul _
    have w239942 : 1 ≤ Real.log w231743.x := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have hm : (m : ℝ) ≤ 2 * w231743.x * Real.log w231743.x ^ 2 := by
      have hc := Nat.ceil_lt_add_one (show 0 ≤ w231743.x * Real.log w231743.x ^ 2 by positivity)
      have : 1 ≤ w231743.x * Real.log w231743.x ^ 2 := by nlinarith
      show ((⌈w231743.x * Real.log w231743.x ^ 2⌉₊ : ℕ) : ℝ) ≤ _
      linarith
    have w142431 : w231743.x ^ 2 ≤ Real.log w231743.q := w231743.w455381
    have w354342 : 3 * (m : ℝ) * Real.log |Y| ≤ 2 * Real.log w231743.q := by
      rw [Real.log_abs]
      have hY := w231743.w370779.w771002
      rcases le_or_gt B 0 with hB | hB
      · have : Real.log Y ≤ 0 := le_trans hY (mul_nonpos_of_nonpos_of_nonneg hB w463900)
        have : 3 * (m : ℝ) * Real.log Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) this
        nlinarith
      · calc 3 * (m : ℝ) * Real.log Y ≤ 3 * (m : ℝ) * (B * Real.log w231743.x) :=
              mul_le_mul_of_nonneg_left hY (by positivity)
          _ ≤ 3 * (2 * w231743.x * Real.log w231743.x ^ 2) * (B * Real.log w231743.x) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = 2 * w231743.x * (3 * B * Real.log w231743.x ^ 3) := by ring
          _ ≤ 2 * w231743.x * w231743.x := mul_le_mul_of_nonneg_left w036682 (by positivity)
          _ ≤ 2 * Real.log w231743.q := by nlinarith
    rcases le_or_gt (Y ^ m * lo) 0 with hneg | hpos
    · exact le_trans hneg w190203
    · have w597482 : Y ≠ 0 := by
        rintro h0
        rw [h0, zero_pow (by omega), zero_mul] at hpos
        exact lt_irrefl _ hpos
      have w817816 : |Y| ^ (3 * m) ≤ (w231743.q : ℝ) ^ 2 := by
        have w480655 : (0 : ℝ) < w231743.q := by
          have : (1 : ℝ) ≤ w231743.q := by
            have := Real.add_one_le_exp (Real.log w231743.q)
            have w094685 : (0 : ℝ) < Real.log w231743.q := by nlinarith
            exact_mod_cast Nat.one_le_iff_ne_zero.2 (fun h => by simp [h] at w094685)
          linarith
        rw [← Real.exp_log (pow_pos (abs_pos.2 w597482) _), ← Real.exp_log (pow_pos w480655 2)]
        apply Real.exp_le_exp.2
        rw [Real.log_pow, Real.log_pow]
        push_cast
        linarith
      have w570746 : (Y ^ m * lo) ^ 3 ≤ (w231743.q : ℝ) ^ 3 := by
        have w860464 : (Y ^ m) ^ 3 ≤ |Y| ^ (3 * m) := by
          rw [← pow_mul, mul_comm m 3]
          exact le_trans (le_abs_self _) (by rw [abs_pow])
        have w971163 : 0 ≤ lo := by linarith
        calc (Y ^ m * lo) ^ 3 = (Y ^ m) ^ 3 * lo ^ 3 := by ring
          _ ≤ |Y| ^ (3 * m) * lo ^ 3 := mul_le_mul_of_nonneg_right w860464 (by positivity)
          _ ≤ (w231743.q : ℝ) ^ 2 * w231743.q := mul_le_mul w817816 w049930 (by positivity) (by positivity)
          _ = (w231743.q : ℝ) ^ 3 := by ring
      exact le_of_pow_le_pow_left₀ (by norm_num) w190203 w570746
  have w392273 : w225675 (R.w367924 X w698149) ^ 2 ≤ w231743.I * w231743.x ^ 4 := by
    have hQq : (Q : ℝ) ^ R.r' ≤ w231743.q := by
      have w860464 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ w231743.sc.n * w231743.sc.lo ^ 3 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast R.w639599.one_lt.le)) (one_le_pow₀ hlo)
      have w307765 : (0 : ℝ) ≤ (Q : ℝ) ^ R.r' := by positivity
      calc (Q : ℝ) ^ R.r' ≤ (Q : ℝ) ^ R.r' * ((R.q₀ : ℝ) ^ w231743.sc.n * w231743.sc.lo ^ 3) := le_mul_of_one_le_right w307765 w860464
        _ = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ w231743.sc.n * w231743.sc.lo ^ 3 := by ring
        _ ≤ w231743.q := R.w488351
    set k := (a + 12) * cH + 10 * (a + 8) with hk
    have w532320 : 0 ≤ k := by have := R.w128842; positivity
    have hpc := R.w550935 w532320 hx1 R.w993878
    have hN : (w231743.N : ℝ) ≤ w231743.I * w231743.x := w497097.w327478
    have hP : (Fintype.card R.w558414 : ℝ) = w231743.N + w231743.I * R.v958648 := by
      rw [show Fintype.card R.w558414 = w231743.N + w231743.I * R.v958648 by simp [w497097.w558414]]; push_cast; ring
    have hd : (Fintype.card w231743.w.D : ℝ) = Fintype.card (L ≃ₐ[ℚ] L) := by
      exact_mod_cast w953319.w320291 w231743.w.tov166225
    have hI : (1 : ℝ) ≤ w231743.I := by exact_mod_cast R.I_pos
    set d : ℝ := (Fintype.card (L ≃ₐ[ℚ] L) : ℝ)
    have w579870 : 0 ≤ d := Nat.cast_nonneg _
    have hsum : (w231743.I : ℝ) + Fintype.card R.w558414 ≤ w231743.I * ((6 + 2 * k) * w231743.x) := by
      rw [hP]
      have : (w231743.I : ℝ) * R.v958648 ≤ w231743.I * (2 * k * w231743.x + 4) := mul_le_mul_of_nonneg_left hpc (by linarith)
      linarith [mul_le_mul_of_nonneg_left hx1 (show (0 : ℝ) ≤ w231743.I by linarith)]
    have w881253 : 0 ≤ Real.log w231743.q := le_trans (by positivity) w231743.w455381
    calc w225675 (R.w367924 X w698149) ^ 2 ≤ ((w231743.I : ℝ) + Fintype.card R.w558414) * Fintype.card w231743.w.D * Real.log w231743.q :=
          R.w549738 w073787 hQq
      _ ≤ (w231743.I * ((6 + 2 * k) * w231743.x)) * d * (2 * w231743.x ^ 2) := by
          rw [hd]
          apply mul_le_mul (mul_le_mul_of_nonneg_right hsum w579870) hlq w881253 (by positivity)
      _ = w231743.I * w231743.x ^ 3 * (2 * d * (6 + 2 * k)) := by ring
      _ ≤ w231743.I * w231743.x ^ 3 * w231743.x := mul_le_mul_of_nonneg_left hxd (by positivity)
      _ = w231743.I * w231743.x ^ 4 := by ring
  refine ⟨R.w142080 w073787 hT hA, R.w831667 w073787, R.w729125 w073787,
    fun v w573381 p => R.w713071 w073787 h1 h2 (hA' p) p (v p) (w573381 p), ?_, ?_⟩
  · have w501123 : x₄ ≤ w231743.x := le_trans (le_max_left _ _) w254376
    have w874153 : 16 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * |6 + 2 * ((a + 12) * cH + 10 * (a + 8))| ≤ w231743.x :=
      le_trans (le_max_right _ _) w254376
    have hx0 : (0 : ℝ) < w231743.x := by linarith
    have hI : (0 : ℝ) ≤ w231743.I := Nat.cast_nonneg _
    have w019127 : (0 : ℝ) < R.Z := by linarith [R.w472339]
    have w985095 : Real.log R.Z ≤
        40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31)) * Real.log w231743.x := by
      have := Real.log_le_log w019127 R.w319990
      rwa [Real.log_rpow hx0] at this
    have hY := R.w364545 w073787 hT hA
    have w786050 := R.w670481 w073787
    have w811978 : (Fintype.card w231743.w.D : ℝ) = Fintype.card (L ≃ₐ[ℚ] L) := by
      exact_mod_cast w953319.w320291 w231743.w.tov166225
    rw [w811978] at w786050
    have ha0 := R.w128842
    set k := (a + 12) * cH + 10 * (a + 8) with hk
    have w532320 : 0 ≤ k := by positivity
    have hpc := R.w550935 w532320 hx1 R.w993878
    have hN : (w231743.N : ℝ) ≤ w231743.I * w231743.x := w497097.w327478
    have hP : (Fintype.card R.w558414 : ℝ) = w231743.N + w231743.I * R.v958648 := by
      rw [show Fintype.card R.w558414 = w231743.N + w231743.I * R.v958648 by simp [w497097.w558414]]; push_cast; ring
    have w704251 : (Fintype.card R.w558414 : ℝ) ≤ w231743.I * ((6 + 2 * k) * w231743.x) := by
      rw [hP]
      have : (w231743.I : ℝ) * R.v958648 ≤ w231743.I * (2 * k * w231743.x + 4) := mul_le_mul_of_nonneg_left hpc hI
      linarith [mul_le_mul_of_nonneg_left hx1 hI]
    set d : ℝ := (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) with w257869
    have w110546 : (1 : ℝ) ≤ d := by rw [w257869]; exact_mod_cast Fintype.card_pos
    set M := 40 * d * ((a + 12) * cH + 11 * (a + 31)) with hM
    have w579870 : (0 : ℝ) ≤ d := by linarith
    have w646646 : 0 ≤ M := by rw [hM]; positivity
    set w933254 := 6 + 2 * k with w292120
    have w217829 : 0 ≤ w933254 := by linarith
    rw [abs_of_nonneg w217829] at w874153
    have w239942 : 1 ≤ Real.log w231743.x := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have w125084 : (w231743.w246276 : ℝ) ≤ 2 * w231743.x * Real.log w231743.x ^ 2 := by
      have hc := Nat.ceil_lt_add_one (show 0 ≤ w231743.x * Real.log w231743.x ^ 2 by positivity)
      have : 1 ≤ w231743.x * Real.log w231743.x ^ 2 := one_le_mul_of_one_le_of_one_le hx1 (one_le_pow₀ w239942)
      show ((⌈w231743.x * Real.log w231743.x ^ 2⌉₊ : ℕ) : ℝ) ≤ _
      linarith
    have w154330 : Real.log R.sc'.T ≤ w908345 * M * Real.log w231743.x := by
      rw [R.w120267, Real.log_pow]
      calc (w908345 : ℝ) * Real.log R.Z ≤ w908345 * (M * Real.log w231743.x) := mul_le_mul_of_nonneg_left w985095 (Nat.cast_nonneg _)
        _ = _ := by ring
    have w163632 : 0 < 32 * d * w908345 * M * w933254 + 1 := by
      have : 0 ≤ 32 * d * w908345 * M * w933254 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) w646646) w217829
      linarith
    have w234689 : (32 * d * w908345 * M * w933254 + 1) * Real.log w231743.x ^ 3 ≤ w231743.x := by
      have h := w198760 w231743.x w501123
      simp only [Real.norm_eq_abs, id] at h
      rw [abs_of_nonneg (show 0 ≤ Real.log w231743.x ^ 3 by positivity), abs_of_nonneg hx0.le, abs_of_nonneg w646646,
        abs_of_nonneg w217829] at h
      have h' : Real.log w231743.x ^ 3 ≤ 1 / (32 * d * w908345 * M * w933254 + 1) * w231743.x := h
      calc (32 * d * w908345 * M * w933254 + 1) * Real.log w231743.x ^ 3
          ≤ (32 * d * w908345 * M * w933254 + 1) * (1 / (32 * d * w908345 * M * w933254 + 1) * w231743.x) :=
            mul_le_mul_of_nonneg_left h' w163632.le
        _ = w231743.x := by rw [← mul_assoc, mul_one_div_cancel w163632.ne', one_mul]
    have w662980 : 0 ≤ Real.log R.sc'.T := Real.log_nonneg R.w617048
    have hu : 16 * w933254 * (d * w231743.w246276 * Real.log R.sc'.T) ≤ w231743.x ^ 2 := by
      have e1 : d * w231743.w246276 * Real.log R.sc'.T ≤ d * (2 * w231743.x * Real.log w231743.x ^ 2) * (w908345 * M * Real.log w231743.x) :=
        mul_le_mul (mul_le_mul_of_nonneg_left w125084 (by linarith)) w154330 w662980
          (mul_nonneg (by linarith) (mul_nonneg (mul_nonneg (by norm_num) hx0.le) (sq_nonneg _)))
      have w671926 : 0 ≤ 2 * d * w908345 * M * w231743.x :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Nat.cast_nonneg _)) w646646) hx0.le
      have w694113 : (32 * d * w908345 * M * w933254 + 1) * (d * w231743.w246276 * Real.log R.sc'.T) ≤ 2 * d * w908345 * M * w231743.x ^ 2 := by
        calc (32 * d * w908345 * M * w933254 + 1) * (d * w231743.w246276 * Real.log R.sc'.T)
            ≤ (32 * d * w908345 * M * w933254 + 1) * (2 * d * w908345 * M * w231743.x * Real.log w231743.x ^ 3) :=
              mul_le_mul_of_nonneg_left (e1.trans_eq (by ring)) w163632.le
          _ = 2 * d * w908345 * M * w231743.x * ((32 * d * w908345 * M * w933254 + 1) * Real.log w231743.x ^ 3) := by ring
          _ ≤ 2 * d * w908345 * M * w231743.x * w231743.x := mul_le_mul_of_nonneg_left w234689 w671926
          _ = _ := by ring
      have w033666 : (32 * d * w908345 * M * w933254 + 1) * (16 * w933254 * (d * w231743.w246276 * Real.log R.sc'.T)) ≤
          (32 * d * w908345 * M * w933254 + 1) * w231743.x ^ 2 := by
        have := mul_le_mul_of_nonneg_left w694113 (show 0 ≤ 16 * w933254 by linarith)
        linarith [sq_nonneg w231743.x]
      exact le_of_mul_le_mul_left w033666 w163632
    have w306891 : 16 * w933254 ≤ w231743.x := by linarith [mul_nonneg (sub_nonneg.2 w110546) w217829]
    have w415306 : w231743.x ^ 2 ≤ w231743.x ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
    have w593114 : w231743.x ^ 3 ≤ w231743.x ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
    have w540085 : w933254 * w231743.x ≤ w231743.x ^ 4 / 16 := by linarith [mul_le_mul_of_nonneg_right w306891 hx0.le]
    have w651264 : w225675 (R.w654339 X) ^ 2 ≤ w231743.I * w231743.x ^ 4 / 8 := by
      calc w225675 (R.w654339 X) ^ 2 ≤ Fintype.card R.w558414 * (d * w231743.w246276 * Real.log R.sc'.T + 1) := hY
        _ ≤ (w231743.I * (w933254 * w231743.x)) * (d * w231743.w246276 * Real.log R.sc'.T + 1) :=
            mul_le_mul_of_nonneg_right w704251
              (add_nonneg (mul_nonneg (mul_nonneg w579870 (Nat.cast_nonneg _)) w662980) zero_le_one)
        _ = w231743.I * w231743.x * (w933254 * (d * w231743.w246276 * Real.log R.sc'.T)) + w231743.I * (w933254 * w231743.x) := by ring
        _ ≤ w231743.I * w231743.x * (w231743.x ^ 2 / 16) + w231743.I * (w231743.x ^ 4 / 16) := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hI hx0.le)
            · exact mul_le_mul_of_nonneg_left w540085 hI
        _ ≤ w231743.I * w231743.x ^ 4 / 8 := by linarith [mul_le_mul_of_nonneg_left w593114 hI]
    have w881253 : 0 ≤ Real.log w231743.q := le_trans (by positivity) w231743.w455381
    have w312553 : w225675 (R.w350316 X w698149) ^ 2 ≤ w231743.I * w231743.x ^ 4 / 8 := by
      calc w225675 (R.w350316 X w698149) ^ 2 ≤ Fintype.card R.w558414 * d * Real.log w231743.q := w786050
        _ ≤ (w231743.I * (w933254 * w231743.x)) * d * (2 * w231743.x ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right w704251 (by linarith)) hlq w881253
            (mul_nonneg (mul_nonneg hI (mul_nonneg w217829 hx0.le)) (by linarith))
        _ = w231743.I * w231743.x ^ 3 * (2 * d * w933254) := by ring
        _ ≤ w231743.I * w231743.x ^ 3 * (w231743.x / 8) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hI (pow_nonneg hx0.le 3))
        _ = w231743.I * w231743.x ^ 4 / 8 := by ring
    calc w225675 (R.w654339 X ⊞₂ R.w350316 X w698149) ^ 2 ≤ (w225675 (R.w654339 X) + w225675 (R.w350316 X w698149)) ^ 2 :=
          pow_le_pow_left₀ (w603083 _) (w920300.w717963.w342624 _ _) 2
      _ ≤ 2 * (w225675 (R.w654339 X) ^ 2 + w225675 (R.w350316 X w698149) ^ 2) := by
          linarith [sq_nonneg (w225675 (R.w654339 X) - w225675 (R.w350316 X w698149))]
      _ ≤ w231743.I * w231743.x ^ 4 := by linarith [w651264, w312553, mul_nonneg hI (pow_nonneg hx0.le 4)]
  · exact w392273

end w920300
