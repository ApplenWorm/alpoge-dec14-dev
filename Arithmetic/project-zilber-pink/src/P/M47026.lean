module
public import P.M98102
public import P.M51302
public import P.M73273
public import P.M82896
public import P.M72055
public import P.M88122
public import P.M03228
public import P.M42796
public import P.M87564
public import P.M88929
public import P.M65918

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


set_option maxHeartbeats 800000 in
open Classical in
theorem w731877 (w : w178017 L) (ω : v052466) {S δ : ℝ} (hS : 100 ≤ S) (hω : w.w231743 ω)
    (hc : w.w809109 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {k : ℕ} (hk : 1 ≤ k)
    (w858857 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (w557112 : ∀ v, (w858857 v).det = 1)
    (hap : Pairwise fun v v' => w858857 v 0 0 * w858857 v' 0 1 - w858857 v 0 1 * w858857 v' 0 0 ≠ 0) {Hn : ℕ} (w691000 : 1 ≤ Hn)
    (hH : ∀ v i j, NumberField.house ((w858857 v i j : 𝓞 L) : L) ≤ Hn) (w463900 : Real.log Hn ≤ S)
    (hoff : ∀ v, w858857 v 0 1 ≠ 0) {u : w.W.M.F} (w338389 : w.w152852 u) {w281968 : ℝ} (hu : w032032 u w281968) {t ρ₀ : ℝ}
    (ht : 1 ≤ t) (w150613 : 1 ≤ ρ₀) {y : Fin k → w.W.M.F} {R : ℝ} {B : Fin k → ℝ}
    (hy : ∀ v, w.IsRat (y v) R (B v))
    (w667996 : ∀ v a, u.step (a / t + ρ₀) ≤ (y v).step a ∧ (y v).step a ≤ u.step (a / t - ρ₀))
    (hρ : (k : ℝ) * (R + 3) ≤ S) (hB : ∑ v, B v ≤ S) (hΛ : S ^ 20 ≤ ω.Λ) :
    ∃ x, w.IsRat x (k * (R + 3) + 2 * k)
        (∑ v, B v + 4 * w.w809109 * (k * t * (ρ₀ + 1)) ^ 2 * Real.log (2 * Hn) +
          w.w809109 * (k * t) * (w281968 + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1))) ∧
      ω.w953472 δ fun P => ∀ hP : P ∈ w.w467740, ∀ nd : Fin k → OnePoint (w637941 P), Function.Injective nd →
        (∀ v, w546321 (w.ι P hP) (w858857 v) (w904492.v749107 (nd v)) = 0) → ∀ s : OnePoint (w637941 P),
        s ∉ Set.range nd → (w904492.v749107 s).1 = 0 → ∀ z : OnePoint (w637941 P) → (w.A.res P).M.F,
          dist (w.v040221 P x) (w926984 (P : ℕ) (Finset.univ.image nd) z s) ≤
            ∑ v, dist (w.v040221 P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).v463997| := by
  have w532320 : (0 : ℝ) < k := by exact_mod_cast hk
  have w209920 : v296260 (w.W.M.Sub Unit) = 1 := by rw [w322504.w948958]; exact w.W.mass
  have w221876 : 0 ≤ R := w368653.w260403 w209920 (hy ⟨0, hk⟩).range
  have w807124 : 0 ≤ w281968 := w368653.w260403 w209920 hu
  have hS0 : 0 < S := by linarith
  have w522544 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have w628739 : 0 ≤ w.w809109 := by linarith [w.w949725.hundred]
  have w579870 : (0 : ℝ) ≤ Fintype.card w.D := by positivity
  have w317364 : (Fintype.card w.D : ℝ) ≤ S := w.w284840.trans hc
  set R' : ℕ := ⌈R⌉₊ + 2 with w670018
  have w461024 : R + 2 * 1 ≤ (R' : ℝ) := by
    have := Nat.le_ceil R
    rw [w670018]
    push_cast
    linarith
  have w518390 : (R' : ℝ) ≤ R + 3 := by
    have := Nat.ceil_lt_add_one w221876
    rw [w670018]
    push_cast
    linarith
  choose z w802131 w988301 w201816 w937726 w305968 w397141 using
    fun v => w196591 w (hy v) one_pos w461024
  simp only [mul_one] at w937726 w305968 w397141
  unfold w038385 at w397141
  have hzint : ∀ v, w904492.w327685 (z v) R' := fun v => w368653.w956802 (w988301 v)
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  set nd : Fin k → OnePoint L := fun v => w900374.w628546 (algebraMap (𝓞 L) L) (w858857 v) with w407864
  have hnd : ∀ v, w546321 (algebraMap (𝓞 L) L) (w858857 v) (w904492.v749107 (nd v)) = 0 := fun v =>
    w900374.w311738 _ (w858857 v)
  have w727000 : Function.Injective nd := w900374.w229613 hap
  set Z : OnePoint L → w.W.M.F := fun s => z (Function.invFun nd s) with w508491
  have w512847 : ∀ v, Z (nd v) = z v := fun v => by simp only [w508491, Function.leftInverse_invFun w727000 v]
  set s₀ : OnePoint L := ((0 : L) : OnePoint L) with w899425
  have w897110 : w904492.v749107 s₀ = (0, 1) := rfl
  have w762180 : ∀ v, w858857 v 0 0 * (0, 1).1 + w858857 v 0 1 * (0, 1).2 ≠ 0 := fun v => by simpa using hoff v
  have w220145 : (1 : ℝ) ≤ Hn := by exact_mod_cast w691000
  have w767044 : NumberField.house (((0 : 𝓞 L) : L)) ≤ Hn := by
    have := NumberField.house_intCast (K := L) 0
    simp only [Int.cast_zero, abs_zero] at this
    simp only [map_zero, ZeroMemClass.coe_zero, this]
    positivity
  have w420040 : NumberField.house (((1 : 𝓞 L) : L)) ≤ Hn := by
    have := NumberField.house_intCast (K := L) 1
    simp only [Int.cast_one, abs_one] at this
    have e1 : ((1 : 𝓞 L) : L) = 1 := map_one (algebraMap (𝓞 L) L)
    rw [e1, this]
    exact_mod_cast w691000
  have hcop : IsCoprime ((0, 1) : 𝓞 L × 𝓞 L).1 ((0, 1) : 𝓞 L × 𝓞 L).2 := isCoprime_zero_left.2 isUnit_one
  obtain ⟨w549770, w346488, w192890, w336717, w182489, w521841, w753979⟩ :=
    w372811 w (p := (0, 1)) w858857 w557112 hap w691000 hH hcop w767044 w420040 w762180 nd hnd Z
      (fun v => by rw [w512847]; exact w802131 v) (fun v => by rw [w512847]; exact hzint v) s₀ (by simp [w897110])
  set F := w029595 nd Z R' s₀ with w517647
  let E : w.w555175 k :=
    { w348812 w w858857 w557112 hap z R' hzint with
      w858857 := w858857
      cast := fun _ => rfl
      one := w557112
      fin := w802131
      H := Hn
      one_le := w691000
      bound := hH }
  have w479898 : E.w932892 (0, 1) := by
    have h := w192740 w w557112 hap hcop w762180 z R' hzint
    simpa using h
  have hFE : F = E.v892529 (0, 1) := by
    have h := w104685 w w557112 hap hcop w762180 (nd := nd) (fun v => hnd v) (N := Finset.univ.image nd)
      (fun u => by simp) Z (R := R') (fun v => by rw [w512847]; exact hzint v) (s := s₀) (by simp [w897110])
    rw [w517647]
    unfold w029595
    rw [h]
    have key : ∀ (y₁ : Fin k → w.W.M.F) (h₁ : ∀ v, w904492.w327685 (y₁ v) R'), y₁ = z →
        (w348812 w w858857 w557112 hap y₁ R' h₁).v892529 (((0 : 𝓞 L) : L), ((1 : 𝓞 L) : L)) = E.v892529 (0, 1) := by
      rintro y₁ h₁ rfl
      simp only [map_zero, map_one, ZeroMemClass.coe_zero, OneMemClass.coe_one]
      rfl
    exact key _ _ (funext w512847)
  set t' : ℝ≥0 := ⟨t, by linarith⟩ with w536805
  have w832694 : (t' : ℝ) = t := rfl
  have w758230 : t' ≠ 0 := by
    intro h
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
    simp only [w832694, NNReal.coe_zero] at this
    linarith
  have w846707 : 0 < t := by linarith
  set w595871 : ℕ := ⌈t * ρ₀⌉₊ + 2 with w411379
  have w073853 : t * ρ₀ + 2 ≤ (w595871 : ℝ) := by
    have := Nat.le_ceil (t * ρ₀)
    rw [w411379]
    push_cast
    linarith
  have w071451 : (w595871 : ℝ) ≤ 2 * t * (ρ₀ + 1) := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ t * ρ₀)
    rw [w411379]
    push_cast
    have := one_le_mul_of_one_le_of_one_le ht w150613
    linarith
  have w424931 : ∀ a, (t' • u).step a = u.step (a / t) := fun a => w560912.w927538 w758230 u a
  have w202373 : w.w152852 (t' • u) := by
    refine ⟨w338389.1.subset ?_, fun a => ?_⟩
    · rintro _ ⟨a, rfl⟩
      exact ⟨a / t, (w424931 a).symm⟩
    · rw [w424931]
      exact w338389.2 _
  have hlo : ∀ v a, ((t' • u).v933416 (-(w595871 : ℝ))).step a ≤ (E.z v).step a := by
    intro v a
    rw [w560912.w328518, w424931]
    refine le_trans (u.anti ?_) (le_trans (w667996 v (a + 2)).1 ((w397141 v) a).1)
    have e : (a + 2) / t + ρ₀ = (a + 2 + t * ρ₀) / t := by field_simp
    rw [e, sub_neg_eq_add]
    exact div_le_div_of_nonneg_right (by linarith) w846707.le
  have hhi : ∀ v a, (E.z v).step a ≤ ((t' • u).v933416 (w595871 : ℝ)).step a := by
    intro v a
    rw [w560912.w328518, w424931]
    refine le_trans ((w397141 v) a).2 (le_trans (w667996 v (a - 2)).2 (u.anti ?_))
    have e : (a - 2) / t - ρ₀ = (a - 2 - t * ρ₀) / t := by field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) w846707.le
  have w040236 := w463483 w hk E w479898 (u := t' • u) (R := t * w281968) (ρ := w595871) (by rw [w411379]; omega)
    w202373 (hu.smul t') hlo hhi
  have hDF : w.v319926 F ≤ ∑ v, B v + 4 * w.w809109 * (k * t * (ρ₀ + 1)) ^ 2 * Real.log (2 * Hn) +
      w.w809109 * (k * t) * (w281968 + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1)) := by
    rw [hFE]
    refine w040236.trans ?_
    have h1 : ∑ v, w.v319926 (E.z v) ≤ ∑ v, B v := Finset.sum_le_sum fun v _ => w201816 v
    have h2 := w032542.w968244 (c := w.w809109) (k := (k : ℝ)) (w281968 := w281968) (Hn := (Hn : ℝ)) w628739
      (by exact_mod_cast hk) ht w150613 w807124 w220145 w073853 w071451
    change _ + w.w809109 * ((k : ℝ) * w595871) ^ 2 * Real.log (2 * (Hn : ℝ)) +
      w.w809109 * k * (t * w281968 + 4 * w595871) * Real.log (24 * k * w595871) ≤ _
    linarith
  have w460637 : |F.v463997| ≤ 2 * k := by
    rw [w192890]
    calc |∑ v, (Z (nd v)).v463997| ≤ ∑ v, |(Z (nd v)).v463997| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Fin k, (2 : ℝ) := Finset.sum_le_sum fun v _ => by rw [w512847]; exact w305968 v
      _ = 2 * k := by simp [mul_comm]
  have w942730 : (k : ℝ) * R' ≤ k * (R + 3) := mul_le_mul_of_nonneg_left w518390 w532320.le
  refine ⟨F.w219048, (Ext.IsRat.w219048 w549770 w346488).mono (by linarith) hDF, ?_⟩
  set w140197 := (Finset.univ : Finset (Fin k × Fin k)).filter (fun w285451 => w285451.1 ≠ w285451.2) with w218117
  set cr : Fin k × Fin k → 𝓞 L := fun w285451 => w858857 w285451.1 0 0 * w858857 w285451.2 0 1 - w858857 w285451.1 0 1 * w858857 w285451.2 0 0 with w652731
  have w772771 : (1 : ℝ) ≤ 2 * (Hn : ℝ) ^ 2 := by nlinarith
  have hm1 := v052466.w600634 ω w140197 (fun _ => (Fintype.card w.D : ℝ) * Real.log (2 * (Hn : ℝ) ^ 2) / ω.Λ)
    (fun w285451 P => ∀ hP : P ∈ w.w467740, w.ι P hP (cr w285451) ≠ 0)
    fun w285451 hvw => w.w122200 hω (hap (Finset.mem_filter.1 hvw).2)
      (w032542.w916540 (hH w285451.1) (hH w285451.2)) w772771
  have w304552 := v052466.w600634 ω Finset.univ (fun _ => (Fintype.card w.D : ℝ) * Real.log Hn / ω.Λ)
    (fun v P => ∀ hP : P ∈ w.w467740, w.ι P hP (w858857 v 0 1) ≠ 0) fun v _ => w.w122200 hω (hoff v) (hH v 0 1) w220145
  have w513716 : (0 : ℝ) < R' := by linarith
  set K := δ ^ 2 / (4 * k * R') with w423438
  have hK : 0 < K := by positivity
  have w078760 := w.w597227 hω w336717 w182489 w521841 hK
  have hm := v052466.w953472.v873474 ω (v052466.w953472.v873474 ω hm1 w304552) w078760
  refine v052466.w953472.mono ω hm ?_ ?_
  · have w302204 : (k : ℝ) ≤ S := by nlinarith [mul_nonneg w532320.le w221876]
    have w107921 : (k : ℝ) * R' ≤ S := by linarith
    have hS1 : (1 : ℝ) ≤ S := by linarith
    have w595263 : S ^ 2 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    have w912697 : S ^ 3 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    have w813126 : S ^ 4 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    have w906878 : 0 ≤ Real.log (Hn   : ℝ) := Real.log_nonneg w220145
    have w203211 : Real.log (2 * (Hn  : ℝ) ^ 2) ≤ 1 + 2 * S := by
      rw [Real.log_mul (by norm_num)  (by positivity), Real.log_pow]
      push_cast
      linarith [Real.log_two_lt_d9]
    have w496136 : 0 ≤ Real.log (2    * (Hn : ℝ) ^ 2) := Real.log_nonneg w772771
    have e1 : ∑ w815796 ∈ w140197, (Fintype.card w.D : ℝ) * Real.log (2 * (Hn : ℝ) ^ 2) / ω.Λ ≤ δ / 3 := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc]
      apply w368653.w921558 hS hδ hΛ
      have hcard : (w140197.card : ℝ) ≤ S ^ 2 := by
        have h1 : w140197.card ≤ k * k := (Finset.card_filter_le _ _).trans (by simp)
        have h2 : (w140197.card : ℝ) ≤ k * k := by exact_mod_cast h1
        nlinarith
      calc (w140197.card : ℝ) * ((Fintype.card w.D : ℝ) * Real.log (2 * (Hn : ℝ) ^ 2))
          ≤ S ^ 2 * (S * (1 + 2 * S)) :=
            mul_le_mul hcard (mul_le_mul w317364 w203211 w496136 hS0.le) (by positivity) (by positivity)
        _ = S ^ 3 + 2 * S ^ 4 := by ring
        _ ≤ 10 ^ 5 * S ^ 7 := by linarith [pow_pos hS0 7]
    have e2 : ∑ _v : Fin k, (Fintype.card w.D : ℝ) * Real.log Hn / ω.Λ ≤ δ / 3 := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc]
      apply w368653.w921558 hS hδ hΛ
      rw [Finset.card_univ, Fintype.card_fin]
      calc (k : ℝ) * ((Fintype.card w.D : ℝ) * Real.log Hn) ≤ S * (S * S) :=
            mul_le_mul w302204 (mul_le_mul w317364 w463900 w906878 hS0.le) (by positivity) hS0.le
        _ = S ^ 3 := by ring
        _ ≤ 10 ^ 5 * S ^ 7 := by linarith [pow_pos hS0 7]
    have hD : ∑ v, w.v319926 (Z (nd v)) ≤ S := by
      simp only [w512847]
      exact (Finset.sum_le_sum fun v _ => w201816 v).trans hB
    have w779834 : (0 : ℝ) < k * R' := mul_pos w532320 w513716
    have w262360 : 0 ≤ Real.log (2 * Hn * k * R') := by
      apply Real.log_nonneg
      have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have h2 : (1 : ℝ) ≤ R' := by linarith
      have := one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by linarith : (1 : ℝ) ≤ 2 * Hn) h1) h2
      linarith
    have hL : Real.log (2 * Hn * k * R') ≤ 2 * S + 1 := by
      rw [show (2 : ℝ) * Hn * k * R' = (2 * Hn) * (k * R') by ring,
        Real.log_mul (by positivity) w779834.ne', Real.log_mul (by norm_num) (by positivity)]
      have := Real.log_le_sub_one_of_pos w779834
      linarith [Real.log_two_lt_d9]
    have hX : ∑ v, w.v319926 (Z (nd v)) + w.w809109 * ((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R') ≤
        5 * S ^ 4 := by
      have hsq : ((k : ℝ) * R') ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ w779834.le w107921 2
      have h1 : ((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R') ≤ S ^ 2 * (2 * S + 1) :=
        mul_le_mul hsq hL w262360 (by positivity)
      have h2 : w.w809109 * (((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R')) ≤ S * (S ^ 2 * (2 * S + 1)) :=
        mul_le_mul hc h1 (by positivity) hS0.le
      have w557845 : S ≤ S ^ 4 := by
        calc S = S ^ 1 := (pow_one S).symm
          _ ≤ S ^ 4 := pow_le_pow_right₀ hS1 (by norm_num)
      have w890022 : S ^ 3 ≤ S ^ 4 := pow_le_pow_right₀ hS1 (by norm_num)
      have e : S * (S ^ 2 * (2 * S + 1)) = 2 * S ^ 4 + S ^ 3 := by ring
      have e' : w.w809109 * ((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R') =
          w.w809109 * (((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R')) := by ring
      linarith
    have w694113 := w032542.w287696 hS hδ hΛ w779834 w107921 w579870 w317364 hX
    have w447797 : (Fintype.card w.D : ℝ) * (2 * k * R' * (∑ v, w.v319926 (Z (nd v)) +
        w.w809109 * ((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R'))) / (K * ω.Λ) ≤ δ / 3 := by
      rw [w423438]
      have w221971 : (4 : ℝ) * k * R' = 4 * (k * R') := by ring
      rw [w221971]
      have ee' : (2 : ℝ) * k * R' = 2 * (k * R') := by ring
      rw [ee']
      exact w694113
    linarith
  · rintro P - ⟨⟨hP1, hP2⟩, w169846⟩ hP w258507 hinj w908846 s hs hs1 w476996
    have w146387 : Pairwise fun v v' => (w.w526876 P hP).1.ι (w858857 v 0 0 * w858857 v' 0 1 - w858857 v 0 1 * w858857 v' 0 0) ≠ 0 :=
      fun v v' w920957 => hP1 (v, v') (Finset.mem_filter.2 ⟨Finset.mem_univ _, w920957⟩) hP
    have w376242 : ∀ v, (w.w526876 P hP).1.ι (w858857 v 0 0 * (0, 1).1 + w858857 v 0 1 * (0, 1).2) ≠ 0 := fun v => by
      show w.ι P hP (w858857 v 0 0 * (0, 1).1 + w858857 v 0 1 * (0, 1).2) ≠ 0
      simpa using hP2 v (Finset.mem_univ v) hP
    set w855427 : OnePoint (w637941 P) → (w.A.res P).M.F := fun x => w.v040221 P (z (Function.invFun w258507 x))
      with w905584
    have w274394 : ∀ v, w855427 (w258507 v) = w.v040221 P (z v) := fun v => by
      simp only [w905584, Function.leftInverse_invFun hinj v]
    have w489167 : ∀ v, w855427 (w258507 v) = w.w420401 (w.w526876 P hP) (Z (nd v)) := fun v => by
      rw [w274394, w512847, w.w374367 hP]
    have w359813 := w753979 (w.w526876 P hP) w146387 w376242 w258507 w908846 w855427 w489167 s
      (by show (w904492.v749107 s).1 * w.ι P hP 1 = (w904492.v749107 s).2 * w.ι P hP 0; rw [hs1]; simp)
    have w796950 : dist (w.w420401 (w.w526876 P hP) F) (w029595 w258507 w855427 R' s) ^ 2 ≤
        4 * k * R' * w336717 (w.w526876 P hP) := w359813
    have hint : w926984 (P : ℕ) (Finset.univ.image w258507) w855427 s = w029595 w258507 w855427 R' s := by
      unfold w029595
      refine w248261 (P : ℕ) _ w855427 s fun x hx => ?_
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
      rw [w274394]
      exact w.w815911 hP (hzint v)
    have w850461 : dist (w.w420401 (w.w526876 P hP) F) (w029595 w258507 w855427 R' s) ≤ δ := by
      have hlt : 4 * k * R' * w336717 (w.w526876 P hP) < δ ^ 2 := by
        have h := w169846 hP
        rw [w423438, lt_div_iff₀ (by positivity)] at h
        linarith
      by_contra hgt
      push Not at hgt
      have := pow_lt_pow_left₀ hgt w522544.le two_ne_zero
      linarith
    have w110546 : dist (w.v040221 P F) (w029595 w258507 w855427 R' s) ≤ δ := by
      rw [w.w374367 hP]
      exact w850461
    set G := w926984 (P : ℕ) (Finset.univ.image w258507) w476996 s with w281082
    have w469865 : dist (w029595 w258507 w855427 R' s) G ≤ ∑ v, dist (w.v040221 P (y v)) (w476996 (w258507 v)) + 2 * k := by
      rw [← hint]
      refine (w228926 (P : ℕ) _ w855427 w476996 s).trans ?_
      rw [Finset.sum_image fun v _ v' _ h => hinj h]
      calc ∑ v, dist (w855427 (w258507 v)) (w476996 (w258507 v)) ≤ ∑ v, (dist (w.v040221 P (y v)) (w476996 (w258507 v)) + 2) := by
            refine Finset.sum_le_sum fun v _ => ?_
            rw [w274394]
            have h1 := w.w608838 P (z v) (y v)
            have h2 := dist_triangle (w.v040221 P (z v)) (w.v040221 P (y v)) (w476996 (w258507 v))
            linarith [w937726 v]
        _ = ∑ v, dist (w.v040221 P (y v)) (w476996 (w258507 v)) + 2 * k := by
            rw [Finset.sum_add_distrib]
            simp [mul_comm]
    have w279374 : G.v463997 = ∑ v, (w476996 (w258507 v)).v463997 := by
      rw [w281082, w931324, Finset.sum_image fun v _ v' _ h => hinj h]
    have w293533 : v296260 ((w.A.res P).M.Sub Unit) = 1 := (w.A.res P).mass
    rw [w.w978571 P]
    calc dist (w.v040221 P F).w219048 G ≤ dist (w.v040221 P F).w219048 G.w219048 + dist G.w219048 G := dist_triangle _ _ _
      _ ≤ dist (w.v040221 P F) G + |G.v463997| :=
          add_le_add (w560912.w473092 w293533 _ _) (le_of_eq (Lift.w979750 w293533 G))
      _ ≤ dist (w.v040221 P F) (w029595 w258507 w855427 R' s) + dist (w029595 w258507 w855427 R' s) G + |G.v463997| := by
          gcongr
          exact dist_triangle _ _ _
      _ ≤ _ := by
          rw [w279374]
          linarith

end w883580.Field.v690086
