module
public import P.M23050
import P.M38826
import P.M02033

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216.w523470.w405892

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w648824

namespace w788208

theorem w208259 {T : ℝ} (hT : 100 ≤ T) : 1 ≤ Real.log T := by
  have he : Real.exp 1 ≤ T := le_trans (by linarith [Real.exp_one_lt_d9]) hT
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 1) he

theorem w776599 {T : ℝ} (hT : 100 ≤ T)
    (w080981 : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) :
    ∃ Q : ℕ, 0 < Q ∧ T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧ Real.log Q ≤ T ^ (1 / 1000 : ℝ) := by
  have w404670 : 0 < T := by linarith
  set lo : ℝ := T ^ (1 / 2000 : ℝ) with hlo
  have w971163 : 0 ≤ lo := Real.rpow_nonneg w404670.le _
  have hL := w208259 hT
  have he1 : 1 ≤ Real.exp lo := Real.one_le_exp w971163
  have w094685 : Real.exp lo ≤ (⌈Real.exp lo⌉₊ : ℝ) := Nat.le_ceil _
  have w423175 : (⌈Real.exp lo⌉₊ : ℝ) < Real.exp lo + 1 := Nat.ceil_lt_add_one (by positivity)
  have w190203 : (0 : ℝ) < (⌈Real.exp lo⌉₊ : ℝ) := lt_of_lt_of_le (by norm_num) (he1.trans w094685)
  refine ⟨⌈Real.exp lo⌉₊, by exact_mod_cast w190203, ?_, ?_⟩
  · calc lo = Real.log (Real.exp lo) := (Real.log_exp lo).symm
      _ ≤ Real.log (⌈Real.exp lo⌉₊ : ℝ) := Real.log_le_log (Real.exp_pos lo) w094685
  · have w032940 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hle : (⌈Real.exp lo⌉₊ : ℝ) ≤ Real.exp (lo + 1) := by
      rw [Real.exp_add]; nlinarith [Real.exp_pos lo]
    have h3 : Real.log (⌈Real.exp lo⌉₊ : ℝ)    ≤ lo + 1 :=
      (Real.log_le_log w190203 hle).trans (Real.log_exp _).le
    linarith

variable {w : w883580.w178017} {sc : w816080}

theorem w590131 (hT : w841544 sc) {Q r : ℕ} [NeZero Q] [NeZero r]
    {top a : ℕ → ℝ → ℝ≥0} (J : w.w514595 sc Q top) (ha : ∀ m, Measurable (a m)) (hle : ∀ m μ, a m μ ≤ top m μ)
    {ζ : w551197 w sc r a} (hζ : w464626 ζ) {X : w131897 → ZMod r} (hX : w369767 X) :
    w225675 (ζ.Y X) ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) := by
  have w722820 : 1 ≤ sc.Y := by linarith [sc.w581903]
  have h1 : ∀ m μ, a m μ ≤ 1 := fun m μ => (hle m μ).trans (J.le_one m μ)
  have hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h => by
    have htop : top m μ ≠ 0 := fun h0 => h (le_antisymm ((hle m μ).trans h0.le) zero_le)
    exact ⟨(J.supp m μ htop).1, lt_of_lt_of_le (J.supp m μ htop).2 sc.w498222⟩
  have hg : w081091 sc.n a a ≤ sc.T ^ (1 / 1000 : ℝ) := (w957713 ha h1 w722820 hs).trans hT.2.1
  have hn := (abs_le.mp (hζ.w803044 X hX)).2
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : 1 / sc.T ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have h1t : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  linarith

end w788208

variable {w : w883580.w178017} {sc : w816080} {w779923 : w566519} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem w521666 (H : v232698 w sc w779923 q q' p g g' top lam)
    {ζ : w551197 w sc q (p + (1 - lam) • g)} (hζ : w648824.w464626 ζ)
    {Z : w131897 → ZMod q} (w512847 : w369767 Z) :
    w225675 (ζ.Y Z) ≤ 10 * sc.T ^ (1 / 2000 : ℝ) := by
  have hT := H.w350050
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  obtain ⟨Q, w307765, w328297, w109546⟩ := w788208.w776599 w879478 H.w654594
  haveI : NeZero Q := ⟨w307765.ne'⟩
  obtain ⟨J⟩ := (H.w746093 top H.w321324.2.2.2 H.tiles.2.2.2 (fun _ _ => le_rfl)).1 Q w328297 w109546
  have hle : ∀ j μ, (p + (1 - lam) • g) j μ ≤ top j μ := fun j μ => by
    have h := H.le_top j μ
    have hg := H.w131021 j μ
    show p j μ + (1 - lam) * g j μ ≤ top j μ
    exact le_trans (by gcongr) h
  have hm : ∀ m, Measurable ((p + (1 - lam) • g) m) := fun m => by
    have h := (H.w321324.1.1 m).add ((H.w321324.2.1.1 m).const_smul (1 - lam))
    exact h
  have hn := w788208.w590131 hT J hm hle hζ w512847
  set s : ℝ := sc.T ^ (1 / 2000 : ℝ) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg w404670.le _
  have hss : s ^ 2 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
    norm_num
  have h0 : 0 ≤ w225675 (ζ.Y Z) := dist_nonneg
  by_contra hc
  push_neg at hc
  have := mul_self_lt_mul_self (by positivity) hc
  nlinarith

end w920300.v193216.w523470.w405892
