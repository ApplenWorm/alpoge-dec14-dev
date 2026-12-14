module

public import P.M39737
public import P.M64598
public import P.M30107
public import P.M38826
public import P.M12812
public import P.M48652
public import P.M63565

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v476208

open w883580 w357961 w357961.w080701 w903466

set_option maxHeartbeats 800000 in
theorem w868051 (hS : w416668) (c₁ : ℕ) :
    ∃ c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ q₀ : ℕ, q₀.Prime → (q₀ : ℝ) ≤ sc.T →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → w849085 m a → (∀ j μ, a j μ ≤ 1) → g.w616240 a →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.w158275 i) →
    ∀ (q : ℕ) [NeZero q], (q₀ : ℝ) ^ m * sc.T ^ c ≤ q →
    ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ sc.T / 2 →
    ∀ (J : w.w514595 sc Q a) (B : w131897 → ZMod Q) (X : w131897 → ZMod q), w369767 (v908891 B X) →
      w530770 (J.Y (v156606 B (w136914 X))) (w851296 w.A.tow058570 B) ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨w879939, hE⟩ := w725046.w842692 hS (c₁ + 1)
  refine ⟨w879939 + 4 * (c₁ + 5) + 2, ?_⟩
  intro w sc g hR hG q₀ hq₀ w474728 l L w717807 w054873 a m hm hst w399561 hon hsupp q _ hq Q _ hQ w119461 J B X hBX
  haveI : NeZero q₀ := ⟨hq₀.ne_zero⟩
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have hc : 4 * (c₁ + 5) + 1 ≤ w879939 + 4 * (c₁ + 5) + 2 := by omega
  have w706041 : (1 : ℝ) ≤ sc.T ^ (w879939 + 4 * (c₁ + 5) + 2) := one_le_pow₀ w857782
  have w480655 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have w877507 : (q₀ : ℝ) ^ m ≤ q := le_trans (le_mul_of_one_le_right (by positivity) w706041) hq
  have w877104 : q₀ ^ m ≤ q := by exact_mod_cast w877507
  have hs0 : 0 < q / q₀ ^ m := Nat.div_pos w877104 (pow_pos hq₀.pos m)
  haveI : NeZero (q / q₀ ^ m) := ⟨hs0.ne'⟩
  obtain ⟨X', w707912, w587630⟩ := w886351.w236504 (d := q₀ ^ m) (s := q / q₀ ^ m) w877104 rfl hBX
  have w071167 : (q : ℝ) ≤ Q := le_trans (le_mul_of_one_le_right w480655.le (one_le_pow₀ w857782)) hQ
  have w034466 : q₀ ^ m * (q / q₀ ^ m) ≤ Q := by
    have : q₀ ^ m * (q / q₀ ^ m) ≤ q := Nat.mul_div_le q (q₀ ^ m)
    have hq' : q ≤ Q := by exact_mod_cast w071167
    omega
  have w894379 : ((q₀ ^ m : ℕ) : ℝ) * sc.T ^ w879939 ≤ Q := by
    rw [Nat.cast_pow]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 (by omega)) (by positivity)) (hq.trans w071167)
  have w000881 := hE w sc g (w111917.mono (by omega) hR)
    (le_trans (pow_le_pow_right₀ (by
      obtain ⟨⟨-, -⟩, -, -, w874779, -⟩ := hR
      have w195375 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ w857782) w874779
      exact one_le_mul_of_one_le_of_one_le w195375 w857782) (by omega)) hG)
    q₀ hq₀ w474728 l L w717807 w054873 a m hm hst w399561 hon hsupp (q / q₀ ^ m) Q (by rw [← Nat.cast_pow]; exact w894379) w034466
    w119461 J B X' w707912
  obtain ⟨w955620, w815779, w553871⟩ := w250976.1 hBX
  obtain ⟨-, w256722, w619032⟩ := w250976.1 w707912
  have hY := (Indep.w381272 w955620 w553871 fun x : ZMod q => Equiv.addRight (((x.val : ℤ)) : ZMod Q)).1
  have hY' := (Indep.w381272 w955620 w619032 fun x : ZMod (q₀ ^ m * (q / q₀ ^ m)) =>
    Equiv.addRight (((x.val : ℤ)) : ZMod Q)).1
  have he := hR.1.1
  have w847956 : (sc.T ^ (4 * (c₁ + 5) + 1)) ≤ sc.T ^ (w879939 + 4 * (c₁ + 5) + 2) := pow_le_pow_right₀ w857782 (by omega)
  have w067448 : (sc.T ^ (w879939 + 4 * (c₁ + 5) + 2))⁻¹ ≤ (sc.T ^ (4 * (c₁ + 5) + 1))⁻¹ :=
    inv_anti₀ (by positivity) w847956
  have w242663 : ((q₀ ^ m : ℕ) : ℝ) / q ≤ (sc.T ^ (4 * (c₁ + 5) + 1))⁻¹ := by
    refine le_trans ?_ w067448
    rw [Nat.cast_pow, div_le_iff₀ w480655, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hq
  have hK1 : (1 : ℝ) ≤ sc.T ^ (4 * (c₁ + 5) + 1) := one_le_pow₀ w857782
  have w287814 : ((q₀ ^ m : ℕ) : ℝ) / q ≤ 1 / 4 := by
    refine w242663.trans ?_
    rw [one_div]
    exact inv_anti₀ (by norm_num) (le_trans (by norm_num) (le_trans w879478 (le_self_pow₀ w857782 (by omega))))
  have w713911 : v780494 (fun ω => w136914 (v156606 B (w136914 X)) ω ≠ w136914 (v156606 B (w136914 X')) ω) ≤ ((q₀ ^ m : ℕ) : ℝ) / q := by
    refine le_trans (w883580.w612694 fun ω h => ?_) w587630
    intro hc
    apply h
    simp only [w136914, v156606] at hc ⊢
    rw [hc]
  have hdist := w178017.w514595.w979577 w J J hY hY' w287814 w713911
  have w484146 : w225675 (w851296 w.A.tow058570 B) ≤ Real.sqrt sc.T := by
    have := w883580.w850479 w.A.tow058570 w955620 (fun x => x) (T := sc.T) (by linarith)
    simpa using this
  have hab := w366186 (w851296 w.A.tow058570 B) (J.Y (v156606 B (w136914 X))) (J.Y (v156606 B (w136914 X')))
  rw [w044525 (w851296 _ _) (J.Y _), w044525 (w851296 _ _) (J.Y _)] at hab
  have w579870 : 0 ≤ dist (J.Y (v156606 B (w136914 X))) (J.Y (v156606 B (w136914 X'))) := dist_nonneg
  have hmul := mul_le_mul w484146 hdist w579870 (Real.sqrt_nonneg _)
  have w399197 := (le_abs_self _).trans hab
  have w185869 : sc.e ≤ (sc.T ^ (4 * (c₁ + 5)))⁻¹ :=
    he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by omega)))
  have he0 : 0 ≤ sc.e := sc.w126749.le
  have w020018 : sc.τ ≤ sc.e := by
    have h1 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith [sc.w174030, one_div_le_one_div_of_le (by norm_num) w857782]
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.w840497
      _ ≤ sc.e / sc.T := pow_le_of_le_one h0 h1 (by norm_num)
      _ ≤ sc.e := div_le_self he0 w857782
  have hx0 : 0 ≤ 2 * (((q₀ ^ m : ℕ) : ℝ) / q) + 2 * sc.τ := by
    have := sc.w282656; positivity
  have hxK : 2 * (((q₀ ^ m : ℕ) : ℝ) / q) + 2 * sc.τ ≤ (sc.T ^ (4 * (c₁ + 5)))⁻¹ := by
    have h1 : sc.e ≤ (sc.T ^ (4 * (c₁ + 5) + 1))⁻¹ := he.trans w067448
    have h2 : (sc.T ^ (4 * (c₁ + 5) + 1))⁻¹ = (sc.T ^ (4 * (c₁ + 5)))⁻¹ * sc.T⁻¹ := by
      rw [pow_succ, mul_inv]
    have h3 : sc.T⁻¹ ≤ 1 / 100 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) w879478
    have h4 : 0 ≤ (sc.T ^ (4 * (c₁ + 5)))⁻¹ := by positivity
    have h5 : (sc.T ^ (4 * (c₁ + 5)))⁻¹ * sc.T⁻¹ ≤ (sc.T ^ (4 * (c₁ + 5)))⁻¹ * (1 / 100) :=
      mul_le_mul_of_nonneg_left h3 h4
    linarith
  have hnum := w771270.w427768 w879478 he0 w185869 hx0 hxK
  calc w530770 (J.Y (v156606 B (w136914 X))) (w851296 w.A.tow058570 B)
      ≤ w530770 (J.Y (v156606 B (w136914 X'))) (w851296 w.A.tow058570 B) +
        w225675 (w851296 w.A.tow058570 B) * dist (J.Y (v156606 B (w136914 X))) (J.Y (v156606 B (w136914 X'))) := by linarith [w399197]
    _ ≤ (sc.T ^ (c₁ + 1))⁻¹ + Real.sqrt sc.T * (20 * sc.e + 20 * w176568 (2 * (((q₀ ^ m : ℕ) : ℝ) / q) + 2 * sc.τ) sc.T) :=
        add_le_add w000881 hmul
    _ ≤ (sc.T ^ c₁)⁻¹ := hnum

end w920300.v476208
