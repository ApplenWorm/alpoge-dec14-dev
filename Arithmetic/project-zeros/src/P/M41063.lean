module
public import P.M68873
import P.M44039
import P.M18461
import P.M03378
import P.M27143
import P.M00765
import P.M04475
import P.M73284
import P.M63565
import P.M09968

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527.w664613
open w920300.v359527
open w883580 w357961 w357961.w080701 w903466 v767560 w920300.w047857 w920300.Filter

private theorem w372148 {Θ : ℝ} (hΘ : 2 ≤ Θ) (x : ℕ) : (x : ℝ) ≤ Θ ^ x :=
  calc (x : ℝ) ≤ 2 ^ x := by exact_mod_cast Nat.lt_two_pow_self.le
    _ ≤ Θ ^ x := pow_le_pow_left₀ (by norm_num) hΘ x

private theorem w731984 {Θ T x : ℝ} {c : ℕ} (hΘ : 0 ≤ Θ) (h : Θ ^ c ≤ T) (hx : 0 ≤ x) :
    Θ ^ ((c : ℝ) * x) ≤ T ^ x := by
  rw [Real.rpow_mul hΘ, Real.rpow_natCast]
  exact Real.rpow_le_rpow (pow_nonneg hΘ c) h hx

private theorem w185282 {Θ T x : ℝ} {c : ℕ} (hΘ : 0 < Θ) (h : Θ ^ c ≤ T) (hx : 0 ≤ x) :
    T ^ (-x) ≤ Θ ^ (-((c : ℝ) * x)) := by
  have hT : 0 ≤ T := (pow_pos hΘ c).le.trans h
  rw [Real.rpow_neg hT, Real.rpow_neg hΘ.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hΘ _) (w731984 hΘ.le h hx)

private theorem w526443 {w : w883580.w178017} {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {τ' e e' : ℝ} {y : w889322 w (∀ α, ZMod (q α))}
    {yp : ∀ P : Nat.Primes, (w131897 → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h : v922859 sc τ' y yp e) (he : e ≤ e') : v922859 sc τ' y yp e' := by
  intro X hX
  exact v052466.w953472.mono sc.ω (h X hX) he fun P _ hP E hE w669738 => (hP E hE w669738).trans he

theorem w282875 (hTS : v193216.w103517) (w158879 : w883580.w416668) : w034033 := by
  obtain ⟨w514400, w960047⟩ := w175903 hTS
  obtain ⟨w839871, w487710⟩ := w265185 w158879
  obtain ⟨w910577, w756497⟩ := w806247
  refine ⟨w514400 + w839871 + w910577, fun ce hce A => ?_⟩
  obtain ⟨C, w729349, hq⟩ := w960047 ce (by omega) (A + 1)
  obtain ⟨c₂, hmo⟩ := w487710 ce (w729349 + 1)
  set s : ℕ := w729349 + c₂ + w910577 + 20 * ce + 729 * A + 20000 with hs
  refine ⟨C, 1000000 * s * s, ?_⟩
  intro w sc g hR w040182 hG w889606 w528228 he Θ r m k hm1 w062960 hrn w156941 hΘ w671688 w981415 hβ hη ϖ i₀ hi₀ w339800 hϖ f hf hft
  set c : ℕ := 1000000 * s * s with hc
  have hs1 : 1 ≤ s := by omega
  have w969436 : 10000 + 20 * ce ≤ s := by omega
  have w890153 : 1000000 * s ≤ c := Nat.le_mul_of_pos_right _ hs1
  have hss : s * s ≤ c := by
    rw [hc, mul_assoc]
    exact Nat.le_mul_of_pos_left (s * s) (by norm_num)
  have hcs : s ≤ c := le_trans (Nat.le_mul_of_pos_left s (by norm_num)) w890153
  have w173639 : (w729349 + c₂ + 9) * w729349 ≤ c := le_trans (Nat.mul_le_mul (by omega) (by omega)) hss
  have w619423 : ∀ a : ℕ, a ≤ s → a * 1000000 ≤ c := fun a ha =>
    le_trans (Nat.mul_le_mul_right _ ha) (by rw [mul_comm]; exact w890153)
  have w529567 : ∀ a : ℕ, a ≤ s → 1000 * a ≤ c := fun a ha =>
    le_trans (by rw [mul_comm]; exact Nat.mul_le_mul_left a (by norm_num : 1000 ≤ 1000000)) (w619423 a ha)
  have hle : ∀ a : ℕ, a ≤ s → a ≤ c := fun a ha => le_trans ha hcs
  have hc0 : c ≠ 0 := Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (by omega : 0 < s) hcs)
  have w423507 : 0 < Θ := by linarith
  have w650868 : 1 ≤ Θ := by linarith
  have w857782 : 1 ≤ sc.T := by linarith [sc.w487912]
  have w404670 : 0 < sc.T := by linarith
  have w462571 : ∀ a : ℕ, a ≤ c → Θ ^ a ≤ sc.T := fun a ha => (pow_le_pow_right₀ w650868 ha).trans w671688
  have w432456 : ∀ a : ℕ, 1000 * a ≤ c → Θ ^ a ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro a ha
    calc Θ ^ a = Θ ^ ((a : ℕ) : ℝ) := (Real.rpow_natCast Θ a).symm
      _ ≤ Θ ^ ((c : ℝ) * (1 / 1000)) := by
          refine Real.rpow_le_rpow_of_exponent_le w650868 ?_
          have : (1000 * a : ℕ) ≤ (c : ℕ) := ha
          have h' : ((1000 * a : ℕ) : ℝ) ≤ c := by exact_mod_cast this
          push_cast at h'
          linarith
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := w731984 w423507.le w671688 (by norm_num)
  have w134156 : Θ ≤ Θ ^ 3 := le_self_pow₀ w650868 (by norm_num)
  have w327485 : 100 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hΘ w423507.le
  have w155282 : 5 * Θ + 4 ≤ Θ ^ 2 := by rw [sq]; linarith
  have w195375 : 1 ≤ g.β := by
    have h1 : 1 ≤ sc.T ^ c := one_le_pow₀ w857782
    exact h1.trans w040182.2.2.1
  have w320978 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le w195375 w857782
  have w417284 : 1 ≤ sc.G := by linarith [sc.w487912, sc.w935568]
  have w132304 : ∀ a : ℕ, a ≤ c → sc.G ^ a ≤ sc.ω.Λ := fun a ha => (pow_le_pow_right₀ w417284 ha).trans w528228
  have w548478 : ∀ a : ℕ, a ≤ c → (g.β * sc.T) ^ a ≤ sc.G := fun a ha => (pow_le_pow_right₀ w320978 ha).trans hG
  have w670618 : m ≤ r := by omega
  have hrR : (r : ℝ) = m + k := by exact_mod_cast w062960.symm
  obtain ⟨q, q', N₁, R, iq, w043916, iN, J, w667423, hN₁, w025253, w402867, hlq, w329685, w212592, hR1, w043364⟩ :=
    hmo c (hle _ (by omega)) w sc g (w883580.w111917.mono (by omega) hR) w040182 hG w889606 w528228 he Θ r m k hm1 w062960 hrn w156941 hΘ w671688 w981415 hβ
      hη ϖ i₀ ⌈C * Real.log Θ / g.η⌉₊ hi₀ w339800 hϖ f hf hft
  haveI := iq
  haveI := w043916
  haveI := iN
  have w480655 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have w492324 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have w128625 : (1 : ℝ) ≤ N₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N₁)
  have w734427 : (1 : ℝ) ≤ Θ ^ (((w729349 + 1 : ℕ) : ℝ) * Θ) := Real.one_le_rpow w650868 (by positivity)
  have w357314 : (N₁ : ℝ) ≤ q' := le_trans (le_mul_of_one_le_right (by positivity) w734427) w025253
  have w379250 : (q' : ℝ) ≤ q := by
    refine le_trans ?_ w402867
    have h3 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    have w957931 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ w857782
    have hr1 : (1 : ℝ) ≤ r + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    have h1 : (1 : ℝ) ≤ 3 ^ r * (r + 1) * sc.T ^ 10 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h3 hr1) w957931
    calc (q' : ℝ) = q' * 1 := by ring
      _ ≤ q' * (3 ^ r * (r + 1) * sc.T ^ 10) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = q' * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
  have w563214 : 0 ≤ Real.log q := Real.log_nonneg w480655
  have w226118 : Real.log q' ≤ Real.log q := Real.log_le_log (by linarith) w379250
  have w160814 : Real.log N₁ ≤ Real.log q := Real.log_le_log (by linarith) (w357314.trans w379250)
  set Z : ℝ := ((w729349 + c₂ + 6 : ℕ) : ℝ) * Θ ^ 3 with w512847
  have w852462 : 0 ≤ Θ ^ 3 := (pow_pos w423507 3).le
  have w934531 : Θ ^ 3 ≤ Z :=
    le_mul_of_one_le_left w852462 (by exact_mod_cast (by omega : 1 ≤ w729349 + c₂ + 6))
  have w179725 : Z ≤ Θ ^ (w729349 + c₂ + 9) := by
    rw [w512847, show w729349 + c₂ + 9 = (w729349 + c₂ + 6) + 3 by omega, pow_add]
    exact mul_le_mul_of_nonneg_right (w372148 (by linarith) _) w852462
  have w257104 : Real.log q ≤ Z := by
    refine hlq.trans ?_
    rw [w512847]
    refine mul_le_mul_of_nonneg_right ?_ w852462
    push_cast
    linarith
  have w610489 : 100 ≤ Z := by linarith
  have hZT : Z ^ 1000000 ≤ sc.T := by
    calc Z ^ 1000000 ≤ (Θ ^ (w729349 + c₂ + 9)) ^ 1000000 := pow_le_pow_left₀ (by linarith) w179725 _
      _ = Θ ^ ((w729349 + c₂ + 9) * 1000000) := (pow_mul _ _ _).symm
      _ ≤ sc.T := w462571 _ (w619423 _ (by omega))
  have w101434 : Real.log q ^ w729349 ≤ sc.T := by
    calc Real.log q ^ w729349 ≤ (Θ ^ (w729349 + c₂ + 9)) ^ w729349 := pow_le_pow_left₀ w563214 (w257104.trans w179725) _
      _ = Θ ^ ((w729349 + c₂ + 9) * w729349) := (pow_mul _ _ _).symm
      _ ≤ sc.T := w462571 _ w173639
  have w203211 : Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hP := pow_pos w423507 (w729349 + c₂ + 9)
    have h1 : Real.log q + Real.log q' ≤ Θ ^ (w729349 + c₂ + 10) := by
      calc Real.log q + Real.log q' ≤ 2 * Θ ^ (w729349 + c₂ + 9) := by linarith
        _ ≤ Θ ^ (w729349 + c₂ + 9) * Θ := by
          have := mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ)      ≤ Θ) hP.le
          linarith
        _ = Θ ^ (w729349 + c₂ + 10) := (pow_succ _ _).symm
    exact h1.trans (w432456 _ (w529567 _ (by omega)))
  have w883271 : (m : ℝ) + k + 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : (m : ℝ) + k + 4 ≤ Θ ^ 2 := by rw [← hrR]; linarith
    exact this.trans (w432456 2 (w529567 _ (by omega)))
  have w394628 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast w670618) w156941
  have w406685 : (5 * m : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (by linarith : (5 * m : ℝ) + 4 ≤ Θ ^ 2).trans (w432456 2 (w529567 _ (by omega)))
  have w611488 : Real.exp (i₀ * g.η) ≤ sc.T := by
    refine le_trans (Real.exp_le_exp.2 ?_) w040182.2.1
    have : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (by omega : i₀ ≤ g.K)
    exact mul_le_mul_of_nonneg_right this g.w890138.le
  have w603626 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.w890138.le)
  have w874779 : sc.T ^ 2 ≤ g.β := (pow_le_pow_right₀ w857782 (hle 2 (by omega))).trans w040182.2.2.1
  have w326949 : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right g.w751549.le w603626
  have w944431 : 100 * sc.T ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right sc.w487912 w404670.le
  have w070453 : sc.T ≤ (ϖ : ℝ) := by rw [hϖ]; linarith
  have w180845 : g.β * sc.T ≤ sc.G := (le_self_pow₀ w320978 hc0).trans hG
  have w516073 : g.β * Real.exp (i₀ * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left w611488 g.w751549.le
  have w482701 : (ϖ : ℝ) ≤ sc.G := by rw [hϖ]; linarith
  have w840424 : (R : ℝ) ≤ sc.G ^ 4 := w043364.trans (pow_le_pow_right₀ w417284 (by norm_num))
  have w544475 : (3 : ℝ) ^ m * (m + 1) * q' * sc.T ^ 10 ≤ q := by
    refine le_trans ?_ w402867
    have h3 : (3 : ℝ) ^ m ≤ 3 ^ r := pow_le_pow_right₀ (by norm_num) w670618
    have hm' : (m : ℝ) + 1 ≤ r + 1 := by
      have : (m : ℝ) ≤ r := by exact_mod_cast w670618
      linarith
    have hA : (3 : ℝ) ^ m * (m + 1) ≤ 3 ^ r * (r + 1) := mul_le_mul h3 hm' (by positivity) (by positivity)
    have hB : (0 : ℝ) ≤ q' * sc.T ^ 10 := mul_nonneg (by positivity) (pow_nonneg w404670.le _)
    calc (3 : ℝ) ^ m * (m + 1) * q' * sc.T ^ 10 = (3 ^ m * (m + 1)) * (q' * sc.T ^ 10) := by ring
      _ ≤ (3 ^ r * (r + 1)) * (q' * sc.T ^ 10) := mul_le_mul_of_nonneg_right hA hB
      _ = q' * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
  have w649543 := hq w sc g (w883580.w111917.mono (by omega) hR) (w883580.w481519.w451129 w040182 (hle _ (by omega)))
    (w548478 w729349 (hle _ (by omega))) w889606 (w132304 w729349 (hle _ (by omega))) he Θ r m k hm1 w062960 hrn w156941 hΘ (w462571 w729349 (hle _ (by omega))) w981415 hβ
    hη ϖ i₀ hi₀ w339800 hϖ f hf hft q q' N₁ R
    (le_trans (Real.rpow_le_rpow_of_exponent_le w650868 (by push_cast; rw [add_mul, one_mul]; linarith)) hN₁)
    (le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le w650868 (by push_cast; rw [add_mul, one_mul]; linarith))
      (by positivity)) w025253)
    w402867 w101434 w329685 w212592 hR1 w043364 J w667423
  have w880755 := w756497 w sc g (w883580.w111917.mono (by omega) hR) (w548478 w910577 (hle _ (by omega))) w889606 (w132304 w910577 (hle _ (by omega))) Θ r
    m k hm1 w062960 hrn w156941 hΘ (w462571 w910577 (hle _ (by omega))) w981415 hβ hη ϖ i₀ w339800 hϖ f hf hft R hR1 w840424 q q' w402867 w203211 w329685 J
  have w890316 := (w935643 w889606 w883271 (w920300.w322900.w035634 g f hf)
    (w920300.v359527.w500173.w334869 g f) J w544475 w203211 w329685 (w132304 100 (hle _ (by omega))) w070453 w482701 hR1 w840424).1
  have w634453 : Real.log N₁ ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans w160814 (le_trans (by linarith [Real.log_nonneg w492324]) w203211)
  have w248159 := w773652 w889606 g (by omega : m ≤ sc.n) w406685 i₀ ⌈C * Real.log Θ / g.η⌉₊ ⌈Real.log 2 / g.η⌉₊ w667423 w212592
    w634453
  have w801486 : 0 ≤ w648824.v670591 sc 6 := Real.rpow_nonneg w404670.le _
  have w088825 : w648824.v670591 sc 5 ≤ w648824.v670591 sc 6 := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w020527 : w648824.v670591 sc 6 ≤ Θ ^ (-((A : ℝ) + 10)) := by
    have h1 := w185282 (x := (1 / 3 : ℝ) ^ 6) w423507 w671688 (by norm_num)
    unfold w648824.v670591
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le w650868 ?_)
    have : ((729 * (A + 10) : ℕ) : ℝ) ≤ c := by exact_mod_cast le_trans (Nat.mul_le_mul_right _ (by norm_num : 729 ≤ 1000)) (w529567 (A + 10) (by omega))
    push_cast at this
    norm_num
    linarith
  have hu : 0 < Θ ^ (-(A : ℝ)) := Real.rpow_pos_of_pos w423507 _
  have w754179 : Θ ^ (-((A : ℝ) + 10)) ≤ Θ ^ (-(A : ℝ)) / 10000 := by
    rw [show -((A : ℝ) + 10) = -(A : ℝ) + (-10) by ring, Real.rpow_add w423507]
    have w747106 : Θ ^ (-10 : ℝ) ≤ 1 / 10000 := by
      rw [Real.rpow_neg w423507.le]
      have h2 : (10000 : ℝ) ≤ Θ ^ (10 : ℝ) := by
        have h3 : Θ ^ (2 : ℝ) ≤ Θ ^ (10 : ℝ) := Real.rpow_le_rpow_of_exponent_le w650868 (by norm_num)
        rw [Real.rpow_two, sq] at h3
        have h4 : (100 : ℝ) * 100 ≤ Θ * Θ := mul_le_mul hΘ hΘ (by norm_num) w423507.le
        linarith
      rw [one_div]
      exact inv_anti₀ (by norm_num) h2
    calc Θ ^ (-(A : ℝ)) * Θ ^ (-10 : ℝ) ≤ Θ ^ (-(A : ℝ)) * (1 / 10000) := mul_le_mul_of_nonneg_left w747106 hu.le
      _ = Θ ^ (-(A : ℝ)) / 10000 := by ring
  have h1 : Θ ^ (-((A + 1 : ℕ) : ℝ)) ≤ Θ ^ (-(A : ℝ)) / 100 := by
    rw [show -((A + 1 : ℕ) : ℝ) = -(A : ℝ) + (-1) by push_cast; ring, Real.rpow_add w423507, Real.rpow_neg_one]
    have w860464 : Θ⁻¹ ≤ 1 / 100 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) hΘ
    calc Θ ^ (-(A : ℝ)) * Θ⁻¹ ≤ Θ ^ (-(A : ℝ)) * (1 / 100) := mul_le_mul_of_nonneg_left w860464 hu.le
      _ = Θ ^ (-(A : ℝ)) / 100 := by ring
  have ho : 10 * w648824.v670591 sc 5 ≤ sc.T ^ (-(1 / 400 : ℝ)) := by
    have w112204 : (10 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := (by rw [pow_one]; linarith : (10 : ℝ) ≤ Θ ^ 1).trans (w432456 1 (w529567 _ (by omega)))
    unfold w648824.v670591
    calc 10 * sc.T ^ (-((1 / 3 : ℝ) ^ 5)) ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-((1 / 3 : ℝ) ^ 5)) :=
          mul_le_mul_of_nonneg_right w112204 (Real.rpow_nonneg w404670.le _)
      _ = sc.T ^ (1 / 1000 + -((1 / 3 : ℝ) ^ 5)) := (Real.rpow_add w404670 _ _).symm
      _ ≤ sc.T ^ (-(1 / 400 : ℝ)) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w939206 : 1 / sc.T ≤ 10 * w648824.v670591 sc 5 := by
    unfold w648824.v670591
    have w860464 : 1 / sc.T = sc.T ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
    rw [w860464]
    have h2 : sc.T ^ (-1 : ℝ) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    linarith [Real.rpow_nonneg w404670.le (-((1 / 3 : ℝ) ^ 5))]
  have w551961 : sc.τ ≠ 0 := sc.w282656.ne'
  have w737205 : sc.T / sc.τ ≤ g.β * sc.T := by
    have w860464 : sc.T / sc.τ ≤ sc.T / g.β⁻¹ :=
      div_le_div_of_nonneg_left w404670.le (inv_pos.2 g.w751549) hR.1.2
    rw [div_inv_eq_mul] at w860464
    linarith
  have w311143 : g.β * sc.T ≤ Real.exp Θ := by
    rw [← Real.exp_log (by linarith : 0 < g.β * sc.T)]
    exact Real.exp_le_exp.2 hβ
  have w785229 : Real.exp Θ ≤ Θ ^ (((w729349 + 1 : ℕ) : ℝ) * Θ) := by
    rw [Real.rpow_def_of_pos w423507]
    apply Real.exp_le_exp.2
    have hl : 1 ≤ Real.log Θ := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have hc1 : (1 : ℝ) ≤ ((w729349 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ w729349 + 1)
    have hP : 1 ≤ Real.log Θ * ((w729349 + 1 : ℕ) : ℝ) := one_le_mul_of_one_le_of_one_le hl hc1
    calc Θ = 1 * Θ := by ring
      _ ≤ (Real.log Θ * ((w729349 + 1 : ℕ) : ℝ)) * Θ := mul_le_mul_of_nonneg_right hP w423507.le
      _ = Real.log Θ * (((w729349 + 1 : ℕ) : ℝ) * Θ) := by ring
  have w854262 : (N₁ : ℝ) ≤ sc.τ / sc.T * q' := by
    have w951511 : 0 ≤ sc.τ / sc.T := div_nonneg sc.w282656.le w404670.le
    calc (N₁ : ℝ) = sc.τ / sc.T * (N₁ * (sc.T / sc.τ)) := by field_simp
      _ ≤ sc.τ / sc.T * (N₁ * Θ ^ (((w729349 + 1 : ℕ) : ℝ) * Θ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (w737205.trans (w311143.trans w785229)) (by positivity)) w951511
      _ ≤ sc.τ / sc.T * q' := mul_le_mul_of_nonneg_left w025253 w951511
  have w273442 : 10 * sc.Y ^ sc.n ≤ sc.τ / sc.T * N₁ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ w404670]
    linarith
  have w478185 : ((((5 * r - k : ℕ) : ℝ≥0)) : ℝ) ≤ Z := by
    rw [NNReal.coe_natCast]
    have w860464 : ((5 * r - k : ℕ) : ℝ) ≤ 5 * r := by
      have : (5 * r - k : ℕ) ≤ 5 * r := Nat.sub_le _ _
      exact_mod_cast this
    have w635376 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ w650868 (by norm_num)
    linarith
  have w753256 : (Fintype.card (Unit × Fin (m + 1)) : ℝ) ≤ Z := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    have w635376 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ w650868 (by norm_num)
    linarith
  refine ⟨q', N₁, w043916, iN, w002081 m k J q' ϖ R, w889322.smul (5 * m : ℝ≥0) (w889322.v361912 fun α => (w667423 α).tow223076.tow889322),
    sc.τ / sc.T, Θ ^ (-((A + 1 : ℕ) : ℝ)), 20 * w648824.v670591 sc 6, 10 * w648824.v670591 sc 5, Z, ?_⟩
  have w020072 : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ := w132304 (10000 + 20 * ce) (hle _ w969436)
  refine ⟨w610489, hZT, w981415.trans (w134156.trans w934531), w020072, div_pos sc.w282656 w404670, div_le_self sc.w282656.le w857782,
    w273442, w160814.trans w257104, w854262, w226118.trans w257104, w478185, w753256, w649543, ?_, ?_, ?_, w880755, ?_, ?_, ?_⟩
  · exact ho
  · exact v477383.w975957 w890316 (pow_le_pow_right₀ w417284 (by norm_num)) (pow_le_pow_right₀ w417284 (by norm_num)) le_rfl
  · exact v477383.w975957 w248159.2 (pow_le_pow_right₀ w417284 (by norm_num)) (pow_le_pow_right₀ w417284 (by norm_num)) w939206
  · exact w526443 w248159.1 (by linarith)
  · linarith
  · linarith

end w920300.v359527.w664613
