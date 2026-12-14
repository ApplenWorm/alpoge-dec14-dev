module

public import P.M23050
public import P.M74013
public import P.M70123
public import P.M67556
public import P.M15472
public import P.M84415
public import P.M32095
public import P.M19271
public import P.M81768
public import P.M38826
public import P.M10674

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216.w523470.w405892.w406946

open w883580 w357961 w357961.w080701 w357961.w080701.w063112 w903466 v767560

theorem w486751 {w : w883580.w178017} {Γ Δ : Type} {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') (hZ' : Loc Z')
    {y : w.A.M.F} (hy : y.v463997 = 0) (hfix : v050344 Z y) : w530770 y (w851296 w.A.tow058570 Z') = 0 := by
  have w595136 : w521195 (0 : w.A.M.F) := fun p _ => by simp
  have h' := (w986775 h (w518011 hy) w595136 (by rw [w360789]; exact w518011 hy) hfix (w140289 Z).1.zero
    (w140289 Z').1.zero (w866599 (W := w.A.tow058570) hZ')).2.1
  rw [w360789, w305512, w087532, w468558, add_zero] at h'
  exact h'

theorem w693505 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (t : ℝ≥0) : w849085 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB m μ) bot_le
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti m μ) bot_le
  · funext μ; simp [hz m hm']

theorem w236393 {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hb : w849085 n b) : w849085 n (a + b) := by
  obtain ⟨am, ⟨A, hA⟩, w141433, az⟩ := ha
  obtain ⟨w221899, ⟨B, hB⟩, w925231, w007793⟩ := hb
  refine ⟨fun m => (am m).add (w221899 m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (w141433 m μ) (w925231 m μ), fun m hm => ?_⟩
  simp [az m hm, w007793 m hm]

theorem w651821 {w779923 : w566519} {a : ℕ → ℝ → ℝ≥0} (h : w779923.w616240 a) (t : ℝ≥0) : w779923.w616240 (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [h.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [h.2 m μ hμ, mul_zero]

theorem w593880 {w779923 : w566519} {a b : ℕ → ℝ → ℝ≥0} (ha : w779923.w616240 a) (hb : w779923.w616240 b) :
    w779923.w616240 (a + b) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.add_apply]; rw [ha.1 m i hi μ hμ μ' hμ', hb.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.add_apply]; rw [ha.2 m μ hμ, hb.2 m μ hμ, add_zero]

theorem w266811 {a b : ℕ → ℝ → ℝ≥0} (h : ∀ j μ, a j μ ≤ b j μ) (j : ℕ) (μ : ℝ) :
    ((1 / 2 : ℝ≥0) • (a + b)) j μ ≤ b j μ := by
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  have h1 := h j μ
  have e : (1 / 2 : ℝ≥0) * (b j μ + b j μ) = b j μ := by rw [← two_mul, ← mul_assoc]; norm_num
  calc (1 / 2 : ℝ≥0) * (a j μ + b j μ) ≤ (1 / 2 : ℝ≥0) * (b j μ + b j μ) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 le_rfl) bot_le
    _ = b j μ := e

theorem w949474 {T x : ℝ} (hT : 1 ≤ T)
    (w654594 : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ))
    (hlo : Real.exp (T ^ (1 / 2000 : ℝ)) ≤ x) (hhi : x ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21) :
    T ^ (1 / 2000 : ℝ) ≤ Real.log x ∧ Real.log x ≤ T ^ (1 / 1000 : ℝ) := by
  have hE : 0 < Real.exp (T ^ (1 / 2000 : ℝ)) := Real.exp_pos _
  have w404670 : 0 < T := by linarith
  constructor
  · calc T ^ (1 / 2000 : ℝ) = Real.log (Real.exp (T ^ (1 / 2000 : ℝ))) := (Real.log_exp _).symm
      _ ≤ Real.log x := Real.log_le_log hE hlo
  · calc Real.log x ≤ Real.log (Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21) := Real.log_le_log (hE.trans_le hlo) hhi
      _ = T ^ (1 / 2000 : ℝ) + 21 * Real.log T := by
        rw [Real.log_mul hE.ne' (by positivity), Real.log_exp, Real.log_pow]; push_cast; ring
      _ ≤ _ := w654594

theorem w093916 {T : ℝ} (hT : 4 ≤ T)
    (w654594 : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) {q : ℕ} (hq : 0 < q)
    (w679150 : Real.log q ≤ T ^ (1 / 2000 : ℝ)) :
    ∃ Q Q₂ : ℕ, 0 < Q ∧ 0 < Q₂ ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ (Q : ℝ) * T ^ 10 ≤ Q₂ ∧
      (T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧ Real.log Q ≤ T ^ (1 / 1000 : ℝ)) ∧
      (T ^ (1 / 2000 : ℝ) ≤ Real.log Q₂ ∧ Real.log Q₂ ≤ T ^ (1 / 1000 : ℝ)) := by
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w400209 : 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) := Real.one_le_exp (by positivity)
  have w957931 : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ w857782
  have w460386 : 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 := one_le_mul_of_one_le_of_one_le w400209 w957931
  have w880555 : (q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) := by
    have w190203 : (0 : ℝ) < q := by exact_mod_cast hq
    calc (q : ℝ) = Real.exp (Real.log q) := (Real.exp_log w190203).symm
      _ ≤ _ := Real.exp_le_exp.mpr w679150
  have h2 : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 + 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 := by
    have h4 : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * 4 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * T :=
      mul_le_mul_of_nonneg_left hT (by positivity)
    calc Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 + 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * 4 / 2 := by linarith
      _ ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * T / 2 := by linarith
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 := by ring
  obtain ⟨Q, w109546, w328297⟩ : ∃ Q : ℕ, (Q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 ∧
      Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 ≤ Q :=
    ⟨⌊Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2⌋₊, Nat.floor_le (by positivity), by
      have h1 := Nat.lt_floor_add_one (Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2)
      linarith⟩
  obtain ⟨Q₂, w900818, w941211⟩ : ∃ Q₂ : ℕ, (Q : ℝ) * T ^ 10 ≤ Q₂ ∧ (Q₂ : ℝ) < Q * T ^ 10 + 1 :=
    ⟨⌈(Q : ℝ) * T ^ 10⌉₊, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have hC : 4 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by
    have h := mul_le_mul (mul_le_mul w460386 w957931 zero_le_one (by positivity)) hT (by norm_num) (by positivity)
    calc (4 : ℝ) = 1 * 1 * 4 := by norm_num
      _ ≤ _ := h
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by ring
  have hA : (Q : ℝ) * T ^ 10 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 / 2 := by
    calc (Q : ℝ) * T ^ 10 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 * T ^ 10 :=
          mul_le_mul_of_nonneg_right w109546 (by positivity)
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 / 2 := by ring
  have w089491 : Real.exp (T ^ (1 / 2000 : ℝ)) ≤ Q := (le_mul_of_one_le_right (by positivity) w957931).trans w328297
  have w038899 : (Q : ℝ) ≤ Q * T ^ 10 := le_mul_of_one_le_right (by positivity) w957931
  have w307765 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) w089491
  have w206190 : T ^ 11 ≤ T ^ 21 := pow_le_pow_right₀ w857782 (by norm_num)
  have hEpos : 0 < Real.exp (T ^ (1 / 2000 : ℝ)) := Real.exp_pos _
  have w884515 : (Q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by
    have : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 :=
      mul_le_mul_of_nonneg_left w206190 hEpos.le
    have : 0 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 := by positivity
    linarith
  refine ⟨Q, Q₂, by exact_mod_cast w307765, by exact_mod_cast (lt_of_lt_of_le w307765 (w038899.trans w900818)), ?_, w900818,
    w949474 w857782 w654594 w089491 w884515, w949474 w857782 w654594 (w089491.trans (w038899.trans w900818)) (by linarith)⟩
  exact (mul_le_mul_of_nonneg_right w880555 (by positivity)).trans w328297

theorem w710957 {sc : w816080} (hT : w648824.w841544 sc) {N : ℝ} (w595136 : 0 ≤ N) (hN : N ≤ 2 * sc.T ^ (1 / 1000 : ℝ)) :
    1 / sc.T + w648824.v670591 sc 2 ^ 2 / 50 + w648824.v670591 sc 2 + N * (4 * w648824.v670591 sc 2 + sc.T ^ (-(1 / 20 : ℝ)) + 1 / sc.T) ≤
      w648824.v670591 sc 3 := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w441559 : w648824.v670591 sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by unfold w648824.v670591; norm_num
  have w166399 : w648824.v670591 sc 3 = sc.T ^ (-(1 / 27 : ℝ)) := by unfold w648824.v670591; norm_num
  set b := sc.T ^ (-(1 / 20 : ℝ)) with hb
  set s := sc.T ^ (1 / 1000 : ℝ) with hs
  have w055743 : 0 ≤ b := Real.rpow_nonneg w404670.le _
  have hs1 : 1 ≤ s := Real.one_le_rpow w857782 (by norm_num)
  have w492390 : w648824.v670591 sc 2 ≤ b := by rw [w441559]; exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w904120 : 0 ≤ w648824.v670591 sc 2 := by rw [w441559]; exact Real.rpow_nonneg w404670.le _
  have w343648 : w648824.v670591 sc 2 ≤ 1 := by rw [w441559]; exact Real.rpow_le_one_of_one_le_of_nonpos w857782 (by norm_num)
  have w789912 : 1 / sc.T ≤ b := by
    rw [hb, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have hsq : w648824.v670591 sc 2 ^ 2 / 50 ≤ b := by nlinarith
  have w718680 : s * b = sc.T ^ (-(49 / 1000 : ℝ)) := by rw [hs, hb, ← Real.rpow_add w404670]; norm_num
  have h12 : (20 : ℝ) ≤ sc.T ^ (323 / 27000 : ℝ) := by
    have e1 : (10 : ℝ) ^ (50 : ℝ) = ((10 : ℝ) ^ (5000 : ℝ)) ^ (1 / 100 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    have e2 : (10 : ℝ) ^ (5000 : ℝ) = (10 : ℝ) ^ (5000 : ℕ) := by exact_mod_cast Real.rpow_natCast (10 : ℝ) 5000
    have w694113 : (10 : ℝ) ^ (50 : ℝ) = (10 : ℝ) ^ (50 : ℕ) := by exact_mod_cast Real.rpow_natCast (10 : ℝ) 50
    have h1 : (10 : ℝ) ^ (50 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
      rw [e1, e2]; exact Real.rpow_le_rpow (by positivity) hT.1 (by norm_num)
    have h2 : sc.T ^ (1 / 100 : ℝ) ≤ sc.T ^ (323 / 27000 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    have h3 : (20 : ℝ) ≤ (10 : ℝ) ^ (50 : ℝ) := by rw [w694113]; norm_num
    linarith
  have hsplit : sc.T ^ (-(1 / 27 : ℝ)) = sc.T ^ (-(49 / 1000 : ℝ)) * sc.T ^ (323 / 27000 : ℝ) := by
    rw [← Real.rpow_add w404670]; norm_num
  have w532320 : 0 ≤ sc.T ^ (-(49 / 1000 : ℝ)) := Real.rpow_nonneg w404670.le _
  have hfin : 20 * (s * b) ≤ w648824.v670591 sc 3 := by
    rw [w718680, w166399, hsplit]; nlinarith
  have w660186 : 4 * w648824.v670591 sc 2 + b + 1 / sc.T ≤ 6 * b := by linarith
  have w285842 : N * (4 * w648824.v670591 sc 2 + b + 1 / sc.T) ≤ 2 * s * (6 * b) :=
    mul_le_mul hN w660186 (by positivity) (by positivity)
  have w225104 : b ≤ s * b := le_mul_of_one_le_left w055743 hs1
  nlinarith

end w920300.v193216.w523470.w405892.w406946

namespace w920300.v193216.w523470.w405892

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {sc : w816080} {w779923 : w566519} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem w278083 (H : v232698 w sc w779923 q q' p g g' top lam)
    {ζ₁ : w551197 w sc q (p + (1 - lam) • g')} {ζ₂ : w551197 w sc q' g} {ζ : w551197 w sc q (p + (1 - lam) • g)}
    (hζ₁ : w648824.w464626 ζ₁) (hζ₂ : w648824.w464626 ζ₂) (hζ : w648824.w464626 ζ)
    {Z : w131897 → ZMod q} {X' : w131897 → ZMod q'} (w437781 : w369767 fun o => (Z o, X' o)) :
    w225675 (ζ.Y Z) ^ 2 - w648824.v670591 sc 3 ≤ w530770 ((ζ₁.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ (1 - lam) • ζ₂.Y X') ⊞₂ lam • w851296 w.A.tow058570 X') (ζ.Y Z) := by
  classical
  have hT := H.w350050
  have w749152 : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) hT.1
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w216720 : (4 : ℝ) ≤ sc.T := by linarith
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w480655 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨Q, Q₂, w307765, w201064, w071167, w829011, ⟨w328297, w109546⟩, ⟨w900818, w941211⟩⟩ :=
    w406946.w093916 w216720 H.w654594 w480655 H.w147868
  haveI : NeZero Q := ⟨w307765.ne'⟩
  haveI : NeZero Q₂ := ⟨w201064.ne'⟩
  obtain ⟨⟨w890194, w637320⟩, ⟨w289867, w119817⟩, ⟨w046715, w417601⟩, -, -⟩ := w672746 H
  have w512847 : w369767 Z := w369767.v206528 (E' := X') w437781
  have hX' : w369767 X' := w369767.snd (E := Z) w437781
  have hI : Indep Z X' := w369767.v255836 w437781
  have sp := H.w321324.1
  have sg := H.w321324.2.1
  have stop := H.w321324.2.2.2
  have w504903 := H.tiles.1
  have tg := H.tiles.2.1
  have w102217 := H.tiles.2.2.2
  have w982200 := w406946.w693505 sg (1 - lam)
  have w503777 := w406946.w651821 tg (1 - lam)
  have w537118 := w406946.w236393 sp w982200
  have ta := w406946.w593880 w504903 w503777
  have hcg : ∀ j μ, ((1 - lam) • g) j μ ≤ (1 - lam) * g' j μ := fun j μ => by
    simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (H.w131021 j μ) bot_le
  have hat : ∀ j μ, (p + (1 - lam) • g) j μ ≤ top j μ := fun j μ => by
    rw [Pi.add_apply]
    exact le_trans (add_le_add le_rfl (hcg j μ)) (H.le_top j μ)
  have hpa : ∀ j μ, p j μ ≤ (p + (1 - lam) • g) j μ := fun j μ => by rw [Pi.add_apply]; exact le_self_add
  have hca : ∀ j μ, ((1 - lam) • g) j μ ≤ (p + (1 - lam) • g) j μ := fun j μ => by
    rw [Pi.add_apply]; exact le_add_self
  have w167635 : ∀ j μ, p j μ ≤ top j μ := fun j μ => (hpa j μ).trans (hat j μ)
  have hct : ∀ j μ, ((1 - lam) • g) j μ ≤ top j μ := fun j μ => (hca j μ).trans (hat j μ)
  have w609525 := w406946.w693505 (w406946.w236393 sp w537118) (1 / 2)
  have w165933 := w406946.w651821 (w406946.w593880 w504903 ta) (1 / 2)
  have hm1 : ∀ j μ, ((1 / 2 : ℝ≥0) • (p + (p + (1 - lam) • g))) j μ ≤ top j μ := fun j μ =>
    (w406946.w266811 hpa j μ).trans (hat j μ)
  obtain ⟨w275744⟩ := (H.w746093 p sp w504903 w167635).1 Q w328297 w109546
  obtain ⟨w305768⟩ := (H.w746093 p sp w504903 w167635).1 Q₂ w900818 w941211
  obtain ⟨w173335⟩ := (H.w746093 _ w537118 ta hat).1 Q w328297 w109546
  obtain ⟨w632181⟩ := (H.w746093 top stop w102217 fun _ _ => le_rfl).1 Q w328297 w109546
  obtain ⟨w306265⟩ := (H.w746093 _ w609525 w165933 hm1).1 Q w328297 w109546
  obtain ⟨w730114, w105318⟩ := (H.w746093 _ w609525 w165933 hm1).2.1
  have hsupp : ∀ b : ℕ → ℝ → ℝ≥0, (∀ j μ, b j μ ≤ top j μ) → ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < sc.lo :=
    fun b hb m μ h => w632181.supp m μ fun h0 => h (le_antisymm ((hb m μ).trans h0.le) zero_le)
  have w313712 : ∀ b : ℕ → ℝ → ℝ≥0, (∀ j μ, b j μ ≤ top j μ) → ∀ m μ, b m μ ≤ 1 :=
    fun b hb m μ => (hb m μ).trans (w632181.le_one m μ)
  have w081924 : w081091 sc.n (p + (1 - lam) • g) (p + (1 - lam) • g) =
      w081091 sc.n p (p + (1 - lam) • g) + w081091 sc.n ((1 - lam) • g) (p + (1 - lam) • g) :=
    w648824.w979314.w785497 sc.n p ((1 - lam) • g) (p + (1 - lam) • g)
      (w648824.w979314.w395155 sp.1 w537118.1 (w313712 p w167635) (w313712 _ hat) (hsupp p w167635))
      (w648824.w979314.w395155 w982200.1 w537118.1 (w313712 _ hct) (w313712 _ hat) (hsupp _ hct))
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := sc.ω.w654244
    rw [h] at h1
    simp at h1
  have hw := sc.w694196 P hP
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.w899016 P hP
  have w722820 : (1 : ℝ) ≤ sc.Y := by linarith [hw.2]
  have w156420 : w081091 sc.n (p + (1 - lam) • g) (p + (1 - lam) • g) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (w957713 w537118.1 (w313712 _ hat) w722820 fun m μ h => by
      obtain ⟨h1, h2⟩ := hsupp _ hat m μ h
      exact ⟨h1, h2.trans_le (hw.1.trans hw.2)⟩).trans hT.2.1
  have hn := abs_le.mp (hζ.w803044 Z w512847)
  have w595136 := w603083 (ζ.Y Z)
  have hs1 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow w857782 (by norm_num)
  have w836543 : 1 / sc.T ≤ 1 := (div_le_one w404670).2 w857782
  have w729679 : w225675 (ζ.Y Z) ≤ 2 * sc.T ^ (1 / 1000 : ℝ) := by nlinarith [hn.2, w156420, w836543, hs1, w595136]
  have hq : (q' : ℝ) * sc.T ^ 4 ≤ q :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 (by norm_num)) (by positivity)).trans H.qq
  have w985840 : (q' : ℝ) ≤ q := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ w857782)).trans hq
  have w772288 : (q : ℝ) ≤ Q := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ w857782)).trans w071167
  have w492324 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have hshift := w648824.w293269 (a := p) (θ := lam) H.w614672 H.w084376 w071167 w109546 hT w275744 w829011 w941211 w305768 w637320
    (β := X') hX'.1 hX'
    (by
      rw [hX'.H, ZMod.card]
      exact (Real.log_le_log w492324 (w985840.trans w772288)).trans w109546)
    w512847 hI (fun d : ZMod q' => -((d.val : ℕ) : ℤ)) (fun d => by
      have w573381 : ((d.val : ℕ) : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt d).le
      have habs : |((-((d.val : ℕ) : ℤ) : ℤ) : ℝ)| = ((d.val : ℕ) : ℝ) := by
        push_cast; rw [abs_neg]; exact abs_of_nonneg (by positivity)
      rw [habs]
      calc ((d.val : ℕ) : ℝ) * sc.T ^ 4 ≤ (q' : ℝ) * sc.T ^ 4 :=
            mul_le_mul_of_nonneg_right w573381 (by positivity)
        _ ≤ (q : ℝ) := hq)
  have w800729 : v156606 Z ((fun d : ZMod q' => -((d.val : ℕ) : ℤ)) ∘ X') = fun o => Z o - ((X' o).val : ZMod q) := by
    funext o; simp [v156606, sub_eq_add_neg]
  rw [w800729] at hshift
  have h1 := w648824.w703840 w071167 w109546 hT w275744 w173335 w306265 w105318 w637320 hζ w512847
  have hsum := w401271 H hζ₁ hζ₂ w637320 w119817 w417601 w437781
  have hF0 : w530770 (ζ.Y Z) (w851296 w.A.tow058570 X') = 0 :=
    w406946.w486751 hI hX'.1 (ζ.mean Z w512847) (ζ.fix Z w512847)
  have w036682 : w081091 sc.n ((1 - lam) • g) (p + (1 - lam) • g) - w648824.v670591 sc 2 ≤
      w530770 (w289867.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ w046715.Y X') (ζ.Y Z) :=
    w723582 H w119817 w417601 w537118 ta hat hζ w437781
  set l := ζ.Y Z with hl
  set F := w851296 w.A.tow058570 X' with hF
  set w249891 : w131897 → ZMod q := fun o => Z o - ((X' o).val : ZMod q) with w082042
  set e := w890194.Y w249891 ⊞₂ lam • F with he
  set e' := w890194.Y Z ⊞₂ lam • F with w681963
  set f := w289867.Y w249891 ⊞₂ w046715.Y X' with hf
  set w472213 := (ζ₁.Y w249891 ⊞₂ (1 - lam) • ζ₂.Y X') ⊞₂ lam • F with hQp
  have L1 := (abs_le.mp ((w357961.w903466.w366186 l w472213 (e ⊞₂ f)).trans
    (mul_le_mul_of_nonneg_left hsum w595136))).1
  have L2 := w357961.w903466.w828581 l e f
  have w556393 := (abs_le.mp ((w357961.w903466.w366186 l e e').trans (mul_le_mul_of_nonneg_left hshift w595136))).1
  have w129794 := w357961.w903466.w828581 l (w890194.Y Z) (lam • F)
  have w311857 : w530770 l (lam • F) = 0 := by rw [w357961.w903466.w659468, hF0, mul_zero]
  have w939296 : w530770 l f = w530770 f l := w357961.w903466.w044525 l f
  have w438664 : w530770 l (w890194.Y Z) = w530770 (w890194.Y Z) l := w357961.w903466.w044525 _ _
  have w973823 := (abs_le.mp h1).1
  have hnum := w406946.w710957 hT w595136 w729679
  have hpos : 0 ≤ w225675 l * (sc.T ^ (-(1 / 20 : ℝ)) + 1 / sc.T) := by positivity
  have w354342 : w225675 l * (4 * w648824.v670591 sc 2 + sc.T ^ (-(1 / 20 : ℝ)) + 1 / sc.T) =
      w225675 l * (3 * w648824.v670591 sc 2) + w225675 l * w648824.v670591 sc 2 + w225675 l * (sc.T ^ (-(1 / 20 : ℝ)) + 1 / sc.T) := by ring
  rw [w357961.w903466.w044525]
  have w812278 : -(w225675 l * (3 * w648824.v670591 sc 2)) ≤ w530770 l w472213 - w530770 l (e ⊞₂ f) := L1
  have w070452 : w530770 l e + w530770 l f ≤ w530770 l (e ⊞₂ f) := L2
  have A1 : w530770 l e + w530770 l f - w225675 l * (3 * w648824.v670591 sc 2) ≤ w530770 l w472213 := by linarith [w812278, w070452]
  have A2 : w530770 l (w890194.Y Z) - w225675 l * w648824.v670591 sc 2 ≤ w530770 l e := by linarith [w556393, w129794, w311857]
  have w800264 : w081091 sc.n p (p + (1 - lam) • g) - w648824.v670591 sc 2 ^ 2 / 100 ≤ w530770 l (w890194.Y Z) := by linarith [w438664, w973823]
  have w029086 : w081091 sc.n ((1 - lam) • g) (p + (1 - lam) • g) - w648824.v670591 sc 2 ≤ w530770 l f := by linarith [w939296, w036682]
  have w771673 : w225675 l ^ 2 ≤ w081091 sc.n (p + (1 - lam) • g) (p + (1 - lam) • g) + 1 / sc.T := by linarith [hn.1]
  have he0 : 0 ≤ w648824.v670591 sc 2 ^ 2 := sq_nonneg _
  linarith [A1, A2, w800264, w029086, w771673, w081924, hnum, hpos, w354342]

end w920300.v193216.w523470.w405892
