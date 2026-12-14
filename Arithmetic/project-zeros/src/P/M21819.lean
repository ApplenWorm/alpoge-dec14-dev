module
public import P.M23050
public import P.M84415
public import P.M64267
public import P.M54249
public import P.M62551
public import P.M89781
public import P.M19347

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216.w523470.w405892.w407260

open w883580 w357961 w357961.w080701 w903466

variable {w : w883580.w178017} {sc : w816080}

theorem w802745 {Γ Δ : Type} {X : w131897 → Γ} {V : w131897 → Δ} (w090455 : Indep X V) {x x' y y' : w.A.M.F}
    (hx : v050344 X x) (hx0 : x.v463997 = 0) (hx' : v050344 X x') (w961844 : x'.v463997 = 0) (hy : v050344 V y) (hy' : v050344 V y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  have hF : w380137 (fun _ : Unit => X) := by
    refine ⟨fun _ => w090455.1, fun c => ?_⟩
    simp only [Finset.univ_unique, Finset.prod_singleton]
    congr 1
    funext ω
    exact propext ⟨fun h => h _, fun h u => by cases u; exact h⟩
  have hI : Indep (fun ω (_ : Unit) => X ω) V :=
    w090455.mono (fun ω ω' e => by simp [e]) (w063112.w656511 V)
  obtain ⟨-, hd, -, -⟩ := w890687 (W := w.A.tow058570) hF hI (fun _ => w471628 w.A X)
    (fun _ z hz => ⟨w518011 hz.2, hz.1⟩) (x := fun _ => x) (x' := fun _ => x')
    (fun _ => ⟨hx, hx0⟩) (fun _ => ⟨hx', w961844⟩) hy hy'
  simpa [w381257, w539883.w360789] using hd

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

theorem w853333 {n : ℕ} {p b : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}
    (h : ∀ j μ, b j μ ≠ 0 → p j μ = lam) : w081091 n p b = lam * w604244 n b := by
  unfold w081091 w604244
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  have w167635 : (p m μ : ℝ) * b m μ = lam * b m μ := by
    by_cases hb : b m μ = 0
    · simp [hb]
    · rw [h m μ hb]
  show (p m μ : ℝ) * (b m μ : ℝ) / μ = (lam : ℝ) * ((b m μ : ℝ) / μ)
  rw [w167635, mul_div_assoc]

theorem w776599 {q : ℕ} [NeZero q] (hT : w648824.w841544 sc)
    (w080981 : sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (w679150 : Real.log q ≤ sc.T ^ (1 / 2000 : ℝ)) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * sc.T ^ 10 ≤ Q ∧ sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by
  have w944431 : (2 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) hT.1
  have w404670 : 0 < sc.T := by linarith
  have w094685 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have w076856 : 0 < Real.exp (sc.T ^ (1 / 2000 : ℝ)) := Real.exp_pos _
  have w802460 : Real.exp (sc.T ^ (1 / 2000 : ℝ)) ≤ max ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ))) :=
    le_max_right _ _
  have w780477 : (q : ℝ) * sc.T ^ 10 ≤ max ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ))) :=
    le_max_left _ _
  have w260099 : Real.log (max ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ)))) ≤
      sc.T ^ (1 / 2000 : ℝ) + 10 * Real.log sc.T := by
    have w154330 : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
    rcases le_total ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ))) with h | h
    · rw [max_eq_right h, Real.log_exp]; linarith
    · rw [max_eq_left h, Real.log_mul (ne_of_gt (by linarith)) (pow_pos w404670 10).ne', Real.log_pow]
      push_cast; linarith
  generalize max ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ))) = M at w802460 w780477 w260099
  have w646646 : 0 < M := lt_of_lt_of_le w076856 w802460
  have w083861 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
  have w187120 : (⌈M⌉₊ : ℝ) < M + 1 := Nat.ceil_lt_add_one w646646.le
  have w307765 : 0 < (⌈M⌉₊ : ℝ) := lt_of_lt_of_le w646646 w083861
  refine ⟨⌈M⌉₊, by exact_mod_cast w307765, w780477.trans w083861, ?_, ?_⟩
  · calc sc.T ^ (1 / 2000 : ℝ) = Real.log (Real.exp (sc.T ^ (1 / 2000 : ℝ))) := (Real.log_exp _).symm
      _ ≤ Real.log (⌈M⌉₊ : ℝ) := Real.log_le_log w076856 (w802460.trans w083861)
  · have w400209 : 1 ≤ Real.exp (sc.T ^ (1 / 2000 : ℝ)) := Real.one_le_exp (Real.rpow_nonneg w404670.le _)
    have hM1 : 1 ≤ M := w400209.trans w802460
    have w203211 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) w944431
    have w154330 : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
    have w889174 : (⌈M⌉₊ : ℝ) ≤ 2 * M := by linarith
    calc Real.log (⌈M⌉₊ : ℝ) ≤ Real.log (2 * M) := Real.log_le_log w307765 w889174
      _ = Real.log 2 + Real.log M := Real.log_mul (by norm_num) w646646.ne'
      _ ≤ sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T := by linarith
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := w080981

theorem w956103 (hT : w648824.w841544 sc) :
    10 / sc.T + w648824.v670591 sc 2 ^ 2 / 25 ≤ sc.T ^ (1 / 100 : ℝ) * w648824.v670591 sc 2 := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h32 := w920300.w648824.w423526.w650363 hT
  have h12 : w648824.v670591 sc 1 ≤ w648824.v670591 sc 2 := by
    unfold w648824.v670591
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have he0 : 0 ≤ w648824.v670591 sc 2 := by unfold w648824.v670591; positivity
  have he1 : w648824.v670591 sc 2 ≤ 1 := by
    unfold w648824.v670591
    exact Real.rpow_le_one_of_one_le_of_nonpos w857782 (by norm_num)
  have hr : 1 ≤ sc.T ^ (1 / 100 : ℝ) := Real.one_le_rpow w857782 (by norm_num)
  have w754179 : 10 / sc.T ≤ w648824.v670591 sc 2 / 3 := by
    have : 10 / sc.T = (10 / 32) * (32 / sc.T) := by ring
    rw [this]
    nlinarith
  have hsq : w648824.v670591 sc 2 ^ 2 ≤ w648824.v670591 sc 2 := by nlinarith
  nlinarith

end w920300.v193216.w523470.w405892.w407260

namespace w920300.v193216.w523470.w405892

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {sc : w816080} {w779923 : w566519} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem w828357 (H : v232698 w sc w779923 q q' p g g' top lam)
    {w890194 : w551197 w sc q p} {w289867 : w551197 w sc q ((1 - lam) • g')} {w046715 : w551197 w sc q' ((1 - lam) • g)}
    {w846571 : w551197 w sc q' ((1 - lam) • g')} {w735937 : w551197 w sc q ((1 - lam) • g)}
    (w637320 : w648824.w464626 w890194) (w119817 : w648824.w464626 w289867) (w417601 : w648824.w464626 w046715) (w155733 : w648824.w464626 w846571) (w031326 : w648824.w464626 w735937)
    {Z : w131897 → ZMod q} {X' : w131897 → ZMod q'} (w437781 : w369767 fun o => (Z o, X' o)) :
    dist (w890194.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ lam • w851296 w.A.tow058570 X') (w289867.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ w046715.Y X') ^ 2 ≤
      dist (w890194.Y Z ⊞₂ lam • w851296 w.A.tow058570 X') (w846571.Y X' ⊞₂ w735937.Y Z) ^ 2 + sc.T ^ (1 / 100 : ℝ) * w648824.v670591 sc 2 := by
  obtain ⟨w336062, w815779, w133081⟩ := w250976.1 w437781
  obtain ⟨w388665, hYX⟩ := Indep.w381272 w336062 w133081 (fun x : ZMod q' => Equiv.subRight ((x.val : ℕ) : ZMod q))
  set Y : w131897 → ZMod q := fun o => Z o - ((X' o).val : ZMod q) with w850221
  have w872028 : w369767 Y := w388665
  have w039373 : Indep Y X' := hYX
  have w005573 := w920300.w889322.w750315 (w := w) lam X' w815779
  have h1 := w407260.w802745 w039373 (w890194.fix _ w872028) (w890194.mean _ w872028) (w289867.fix _ w872028) (w289867.mean _ w872028)
    w005573 (w046715.fix X' w815779)
  rw [w539883.w661912 (w846571.Y X') (w735937.Y Z)]
  have h2 := w407260.w802745 w133081 (w890194.fix Z w336062) (w890194.mean Z w336062) (w735937.fix Z w336062) (w735937.mean Z w336062)
    w005573 (w846571.fix X' w815779)
  rw [h1, h2]
  have e1 : dist (w890194.Y Y) (w289867.Y Y) ^ 2 = w225675 (w890194.Y Y) ^ 2 + w225675 (w289867.Y Y) ^ 2 - 2 * w530770 (w890194.Y Y) (w289867.Y Y) := by
    unfold w530770; ring
  have e2 : dist (lam • w851296 w.A.tow058570 X') (w046715.Y X') ^ 2 = w225675 (lam • w851296 w.A.tow058570 X') ^ 2 +
      w225675 (w046715.Y X') ^ 2 - 2 * (lam * w530770 (w046715.Y X') (w851296 w.A.tow058570 X')) := by
    rw [w539883.w044525 (w046715.Y X'), ← w539883.w126598]
    unfold w530770; ring
  have w694113 : dist (w890194.Y Z) (w735937.Y Z) ^ 2 = w225675 (w890194.Y Z) ^ 2 + w225675 (w735937.Y Z) ^ 2 - 2 * w530770 (w890194.Y Z) (w735937.Y Z) := by
    unfold w530770; ring
  have w033666 : dist (lam • w851296 w.A.tow058570 X') (w846571.Y X') ^ 2 = w225675 (lam • w851296 w.A.tow058570 X') ^ 2 +
      w225675 (w846571.Y X') ^ 2 - 2 * (lam * w530770 (w846571.Y X') (w851296 w.A.tow058570 X')) := by
    rw [w539883.w044525 (w846571.Y X'), ← w539883.w126598]
    unfold w530770; ring
  rw [e1, e2, w694113, w033666]
  obtain ⟨w217862, hsg, w126464, -⟩ := H.w321324
  obtain ⟨htp, w111155, w098846, -⟩ := H.tiles
  have hc' : ∀ j μ, ((1 - lam) • g') j μ ≤ top j μ := fun j μ => by
    simp only [Pi.smul_apply, smul_eq_mul]; exact le_trans le_add_self (H.le_top j μ)
  have hcc : ∀ j μ, ((1 - lam) • g) j μ ≤ ((1 - lam) • g') j μ := fun j μ => by
    simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (H.w131021 j μ) zero_le
  have w167635 : ∀ j μ, p j μ ≤ top j μ := fun j μ => le_trans le_self_add (H.le_top j μ)
  have hm' : ∀ j μ, ((1 / 2 : ℝ≥0) • (p + (1 - lam) • g')) j μ ≤ top j μ := fun j μ => by
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    exact le_trans (mul_le_of_le_one_left zero_le (by norm_num)) (H.le_top j μ)
  have hm : ∀ j μ, ((1 / 2 : ℝ≥0) • (p + (1 - lam) • g)) j μ ≤ top j μ := fun j μ => by
    have h0 := hcc j μ
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h0 ⊢
    exact le_trans (mul_le_of_le_one_left zero_le (by norm_num))
      (le_trans (add_le_add le_rfl h0) (H.le_top j μ))
  have w666652 := w407260.w693505 w126464 (1 - lam)
  have w982200 := w407260.w693505 hsg (1 - lam)
  have w757200 := w407260.w651821 w098846 (1 - lam)
  have w503777 := w407260.w651821 w111155 (1 - lam)
  obtain ⟨Q, w307765, w071167, w328297, w109546⟩ := w407260.w776599 H.w350050 H.w654594 H.w147868
  haveI : NeZero Q := ⟨w307765.ne'⟩
  obtain ⟨w275744⟩ := (H.w746093 p w217862 htp w167635).1 Q w328297 w109546
  obtain ⟨w353905⟩ := (H.w746093 _ w666652 w757200 hc').1 Q w328297 w109546
  obtain ⟨w119405⟩ := (H.w746093 _ w982200 w503777 (fun j μ => (hcc j μ).trans (hc' j μ))).1 Q w328297 w109546
  have w710186 := w407260.w693505 (w407260.w236393 w217862 w666652) (1 / 2)
  have tm' := w407260.w651821 (w407260.w593880 htp w757200) (1 / 2)
  have w942729 := w407260.w693505 (w407260.w236393 w217862 w982200) (1 / 2)
  have tm := w407260.w651821 (w407260.w593880 htp w503777) (1 / 2)
  obtain ⟨w634645⟩ := (H.w746093 _ w710186 tm' hm').1 Q w328297 w109546
  obtain ⟨w473444⟩ := (H.w746093 _ w942729 tm hm).1 Q w328297 w109546
  obtain ⟨w778795, w128712⟩ := (H.w746093 _ w710186 tm' hm').2.1
  obtain ⟨w872185, w124710⟩ := (H.w746093 _ w942729 tm hm).2.1
  have w404398 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := w109546
  have c1 := w648824.w703840 w071167 w404398 H.w350050 w275744 w353905 w634645 w128712 w637320 w119817 w872028
  have c2 := w648824.w703840 w071167 w404398 H.w350050 w275744 w119405 w473444 w124710 w637320 w031326 w336062
  have g1 : w081091 sc.n p ((1 - lam) • g') = lam * w604244 sc.n ((1 - lam) • g') :=
    w407260.w853333 fun j μ h => H.w834791 j μ fun h0 => h (by simp [h0])
  have g2 : w081091 sc.n p ((1 - lam) • g) = lam * w604244 sc.n ((1 - lam) • g) :=
    w407260.w853333 fun j μ h => H.w834791 j μ fun h0 => h (by
      have hg0 : g j μ = 0 := le_antisymm ((H.w131021 j μ).trans h0.le) zero_le
      simp [hg0])
  rw [g1] at c1
  rw [g2] at c2
  have n1 := w637320.w803044 _ w872028
  have w570428 := w637320.w803044 Z w336062
  have w074350 := w119817.w803044 _ w872028
  have w809400 := w155733.w803044 X' w815779
  have w888237 := w417601.w803044 X' w815779
  have w539055 := w031326.w803044 Z w336062
  have w404670 : 0 < sc.T := lt_of_lt_of_le (by positivity) H.w350050.1
  have w308160 : (0 : ℝ) ≤ lam := lam.2
  have w239942 : (lam : ℝ) ≤ 1 := by exact_mod_cast H.w084376
  have w890153 : ∀ x y : ℝ, |x - y| ≤ 1 / sc.T → |(lam : ℝ) * x - lam * y| ≤ 1 / sc.T := by
    intro x y h
    rw [← mul_sub, abs_mul, abs_of_nonneg w308160]
    calc (lam : ℝ) * |x - y| ≤ 1 * (1 / sc.T) := mul_le_mul w239942 h (abs_nonneg _) zero_le_one
      _ = 1 / sc.T := one_mul _
  have p1 := w890153 _ _ (w417601.w489817 X' w815779)
  have p2 := w890153 _ _ (w155733.w489817 X' w815779)
  have hb := w407260.w956103 H.w350050
  have w754179 : 10 / sc.T = 10 * (1 / sc.T) := by ring
  rw [w754179] at hb
  rw [abs_le] at n1 w570428 w074350 w809400 w888237 w539055 c1 c2 p1 p2
  linarith [n1.1, n1.2, w570428.1, w570428.2, w074350.1, w074350.2, w809400.1, w809400.2, w888237.1, w888237.2, w539055.1, w539055.2, c1.1, c1.2, c2.1, c2.2,
    p1.1, p1.2, p2.1, p2.2]

end w920300.v193216.w523470.w405892
