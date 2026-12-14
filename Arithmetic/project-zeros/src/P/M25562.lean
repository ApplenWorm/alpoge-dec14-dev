module
public import P.M23050
public import P.M67556
public import P.M75056
public import P.M59365
public import P.M13521
public import P.M73642
public import P.M62066
public import P.M10674
public import P.M03765
public import P.M19347
public import P.M26407
public import P.M28661
public import P.M14974
public import P.M59184
public import P.M89781
public import P.M38826
public import P.M02033

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216.w523470.w405892

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

namespace w075131

theorem w491507 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w883580.w849085 n a) (t : ℝ≥0) :
    w883580.w849085 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

theorem w414999 {w779923 : w566519} {a : ℕ → ℝ → ℝ≥0} (ha : w779923.w616240 a) (t : ℝ≥0) :
    w779923.w616240 (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.2 m μ hμ, mul_zero]

theorem w806376 {T : ℝ} (hT : 100 ≤ T) : 1 ≤ Real.log T := by
  have he : Real.exp 1 ≤ T := le_trans (by linarith [Real.exp_one_lt_d9]) hT
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 1) he

theorem w768547 {T : ℝ} (hT : 100 ≤ T)
    (w654594 : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) {q : ℕ} (hq : 0 < q)
    (w679150 : Real.log q ≤ T ^ (1 / 2000 : ℝ)) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧
      Real.log Q ≤ T ^ (1 / 1000 : ℝ) := by
  have w404670 : 0 < T := by linarith
  have hL := w806376 hT
  set lo : ℝ := T ^ (1 / 2000 : ℝ) with hlo
  have w971163 : 0 ≤ lo := Real.rpow_nonneg w404670.le _
  have w400209 : 1 ≤ Real.exp lo := Real.one_le_exp w971163
  have w957931 : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ (by linarith)
  have hA1 : 1 ≤ Real.exp lo * T ^ 10 := one_le_mul_of_one_le_of_one_le w400209 w957931
  have hc1 : Real.exp lo * T ^ 10 ≤ (⌈Real.exp lo * T ^ 10⌉₊ : ℝ) := Nat.le_ceil _
  have w009678 : (⌈Real.exp lo * T ^ 10⌉₊ : ℝ) < Real.exp lo * T ^ 10 + 1 := Nat.ceil_lt_add_one (by positivity)
  have w307765 : (0 : ℝ) < (⌈Real.exp lo * T ^ 10⌉₊ : ℝ) := by linarith
  refine ⟨⌈Real.exp lo * T ^ 10⌉₊, by exact_mod_cast w307765, ?_, ?_, ?_⟩
  · have w190203 : (0 : ℝ) < q := by exact_mod_cast hq
    have w221290 : (q : ℝ) ≤ Real.exp lo := by
      calc (q : ℝ) = Real.exp (Real.log q) := (Real.exp_log w190203).symm
        _ ≤ Real.exp lo := Real.exp_le_exp.mpr w679150
    exact (mul_le_mul_of_nonneg_right w221290 (by positivity)).trans hc1
  · calc lo = Real.log (Real.exp lo) := (Real.log_exp lo).symm
      _ ≤ Real.log (Real.exp lo * T ^ 10) :=
          Real.log_le_log (Real.exp_pos lo) (le_mul_of_one_le_right (Real.exp_pos lo).le w957931)
      _ ≤ Real.log (⌈Real.exp lo * T ^ 10⌉₊ : ℝ) := Real.log_le_log (by linarith) hc1
  · have w032940 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have w402470 : (⌈Real.exp lo * T ^ 10⌉₊ : ℝ) ≤ Real.exp lo * T ^ 10 * Real.exp 1 := by nlinarith
    have w826553 : Real.log (Real.exp lo * T   ^ 10 * Real.exp 1) = lo + 10 * Real.log T + 1 := by
      rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp,
        Real.log_mul (Real.exp_pos lo).ne'     (by positivity), Real.log_exp, Real.log_pow]
      push_cast
      ring
    have := Real.log_le_log w307765 w402470
    linarith

variable {w : w883580.w178017} {sc : w816080}

theorem w520493 (hT : w648824.w841544 sc) {Q : ℕ} [NeZero Q] {top a : ℕ → ℝ → ℝ≥0}
    (J : w.w514595 sc Q top) (ha : ∀ m, Measurable (a m)) (hle : ∀ m μ, a m μ ≤ top m μ) :
    w081091 sc.n a a ≤ sc.T ^ (1 / 1000 : ℝ) := by
  have w722820 : 1 ≤ sc.Y := by linarith [sc.w581903]
  have h1 : ∀ m μ, a m μ ≤ 1 := fun m μ => (hle m μ).trans (J.le_one m μ)
  have hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h => by
    have htop : top m μ ≠ 0 := fun h0 => h (le_antisymm ((hle m μ).trans h0.le) zero_le)
    exact ⟨(J.supp m μ htop).1, lt_of_lt_of_le (J.supp m μ htop).2 sc.w498222⟩
  exact (w957713 ha h1 w722820 hs).trans hT.2.1

theorem w531815 {r : ℕ} (Z : w131897 → ZMod r) :
    w851296 w.A.tow058570 (fun o => -1 - Z o) = w851296 w.A.tow058570 Z := by
  have hk : Setoid.ker (fun o => -1 - Z o) = Setoid.ker Z :=
    Setoid.ext fun a b => by
      show -1 - Z a = -1 - Z b ↔ Z a = Z b
      constructor
      · intro h
        have h' := congrArg (fun t => -1 - t) h
        simpa using h'
      · intro h
        rw [h]
  unfold w851296
  rw [hk]

theorem w544415 (hT : w648824.w841544 sc) :
    200 / sc.T ≤ w648824.v670591 sc 2 ∧ w648824.v670591 sc 2 ≤ 1 ∧
      20 * w648824.v670591 sc 2 * sc.T ^ (1 / 2000 : ℝ) ≤ w648824.v670591 sc 3 ^ 2 := by
  have w404670 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have hL : 5000 ≤ Real.log sc.T := by
    have w754179 : (1 : ℝ) ≤ Real.log 10 := by
      have := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ 10 by linarith [Real.exp_one_lt_d9])
      rwa [Real.log_exp] at this
    calc (5000 : ℝ) ≤ 5000 * Real.log 10 := by nlinarith
      _ = Real.log ((10 : ℝ) ^ 5000) := by rw [Real.log_pow]; norm_num
      _ ≤ Real.log sc.T := Real.log_le_log (by positivity) hT.1
  have e2 : w648824.v670591 sc 2 = Real.exp (Real.log sc.T * (-(1 / 9))) := by
    unfold w648824.v670591
    rw [Real.rpow_def_of_pos w404670]
    norm_num
  have w694113 : w648824.v670591 sc 3 = Real.exp (Real.log sc.T * (-(1 / 27))) := by
    unfold w648824.v670591
    rw [Real.rpow_def_of_pos w404670]
    norm_num
  have w410163 : sc.T ^ (1 / 2000 : ℝ) = Real.exp (Real.log sc.T * (1 / 2000)) := Real.rpow_def_of_pos w404670 _
  have eT : 200 / sc.T = 200 * Real.exp (-Real.log sc.T) := by
    rw [Real.exp_neg, Real.exp_log w404670]
    ring
  rw [e2, w694113, w410163, eT]
  refine ⟨?_, ?_, ?_⟩
  · have h : (200 : ℝ) ≤ Real.exp (Real.log sc.T * (8 / 9)) := by
      have := Real.add_one_le_exp (Real.log sc.T * (8 / 9))
      nlinarith
    calc 200 * Real.exp (-Real.log sc.T) ≤ Real.exp (Real.log sc.T * (8 / 9)) * Real.exp (-Real.log sc.T) :=
          mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
      _ = Real.exp (Real.log sc.T * (-(1 / 9))) := by
          rw [← Real.exp_add]
          congr 1
          ring
  · exact Real.exp_le_one_iff.mpr (by nlinarith)
  · have h : (20 : ℝ) ≤ Real.exp (Real.log sc.T * (1 / 27 - 1 / 2000)) := by
      have := Real.add_one_le_exp (Real.log sc.T * (1 / 27 - 1 / 2000))
      nlinarith
    calc 20 * Real.exp (Real.log sc.T * (-(1 / 9))) * Real.exp (Real.log sc.T * (1 / 2000))
        ≤ Real.exp (Real.log sc.T * (1 / 27 - 1 / 2000)) * Real.exp (Real.log sc.T * (-(1 / 9))) *
            Real.exp (Real.log sc.T * (1 / 2000)) := by gcongr
      _ = Real.exp (Real.log sc.T * (-(1 / 27))) ^ 2 := by
          rw [← Real.exp_add, ← Real.exp_add, sq, ← Real.exp_add]
          congr 1
          ring

end w075131

variable {w : w883580.w178017} {sc : w816080} {w779923 : w566519} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

namespace w075131

theorem w174892 (H : v232698 w sc w779923 q q' p g g' top lam) :
    ∀ j μ, ((1 - lam) • g') j μ ≤ top j μ := fun j μ => by
  simp only [Pi.smul_apply, smul_eq_mul]
  exact le_trans (le_add_of_nonneg_left (by positivity)) (H.le_top j μ)

theorem w905527 (H : v232698 w sc w779923 q q' p g g' top lam) :
    ∀ j μ, ((1 - lam) • g) j μ ≤ top j μ := fun j μ => by
  refine le_trans ?_ (w174892 H j μ)
  simp only [Pi.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (H.w131021 j μ) (by positivity)

theorem w890235 {Z : w131897 → ZMod q} {X' : w131897 → ZMod q'} (w437781 : w369767 fun o => (Z o, X' o)) :
    w369767 (fun o => Z o - ((X' o).val : ZMod q)) ∧ w369767 X' ∧
      Indep (fun o => Z o - ((X' o).val : ZMod q)) X' := by
  let e : ZMod q × ZMod q' ≃ ZMod q × ZMod q' :=
    { toFun := fun v => (v.1 - ((v.2.val : ℕ) : ZMod q), v.2)
      invFun := fun v => (v.1 + ((v.2.val : ℕ) : ZMod q), v.2)
      left_inv := fun v => by simp
      right_inv := fun v => by simp }
  have hU : w369767 fun o => (Z o - ((X' o).val : ZMod q), X' o) :=
    w723595 (v477383.w546029 e) (fun o => (Z o, X' o)) w437781
  exact ⟨w369767.v206528 (E' := X') hU, w369767.snd (E := fun o => Z o - ((X' o).val : ZMod q)) hU, w369767.v255836 hU⟩

theorem w463875 {r r' : ℕ} [NeZero r] [NeZero r'] {a b : ℕ → ℝ → ℝ≥0}
    (ζ : w551197 w sc r a) (ζ' : w551197 w sc r' b) {U : w131897 → ZMod r} {V : w131897 → ZMod r'}
    (hU : w369767 U) (hV : w369767 V) (hI : Indep U V) : w530770 (ζ.Y U) (ζ'.Y V) = 0 :=
  w920300.w648824.w523470.w993020 hI (w518011 (ζ.mean U hU)) (ζ.fix U hU) (ζ'.fix V hV)

theorem w751684 {w289867 : w551197 w sc q ((1 - lam) • g')} {w046715 : w551197 w sc q' ((1 - lam) • g)}
    (w119817 : w648824.w464626 w289867) (w417601 : w648824.w464626 w046715)
    {Z : w131897 → ZMod q} {X' : w131897 → ZMod q'} (w437781 : w369767 fun o => (Z o, X' o)) :
    dist (w289867.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ w046715.Y X')
        ((2 : ℝ≥0) • w289867.Y (fun o => Z o - ((X' o).val : ZMod q))) ^ 2 ≤
      w081091 sc.n ((1 - lam) • g') ((1 - lam) • g') + w081091 sc.n ((1 - lam) • g) ((1 - lam) • g) +
        2 / sc.T := by
  obtain ⟨hY, hX', hI⟩ := w890235 w437781
  have h0 := w463875 w289867 w046715 hY hX' hI
  have w131407 := (abs_le.mp (w119817.w803044 _ hY)).2
  have w902915 := (abs_le.mp (w417601.w803044 _ hX')).2
  have key : dist (w289867.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ w046715.Y X')
      ((2 : ℝ≥0) • w289867.Y (fun o => Z o - ((X' o).val : ZMod q))) ^ 2 =
      w225675 (w289867.Y (fun o => Z o - ((X' o).val : ZMod q))) ^ 2 + w225675 (w046715.Y X') ^ 2 := by
    rw [v758105, w909958, w889675, w659468, w044525 _ (w289867.Y _), w539883.w319931, h0]
    push_cast
    ring
  have w105579 : 2 / sc.T = 2 * (1 / sc.T) := by ring
  rw [key]
  linarith

theorem w938442 (H : v232698 w sc w779923 q q' p g g' top lam)
    {w289867 : w551197 w sc q ((1 - lam) • g')} {w046715 : w551197 w sc q' ((1 - lam) • g)}
    {w735937 : w551197 w sc q ((1 - lam) • g)} (w119817 : w648824.w464626 w289867) (w417601 : w648824.w464626 w046715) (w031326 : w648824.w464626 w735937)
    {Z : w131897 → ZMod q} {X' : w131897 → ZMod q'} (w437781 : w369767 fun o => (Z o, X' o)) :
    dist (w289867.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ w046715.Y X') ((2 : ℝ≥0) • w735937.Y Z) ^ 2 ≤
      w081091 sc.n ((1 - lam) • g') ((1 - lam) • g') + w081091 sc.n ((1 - lam) • g) ((1 - lam) • g) +
        6 / sc.T + 4 * w648824.v670591 sc 2 := by
  obtain ⟨hY, hX', hI⟩ := w890235 w437781
  have w512847 : w369767 Z := w369767.v206528 (E' := X') w437781
  have h0 := w463875 w289867 w046715 hY hX' hI
  have w131407 := (abs_le.mp (w119817.w803044 _ hY)).2
  have w902915 := (abs_le.mp (w417601.w803044 _ hX')).2
  have ny := (abs_le.mp (w031326.w803044 _ w512847)).2
  have hK := w723582 H w119817 w417601 (w491507 H.w321324.2.1 _) (w414999 H.tiles.2.1 _)
    (w905527 H) w031326 w437781
  have key : dist (w289867.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ w046715.Y X') ((2 : ℝ≥0) • w735937.Y Z) ^ 2 =
      w225675 (w289867.Y (fun o => Z o - ((X' o).val : ZMod q))) ^ 2 + w225675 (w046715.Y X') ^ 2 + 4 * w225675 (w735937.Y Z) ^ 2 -
        4 * w530770 (w289867.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ w046715.Y X') (w735937.Y Z) := by
    rw [v758105, w909958, w889675, w659468, h0]
    push_cast
    ring
  have w330112 : 6 / sc.T = 6 * (1 / sc.T) := by ring
  rw [key]
  linarith

theorem w723022 (H : v232698 w sc w779923 q q' p g g' top lam) {Q : ℕ} [NeZero Q]
    (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (w869645 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (J : w.w514595 sc Q ((1 - lam) • g'))
    {w289867 : w551197 w sc q ((1 - lam) • g')} {w846571 : w551197 w sc q' ((1 - lam) • g')}
    (w119817 : w648824.w464626 w289867) (w155733 : w648824.w464626 w846571)
    {Z : w131897 → ZMod q} {X' : w131897 → ZMod q'} (w437781 : w369767 fun o => (Z o, X' o)) :
    dist (v036057 w.A.tow058570 1 (w289867.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂
        (1 : ℝ≥0) • w851296 w.A.tow058570 Z ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 X')) (w846571.Y X') ≤
      w648824.v670591 sc 2 + (2 / sc.T + 100 * sc.e) := by
  classical
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have hq4 : (q' : ℝ) * sc.T ^ 4 ≤ q :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 (by norm_num)) (by positivity)).trans H.qq
  set P : w131897 → ZMod q × ZMod q' := fun o => (Z o, X' o) with hP
  have hloc : Loc P := w437781.1
  obtain ⟨hY, hX', -⟩ := w890235 w437781
  have hI : Indep Z X' := w369767.v255836 w437781
  have w800729 : ∀ V : w131897 → ZMod q × ZMod q', w369767 V →
      w369767 fun o => (fun v : ZMod q × ZMod q' => v.1 - ((v.2.val : ℕ) : ZMod q)) (V o) :=
    fun V hV => (w890235 (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV).1
  let y : w889322 w (ZMod q × ZMod q') := w289867.tow889322.v663963 (fun v : ZMod q × ZMod q' => v.1 - ((v.2.val : ℕ) : ZMod q)) w800729
  let y' : w889322 w (ZMod q × ZMod q') := v477383.v663963 Prod.snd v477383.w650351 w846571.tow889322
  have hu : w406324 ((w062687 1 Prod.snd (w062687 1 Prod.fst y)).Y P) :=
    v050344.w982659 ((w062687 1 Prod.snd (w062687 1 Prod.fst y)).fix P w437781) hloc
  have hu' : w406324 ((w062687 1 Prod.snd (w062687 1 Prod.fst y')).Y P) :=
    v050344.w982659 ((w062687 1 Prod.snd (w062687 1 Prod.fst y')).fix P w437781) hloc
  have hsplit := w725601 (w := w) (1 : ℝ≥0) (φ := Prod.fst) (ψ := Prod.snd)
    (fun a b h => by simpa using h) y' P w437781 hI (x := 0) (x' := w846571.Y X')
    (w549490 _) (w846571.fix X' hX') w133885 (w846571.mean X' hX') (by rw [w357961.w903466.w305512]; rfl)
  have hR : v036057 w.A.tow058570 1 (w846571.Y X' ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 Z ⊞₂
      (1 : ℝ≥0) • w851296 w.A.tow058570 X') = w846571.Y X' := hsplit
  rw [← hR]
  have hneg := w687558 H.w350050 hQ w869645 J w119817 hY
  let e0 : ZMod q × ZMod q' ≃ ZMod q × ZMod q' :=
    { toFun := fun v => (-1 - v.1, v.2)
      invFun := fun v => (-1 - v.1, v.2)
      left_inv := fun v => by simp
      right_inv := fun v => by simp }
  have w019127 : w369767 fun o => (-1 - Z o, X' o) := w723595 (v477383.w546029 e0) P w437781
  have hc := w648824.w686576 hq4 hQ w869645 H.w350050 J w119817 w155733 w019127
  rw [w531815] at hc
  have w990265 : (fun o => (-1 - Z o) + ((X' o).val : ZMod q)) =
      fun o => -1 - (Z o - ((X' o).val : ZMod q)) := by
    funext o
    ring
  rw [w990265] at hc
  calc _ ≤ dist (w289867.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 Z ⊞₂
          (1 : ℝ≥0) • w851296 w.A.tow058570 X')
        (w846571.Y X' ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 Z ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 X') :=
        w538842 hu hu' 1
    _ ≤ dist (w289867.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 Z)
        (w846571.Y X' ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 Z) := w849039.w478103 _ _ _
    _ ≤ dist (w289867.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 Z)
          (w289867.Y (fun o => -1 - (Z o - ((X' o).val : ZMod q))) ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 Z) +
        dist (w289867.Y (fun o => -1 - (Z o - ((X' o).val : ZMod q))) ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 Z)
          (w846571.Y X' ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 Z) := dist_triangle _ _ _
    _ ≤ (2 / sc.T + 100 * sc.e) + w648824.v670591 sc 2 := by
        refine add_le_add ?_ ?_
        · rw [dist_comm]
          exact (w849039.w478103 _ _ _).trans hneg
        · simpa only [one_smul] using hc
    _ = w648824.v670591 sc 2 + (2 / sc.T + 100 * sc.e) := by ring

end w075131

end w920300.v193216.w523470.w405892
