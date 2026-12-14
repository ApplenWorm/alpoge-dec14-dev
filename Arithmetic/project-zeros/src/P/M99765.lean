module
public import P.M23050
public import P.M25562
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

variable {w : w883580.w178017} {sc : w816080} {w779923 : w566519} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

set_option maxHeartbeats 800000 in
theorem w282245 (H : v232698 w sc w779923 q q' p g g' top lam)
    {w289867 : w551197 w sc q ((1 - lam) • g')} {w046715 : w551197 w sc q' ((1 - lam) • g)}
    {w846571 : w551197 w sc q' ((1 - lam) • g')} {w735937 : w551197 w sc q ((1 - lam) • g)}
    (w119817 : w648824.w464626 w289867) (w417601 : w648824.w464626 w046715) (w155733 : w648824.w464626 w846571) (w031326 : w648824.w464626 w735937)
    {Z : w131897 → ZMod q} {X' : w131897 → ZMod q'} (w437781 : w369767 fun o => (Z o, X' o)) :
    dist (v036057 w.A.tow058570 2 (w289867.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ w046715.Y X' ⊞₂
        (2 : ℝ≥0) • w851296 w.A.tow058570 Z ⊞₂ (2 : ℝ≥0) • w851296 w.A.tow058570 X'))
      (w846571.Y X' ⊞₂ w735937.Y Z) ≤ w648824.v670591 sc 3 := by
  classical
  have hT := H.w350050
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  obtain ⟨w238992, w159951, w303042⟩ := w075131.w544415 hT
  have he1 : sc.e ≤ 1 / sc.T := by
    refine hT.2.2.trans ?_
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have w512847 : w369767 Z := w369767.v206528 (E' := X') w437781
  have hX' : w369767 X' := w369767.snd (E := Z) w437781
  have hI : Indep Z X' := w369767.v255836 w437781
  obtain ⟨Q, w307765, w071167, w328297, w109546⟩ :=
    w075131.w768547 w879478 H.w654594 (Nat.pos_of_ne_zero (NeZero.ne q)) H.w147868
  haveI : NeZero Q := ⟨w307765.ne'⟩
  have w488843 : w.w514595 sc Q ((1 - lam) • g') :=
    ((H.w746093 _ (w075131.w491507 H.w321324.2.2.1 _) (w075131.w414999 H.tiles.2.2.1 _)
      (w075131.w174892 H)).1 Q w328297 w109546).some
  have w088707 : w.w514595 sc Q top := ((H.w746093 top H.w321324.2.2.2 H.tiles.2.2.2 (fun _ _ => le_rfl)).1 Q w328297 w109546).some
  have hA := w075131.w520493 hT w088707 (w075131.w491507 H.w321324.2.2.1 (1 - lam)).1
    (w075131.w174892 H)
  have hB := w075131.w520493 hT w088707 (w075131.w491507 H.w321324.2.1 (1 - lam)).1
    (w075131.w905527 H)
  have w800729 : ∀ V : w131897 → ZMod q × ZMod q', w369767 V →
      w369767 fun o => (fun v : ZMod q × ZMod q' => v.1 - ((v.2.val : ℕ) : ZMod q)) (V o) :=
    fun V hV => (w075131.w890235 (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV).1
  have hfst : ∀ V : w131897 → ZMod q × ZMod q', w369767 V → w369767 fun o => (V o).1 :=
    fun V hV => w369767.v206528 (E' := fun o => (V o).2) hV
  have hsnd : ∀ V : w131897 → ZMod q × ZMod q', w369767 V → w369767 fun o => (V o).2 :=
    fun V hV => w369767.snd (E := fun o => (V o).1) hV
  let w989778 : w889322 w (ZMod q × ZMod q') :=
    w289867.tow889322.v663963 (fun v : ZMod q × ZMod q' => v.1 - ((v.2.val : ℕ) : ZMod q)) w800729
  let w616670 : w889322 w (ZMod q × ZMod q') := add w989778 (w046715.tow889322.v663963 Prod.snd hsnd)
  let w122185 : w889322 w (ZMod q × ZMod q') := (w735937.tow889322.v663963 Prod.fst hfst).smul 2
  let w597710 : w889322 w (ZMod q × ZMod q') := w989778.smul 2
  have hN1 : w623087 w616670 w597710 (Real.sqrt (w081091 sc.n ((1 - lam) • g') ((1 - lam) • g') +
      w081091 sc.n ((1 - lam) • g) ((1 - lam) • g) + 2 / sc.T)) := fun V hV =>
    (le_abs_self _).trans (Real.abs_le_sqrt
      (w075131.w751684 w119817 w417601 (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV))
  have hN2 : w623087 w616670 w122185 (Real.sqrt (w081091 sc.n ((1 - lam) • g') ((1 - lam) • g') +
      w081091 sc.n ((1 - lam) • g) ((1 - lam) • g) + 6 / sc.T + 4 * w648824.v670591 sc 2)) := fun V hV =>
    (le_abs_self _).trans (Real.abs_le_sqrt
      (w075131.w938442 H w119817 w417601 w031326 (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV))
  have s1 := w623087.v815277 2 Prod.fst Prod.snd hN1 (v908891 Z X') w437781
  have s2 := w623087.v815277 2 Prod.fst Prod.snd hN2 (v908891 Z X') w437781
  have w772004 : (v815277 2 Prod.fst Prod.snd w616670).Y (v908891 Z X') =
      v036057 w.A.tow058570 2 (w289867.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ w046715.Y X' ⊞₂
        (2 : ℝ≥0) • w851296 w.A.tow058570 Z ⊞₂ (2 : ℝ≥0) • w851296 w.A.tow058570 X') := rfl
  have w679729 : (v815277 2 Prod.fst Prod.snd w122185).Y (v908891 Z X') = (2 : ℝ≥0) • w735937.Y Z :=
    (w725601 (w := w) 2 (φ := Prod.fst) (ψ := Prod.snd) (fun a b h => by simpa using h) w122185 (v908891 Z X')
      w437781 hI (x := (2 : ℝ≥0) • w735937.Y Z) (x' := 0) (w181844.w979112 (w735937.fix Z w512847) 2) (w549490 _)
      (by rw [w560912.w064075, w735937.mean Z w512847, mul_zero]) w133885 (by rw [w357961.w903466.w360789]; rfl)).trans rfl
  have w459056 : (v815277 2 Prod.fst Prod.snd w597710).Y (v908891 Z X') =
      (2 : ℝ≥0) • (v815277 1 Prod.fst Prod.snd w989778).Y (v908891 Z X') := by
    have h := w592160 (w := w) 1 2 (by norm_num) Prod.fst Prod.snd w989778 (v908891 Z X') w437781
    rwa [mul_one] at h
  have eA : (v815277 1 Prod.fst Prod.snd w989778).Y (v908891 Z X') =
      v036057 w.A.tow058570 1 (w289867.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂
        (1 : ℝ≥0) • w851296 w.A.tow058570 Z ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 X') := rfl
  have h3 := w075131.w723022 H w071167 w109546 w488843 w119817 w155733 w437781
  rw [← eA] at h3
  rw [← w772004]
  have w733626 := abs_le.mp (w155733.w803044 X' hX')
  have ny := abs_le.mp (w031326.w803044 Z w512847)
  have hx2 := sq_nonneg (w225675 (w846571.Y X'))
  have hy2 := sq_nonneg (w225675 (w735937.Y Z))
  have w495955 : 0 ≤ 1 / sc.T := by positivity
  have w736333 : 1 / sc.T ≤ 1 := by rw [div_le_one w404670]; linarith
  have w105579 : 2 / sc.T = 2 * (1 / sc.T) := by ring
  have w330112 : 6 / sc.T = 6 * (1 / sc.T) := by ring
  have w092675 : 8 / sc.T = 8 * (1 / sc.T) := by ring
  have w301239 : 200 / sc.T = 200 * (1 / sc.T) := by ring
  have hS0 : 0 ≤ w081091 sc.n ((1 - lam) • g') ((1 - lam) • g') +
      w081091 sc.n ((1 - lam) • g) ((1 - lam) • g) + 2 / sc.T := by linarith [w733626.2, ny.2]
  have he0 : 0 ≤ w648824.v670591 sc 2 := Real.rpow_nonneg w404670.le _
  have w264161 : 0 ≤ w081091 sc.n ((1 - lam) • g') ((1 - lam) • g') +
      w081091 sc.n ((1 - lam) • g) ((1 - lam) • g) + 6 / sc.T + 4 * w648824.v670591 sc 2 := by linarith
  have d1 : dist ((v815277 2 Prod.fst Prod.snd w616670).Y (v908891 Z X')) ((2 : ℝ≥0) • w846571.Y X') ≤
      Real.sqrt (w081091 sc.n ((1 - lam) • g') ((1 - lam) • g') +
        w081091 sc.n ((1 - lam) • g) ((1 - lam) • g) + 2 / sc.T) +
        2 * (w648824.v670591 sc 2 + (2 / sc.T + 100 * sc.e)) := by
    have hs : dist ((v815277 2 Prod.fst Prod.snd w597710).Y (v908891 Z X')) ((2 : ℝ≥0) • w846571.Y X') ≤
        2 * (w648824.v670591 sc 2 + (2 / sc.T + 100 * sc.e)) := by
      rw [w459056, w903466.w889043]
      push_cast
      linarith [h3]
    linarith [dist_triangle ((v815277 2 Prod.fst Prod.snd w616670).Y (v908891 Z X'))
      ((v815277 2 Prod.fst Prod.snd w597710).Y (v908891 Z X')) ((2 : ℝ≥0) • w846571.Y X'), s1]
  have d2 : dist ((v815277 2 Prod.fst Prod.snd w616670).Y (v908891 Z X')) ((2 : ℝ≥0) • w735937.Y Z) ≤
      Real.sqrt (w081091 sc.n ((1 - lam) • g') ((1 - lam) • g') +
        w081091 sc.n ((1 - lam) • g) ((1 - lam) • g) + 6 / sc.T + 4 * w648824.v670591 sc 2) := by
    rw [← w679729]
    exact s2
  have hxy : w530770 (w846571.Y X') (w735937.Y Z) = 0 := by
    rw [w044525]
    exact w075131.w463875 w735937 w846571 w512847 hX' hI
  have d3 : 4 * (w081091 sc.n ((1 - lam) • g') ((1 - lam) • g') +
      w081091 sc.n ((1 - lam) • g) ((1 - lam) • g)) - 8 / sc.T ≤
      dist ((2 : ℝ≥0) • w846571.Y X') ((2 : ℝ≥0) • w735937.Y Z) ^ 2 := by
    rw [w903466.w889043, mul_pow, v758105, hxy]
    push_cast
    linarith [w733626.1, ny.1]
  have hmid : w846571.Y X' ⊞₂ w735937.Y Z = v767560.mid ((2 : ℝ≥0) • w846571.Y X') ((2 : ℝ≥0) • w735937.Y Z) := by
    rw [w275544, ← w658576, smul_smul]
    norm_num
  have w621878 := v767560.w283495 ((2 : ℝ≥0) • w846571.Y X') ((2 : ℝ≥0) • w735937.Y Z)
    ((v815277 2 Prod.fst Prod.snd w616670).Y (v908891 Z X'))
  rw [← hmid] at w621878
  have hs1 : (1 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hss : (sc.T ^ (1 / 2000 : ℝ)) ^ 2 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
    norm_num
  have hr0 : 0 ≤ Real.sqrt (w081091 sc.n ((1 - lam) • g') ((1 - lam) • g') +
      w081091 sc.n ((1 - lam) • g) ((1 - lam) • g) + 2 / sc.T) := Real.sqrt_nonneg _
  have w227885 := Real.sq_sqrt hS0
  have w483041 := Real.sq_sqrt w264161
  have w367731 : Real.sqrt (w081091 sc.n ((1 - lam) • g') ((1 - lam) • g') +
      w081091 sc.n ((1 - lam) • g) ((1 - lam) • g) + 2 / sc.T) ≤ 2 * sc.T ^ (1 / 2000 : ℝ) := by
    by_contra hc
    push_neg at hc
    have h4 := mul_self_lt_mul_self (by positivity) hc
    have h5 : (1 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) * sc.T ^ (1 / 2000 : ℝ) := one_le_mul_of_one_le_of_one_le hs1 hs1
    have w344523 : 2 / sc.T = 2 * (1 / sc.T) := by ring
    nlinarith
  have he1 : sc.e ≤ 1 / sc.T := by
    refine hT.2.2.trans ?_
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have w579870 : 0 ≤ dist ((v815277 2 Prod.fst Prod.snd w616670).Y (v908891 Z X')) ((2 : ℝ≥0) • w846571.Y X') := dist_nonneg
  have w347446 : 0 ≤ dist ((v815277 2 Prod.fst Prod.snd w616670).Y (v908891 Z X')) ((2 : ℝ≥0) • w735937.Y Z) := dist_nonneg
  have D1 := mul_self_le_mul_self w579870 d1
  have D2 := mul_self_le_mul_self w347446 d2
  have w522544 : 0 ≤ w648824.v670591 sc 2 + (2 / sc.T + 100 * sc.e) := by
    linarith [dist_nonneg (x := (v815277 1 Prod.fst Prod.snd w989778).Y (v908891 Z X')) (y := w846571.Y X')]
  have hδ2 : w648824.v670591 sc 2 + (2 / sc.T + 100 * sc.e) ≤ 2 * w648824.v670591 sc 2 := by linarith
  have w456038 := mul_le_mul hδ2 w367731 hr0 (by positivity)
  have w475049 := mul_le_mul hδ2 hδ2 w522544 (by positivity)
  have w303567 : w648824.v670591 sc 2 * w648824.v670591 sc 2 ≤ w648824.v670591 sc 2 * sc.T ^ (1 / 2000 : ℝ) :=
    mul_le_mul_of_nonneg_left (w159951.trans hs1) he0
  have w824431 : w648824.v670591 sc 2 ≤ w648824.v670591 sc 2 * sc.T ^ (1 / 2000 : ℝ) := le_mul_of_one_le_right he0 hs1
  have hD : dist ((v815277 2 Prod.fst Prod.snd w616670).Y (v908891 Z X')) (w846571.Y X' ⊞₂ w735937.Y Z) ^ 2 ≤
      w648824.v670591 sc 3 ^ 2 := by
    linarith
  have w687945 : 0 ≤ w648824.v670591 sc 3 := Real.rpow_nonneg w404670.le _
  by_contra hc
  push_neg at hc
  have := mul_self_lt_mul_self w687945 hc
  nlinarith [hD]

end w920300.v193216.w523470.w405892
