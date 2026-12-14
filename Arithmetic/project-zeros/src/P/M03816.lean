module

public import P.M48366
public import P.M08298
public import P.M19271
public import P.M38826
public import P.M52545
public import P.M83637
public import P.M37323
public import P.M19347
public import P.M14974
public import P.M73837
public import P.M10499

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824.w678941

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {sc : w816080} {q Q : ℕ} [NeZero q] [NeZero Q] {a : ℕ → ℝ → ℝ≥0}

theorem v537254 {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {q' : ℕ} [NeZero q'] {δ : ℝ}
    (w879478 : (100 : ℝ) ≤ sc.T) (he : 100 * sc.e * sc.T ≤ 1 / sc.T) (w738180 : Real.log Q ≤ sc.T / 2)
    (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hQ' : (q' : ℝ) * sc.T ^ 10 ≤ Q)
    (w463900 : Real.log (Fintype.card (ZMod Q × Γ)) ≤ sc.T)
    (J : w.w514595 sc Q a) {ζ : w551197 w sc q a} {ζ' : w551197 w sc q' a} (hζ : w464626 ζ) (hζ' : w464626 ζ')
    {P : w131897 → Γ} {X : w131897 → ZMod q} {X' : w131897 → ZMod q'} {B₁ B' : w131897 → ZMod Q}
    (w576347 : w369767 (v908891 P X')) (w651203 : w369767 X) (w327966 : w704569 X (v908891 P X'))
    (w255498 : w369767 B₁) (w737710 : Indep B₁ (v908891 P X')) (w675061 : w369767 B') (w344089 : Indep B' (v908891 P X'))
    (hU : v156606 B₁ (w136914 X) = v156606 B' (w136914 X'))
    (hδ : dist (w851296 w.A.tow058570 B₁ ⊞₂ w851296 w.A.tow058570 P)
      (w851296 w.A.tow058570 B' ⊞₂ w851296 w.A.tow058570 P) ≤ δ) :
    dist (ζ.Y X ⊞₂ w851296 w.A.tow058570 P) (ζ'.Y X' ⊞₂ w851296 w.A.tow058570 P) ≤
      2 / sc.T + 2 * δ +
        √(2 * (2 * ((2 / sc.T + 1 / sc.T * (6 * √(2 * sc.T) + 1 / sc.T)) / 2) + δ * (6 * √sc.T))) := by
  classical
  set W := w.A.tow058570 with hW
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w522544 : 0 ≤ δ := le_trans dist_nonneg hδ
  have hP : w369767 P := w063112.w812984 w576347
  have hX' : w369767 X' := w063112.w949131 w576347
  have w909461 : Indep P X' := ((w250976).1 w576347).2.2
  have w109489 : w369767 fun o => (B₁ o, X o) :=
    (w250976).2 ⟨w255498, w651203, Indep.mono w737710 (w063112.w656511 _) w327966⟩
  have w128349 : w369767 fun o => (B' o, X' o) :=
    (w250976).2 ⟨w675061, hX', Indep.mono w344089 (w063112.w656511 _) (w063112.w240671 P X')⟩
  have h1 := ζ.cell Q hQ w738180 J B₁ X w109489
  have h2 := ζ'.cell Q hQ' w738180 J B' X' w128349
  rw [hU] at h1
  set U : w131897 → ZMod Q := v156606 B' (w136914 X') with w632162
  have w400011 : w704569 U (v908891 B' X') := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    simp only [U, v156606, w136914, h1, h2]
  have w870791 : Indep B' X' := ((w250976).1 w128349).2.2
  have w492985 : w369767 U :=
    (Indep.w381272 w675061 w870791 fun x : ZMod q' => Equiv.addRight (((x.val : ℤ)) : ZMod Q)).1
  have w144009 : Indep (v908891 B' X') P := by
    have h0 : Indep B' (v908891 X' P) := Indep.mono w344089 (w063112.w656511 _) (by
      intro ω ω' h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only at h1 h2
      simp only [v908891, h1, h2])
    exact (Indep.v084743 h0 w909461.symm).1
  have w129980 : Indep U P := Indep.mono w144009 w400011 (w063112.w656511 _)
  have w130188 : Indep B₁ P := Indep.mono w737710 (w063112.w656511 _) (w063112.w918754 P X')
  have w987637 : Indep B' P := Indep.mono w344089 (w063112.w656511 _) (w063112.w918754 P X')
  have w410574 : Indep X B₁ := Indep.mono w737710.symm w327966 (w063112.w656511 _)
  have w826252 : Indep X' B' := w870791.symm
  have w566243 : v050344 (v908891 P X') (ζ.Y X) := w858294 w327966 (ζ.fix X w651203)
  have w568150 : v050344 P (w851296 W P) := w866599 hP.1
  have w677990 : v050344 (v908891 P X') (w851296 W P) := w858294 (w063112.w918754 P X') w568150
  have w208172 : v050344 (v908891 P X') (ζ'.Y X') := w858294 (w063112.w240671 P X') (ζ'.fix X' hX')
  have w690815 : v050344 B₁ (w851296 W B₁) := w866599 w255498.1
  have w515200 : v050344 B' (w851296 W B') := w866599 w675061.1
  have w990120 : v050344 (v908891 B' X') (J.Y U) := w858294 w400011 (J.fix U w492985)
  have w853104 : v050344 (v908891 B' X') (w851296 W B') := w858294 (w063112.w918754 B' X') w515200
  have w052737 : (ζ.Y X).v463997 = 0 := ζ.mean X w651203
  have w575644 : (ζ'.Y X').v463997 = 0 := ζ'.mean X' hX'
  have w359042 : (J.Y U).v463997 = 0 := J.mean U w492985
  have mZ : (w851296 W P).v463997 = 0 := w521421 P hP.1
  have w369174 : (w851296 W B').v463997 = 0 := w521421 B' w675061.1
  have nN : ∀ y : w.A.M.F, y.v463997 = 0 → w521195 y := fun y h => w518011 h
  have w130543 : ∀ x y : w.A.M.F, (x ⊞₂ y).v463997 = x.v463997 + y.v463997 := fun x y => w560912.w115079 x y
  have w748856 := nN _ w052737
  have w821881 := nN _ w575644
  have w997307 := nN _ w359042
  have iZ := nN _ mZ
  have iB' := nN _ w369174
  have w674330 : w521195 (ζ.Y X ⊞₂ w851296 W P) := nN _ (by rw [w130543, w052737, mZ]; ring)
  have w399631 : w521195 (ζ'.Y X' ⊞₂ w851296 W P) := nN _ (by rw [w130543, w575644, mZ]; ring)
  have w756327 : w521195 ((ζ.Y X ⊞₂ w851296 W P) ⊞₂ (ζ'.Y X' ⊞₂ w851296 W P)) :=
    nN _ (by rw [w130543, w130543, w130543, w052737, w575644, mZ]; ring)
  have w364289 : w521195 (J.Y U ⊞₂ w851296 W B') := nN _ (by rw [w130543, w359042, w369174]; ring)
  have w911377 : w521195 (J.Y U ⊞₂ 0) := by rw [w360789]; exact w997307
  have i0 : w521195 (0 : w.A.M.F) := nN _ (by rw [w560912.w745794])
  have w397291 : Indep (v908891 P X') B₁ := w737710.symm
  have w557081 : Indep (v908891 P X') B' := w344089.symm
  have w966260 := w986775 (W := W) w397291 w674330 w399631 w756327 (w849039.w005887 w566243 w677990) (w849039.w005887 w208172 w677990) w690815 w690815
  have N2 := (w986775 (W := W) w397291 w748856 iZ w674330 w566243 w677990 w690815 (v887503.w918122 B₁)).2.2
  have w447294 := w986775 (W := W) w144009 w997307 iB' w364289 w990120 w853104 (v887503.w918122 P) w568150
  have w677466 := (w986775 (W := W) w557081 w821881 iZ w399631 w208172 w677990 w515200 (v887503.w918122 B')).2.2
  have w502376 := (w986775 (W := W) w557081 w821881 iZ w399631 w208172 w677990 (v887503.w918122 B') w515200).2.2
  have w891153 := (w986775 (W := W) w397291 w821881 iZ w399631 w208172 w677990 (v887503.w918122 B₁) w690815).2.2
  have w927262 := (w986775 (W := W) w129980 w997307 i0 w911377 (J.fix U w492985) (v887503.w918122 U) (v887503.w918122 P) w568150).2.1
  simp only [w360789, w305512] at N2 w447294 w677466 w502376 w891153 w927262
  rw [dist_self] at w966260
  have w988594 : w530770 (J.Y U) (w851296 W P) = 0 := by rw [w927262, w468558, w087532]; ring
  have w112325 : w530770 (J.Y U) (w851296 W B' ⊞₂ w851296 W P) = w530770 (J.Y U) (w851296 W B') := by
    rw [w447294.2.1, w468558]; ring
  have w108903 := J.w099495 w w492985
  have w815212 := J.w847700 w w492985
  have w357060 := hζ.w803044 X w651203
  have w915085 := hζ'.w803044 X' hX'
  have w941877 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) w879478
  have w829505 : 2 * √sc.T ≤ 2 * √(2 * sc.T) := by gcongr; linarith
  have w886000 : (2 * √(2 * sc.T)) ^ 2 = 8 * sc.T := by rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
  have hJ2 : w225675 (J.Y U) ^ 2 ≤ 4 * sc.T := by
    have := pow_le_pow_left₀ (w603083 _) w815212 2
    rw [mul_pow, Real.sq_sqrt w404670.le] at this
    linarith
  have w273250 : w225675 (J.Y U) ≤ 2 * √(2 * sc.T) := w815212.trans w829505
  have w443280 : w225675 (ζ.Y X) ≤ 2 * √(2 * sc.T) := by
    have : w225675 (ζ.Y X) ^ 2 ≤ (2 * √(2 * sc.T)) ^ 2 := by
      rw [w886000]
      have a1 := abs_le.1 w108903
      have a2 := abs_le.1 w357060
      linarith
    exact (pow_le_pow_iff_left₀ (w603083 _) (by positivity) two_ne_zero).1 this
  have w010473 : w225675 (ζ'.Y X') ≤ 2 * √(2 * sc.T) := by
    have : w225675 (ζ'.Y X') ^ 2 ≤ (2 * √(2 * sc.T)) ^ 2 := by
      rw [w886000]
      have a1 := abs_le.1 w108903
      have a2 := abs_le.1 w915085
      linarith
    exact (pow_le_pow_iff_left₀ (w603083 _) (by positivity) two_ne_zero).1 this
  have hn1 : |w225675 (J.Y U) ^ 2 - w225675 (ζ.Y X) ^ 2| ≤ 2 / sc.T := by
    have a1 := abs_le.1 w108903
    have a2 := abs_le.1 w357060
    have w791868 : 2 / sc.T = 1 / sc.T + 1 / sc.T := by ring
    rw [abs_le, w791868]
    constructor <;> linarith
  have hn2 : |w225675 (J.Y U) ^ 2 - w225675 (ζ'.Y X') ^ 2| ≤ 2 / sc.T := by
    have a1 := abs_le.1 w108903
    have a2 := abs_le.1 w915085
    have w791868 : 2 / sc.T = 1 / sc.T + 1 / sc.T := by ring
    rw [abs_le, w791868]
    constructor <;> linarith
  have w106632 : ∀ V : w131897 → ZMod Q, Loc V → H V ≤ 2 * sc.T := fun V hV =>
    (w357961.w075803.w110713.w093035 hV).trans (by rw [ZMod.card]; linarith)
  have w588463 := w920300.v476208.w244265 W w255498.1 w651203.1 w410574 w359042 w052737 w748856 (ζ.fix X w651203) (w106632 B₁ w255498.1) w273250 w443280 h1 hn1
  have w678882 := w920300.v476208.w244265 W w675061.1 hX'.1 w826252 w359042 w575644 w821881 (ζ'.fix X' hX') (w106632 B' w675061.1) w273250 w010473
    h2 hn2
  have w851800 := (w878789 (W := W) w130188).1
  have w892695 := (w878789 (W := W) w987637).1
  have w926157 : w369767 (v908891 B' P) := (w250976).2 ⟨w675061, hP, w987637⟩
  have w324748 : w369767 (v908891 B₁ P) := (w250976).2 ⟨w255498, hP, w130188⟩
  have w509288 : ∀ V : w131897 → ZMod Q, Loc (v908891 V P) → w225675 (w851296 W (v908891 V P)) ≤ √sc.T := by
    intro V hV
    rw [Real.le_sqrt (w603083 _) w404670.le, w761826 hV]
    exact (w357961.w075803.w110713.w093035 hV).trans w463900
  have w462047 : w225675 (w851296 W B₁ ⊞₂ w851296 W P) ≤ √sc.T := by rw [← w851800]; exact w509288 B₁ w324748.1
  have w715728 : w225675 (w851296 W B' ⊞₂ w851296 W P) ≤ √sc.T := by rw [← w892695]; exact w509288 B' w926157.1
  have w764592 := w185687 (J.Y U) (w851296 W B₁ ⊞₂ w851296 W P) (w851296 W B' ⊞₂ w851296 W P)
  have hΔ : w530770 (J.Y U) (w851296 W B₁ ⊞₂ w851296 W P) - w530770 (J.Y U) (w851296 W B' ⊞₂ w851296 W P) ≤ δ * (6 * √sc.T) := by
    have hfac : 2 * w225675 (J.Y U) + w225675 (w851296 W B₁ ⊞₂ w851296 W P) + w225675 (w851296 W B' ⊞₂ w851296 W P) ≤ 6 * √sc.T := by
      linarith
    have w737676 : 0 ≤ 2 * w225675 (J.Y U) + w225675 (w851296 W B₁ ⊞₂ w851296 W P) + w225675 (w851296 W B' ⊞₂ w851296 W P) := by
      have := w603083 (J.Y U)
      have := w603083 (w851296 W B₁ ⊞₂ w851296 W P)
      have := w603083 (w851296 W B' ⊞₂ w851296 W P)
      linarith
    exact w764592.trans (mul_le_mul hδ hfac w737676 w522544)
  have hreg := w592807 (J.Y U) (w851296 W B₁) (w851296 W P)
  have w563620 := abs_le.1 w588463
  have w835081 := abs_le.1 w678882
  have w367731 : dist ((J.Y U ⊞₂ w851296 W B₁) ⊞₂ w851296 W P) (J.Y U ⊞₂ (w851296 W B₁ ⊞₂ w851296 W P)) ^ 2 ≤
      2 * (2 * ((2 / sc.T + 1 / sc.T * (6 * √(2 * sc.T) + 1 / sc.T)) / 2) + δ * (6 * √sc.T)) := by
    rw [w112325] at hΔ
    linarith [w563620.1, w835081.2, w988594]
  have hr : dist ((J.Y U ⊞₂ w851296 W B₁) ⊞₂ w851296 W P) (J.Y U ⊞₂ (w851296 W B₁ ⊞₂ w851296 W P)) ≤
      √(2 * (2 * ((2 / sc.T + 1 / sc.T * (6 * √(2 * sc.T) + 1 / sc.T)) / 2) + δ * (6 * √sc.T))) :=
    (le_abs_self _).trans (Real.abs_le_sqrt w367731)
  have w435861 : dist ((ζ.Y X ⊞₂ w851296 W B₁) ⊞₂ w851296 W P) ((J.Y U ⊞₂ w851296 W B₁) ⊞₂ w851296 W P) ≤ 1 / sc.T := by
    refine (w933315 _ _ _ _).trans ?_
    rw [dist_self, add_zero, dist_comm]
    exact h1
  have w372944 : dist (J.Y U ⊞₂ (w851296 W B₁ ⊞₂ w851296 W P)) (J.Y U ⊞₂ (w851296 W B' ⊞₂ w851296 W P)) ≤ δ := by
    refine (w933315 _ _ _ _).trans ?_
    rw [dist_self, zero_add]
    exact hδ
  have w074245 : dist ((J.Y U ⊞₂ w851296 W B') ⊞₂ w851296 W P) ((ζ'.Y X' ⊞₂ w851296 W B') ⊞₂ w851296 W P) ≤ 1 / sc.T := by
    refine (w933315 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h2
  have w199755 : dist ((ζ'.Y X' ⊞₂ w851296 W P) ⊞₂ w851296 W B') ((ζ'.Y X' ⊞₂ w851296 W P) ⊞₂ w851296 W B₁) ≤ δ := by
    rw [← w502376, ← w891153]
    refine (w933315 _ _ _ _).trans ?_
    rw [dist_self, zero_add, w661912 (w851296 W P) (w851296 W B'), w661912 (w851296 W P) (w851296 W B₁), dist_comm]
    exact hδ
  have w446516 : dist ((ζ.Y X ⊞₂ w851296 W P) ⊞₂ w851296 W B₁) ((ζ'.Y X' ⊞₂ w851296 W P) ⊞₂ w851296 W B₁) ≤
      2 / sc.T + 2 * δ +
        √(2 * (2 * ((2 / sc.T + 1 / sc.T * (6 * √(2 * sc.T) + 1 / sc.T)) / 2) + δ * (6 * √sc.T))) := by
    rw [← N2]
    have t1 := dist_triangle ((ζ.Y X ⊞₂ w851296 W B₁) ⊞₂ w851296 W P) ((J.Y U ⊞₂ w851296 W B₁) ⊞₂ w851296 W P)
      ((ζ'.Y X' ⊞₂ w851296 W P) ⊞₂ w851296 W B₁)
    have t2 := dist_triangle ((J.Y U ⊞₂ w851296 W B₁) ⊞₂ w851296 W P) (J.Y U ⊞₂ (w851296 W B₁ ⊞₂ w851296 W P))
      ((ζ'.Y X' ⊞₂ w851296 W P) ⊞₂ w851296 W B₁)
    have w823203 := dist_triangle (J.Y U ⊞₂ (w851296 W B₁ ⊞₂ w851296 W P)) (J.Y U ⊞₂ (w851296 W B' ⊞₂ w851296 W P))
      ((ζ'.Y X' ⊞₂ w851296 W P) ⊞₂ w851296 W B₁)
    have w748634 := dist_triangle ((J.Y U ⊞₂ w851296 W B') ⊞₂ w851296 W P) ((ζ'.Y X' ⊞₂ w851296 W B') ⊞₂ w851296 W P)
      ((ζ'.Y X' ⊞₂ w851296 W P) ⊞₂ w851296 W B₁)
    rw [w447294.2.2] at w823203 w372944
    rw [w677466] at w748634 w074245
    rw [show 2 / sc.T + 2 * δ = 1 / sc.T + δ + 1 / sc.T + δ by ring]
    linarith
  have hd := dist_nonneg (x := ζ.Y X ⊞₂ w851296 W P) (y := ζ'.Y X' ⊞₂ w851296 W P)
  have hd' := dist_nonneg (x := (ζ.Y X ⊞₂ w851296 W P) ⊞₂ w851296 W B₁) (y := (ζ'.Y X' ⊞₂ w851296 W P) ⊞₂ w851296 W B₁)
  have hsq : dist (ζ.Y X ⊞₂ w851296 W P) (ζ'.Y X' ⊞₂ w851296 W P) ^ 2 ≤
      dist ((ζ.Y X ⊞₂ w851296 W P) ⊞₂ w851296 W B₁) ((ζ'.Y X' ⊞₂ w851296 W P) ⊞₂ w851296 W B₁) ^ 2 := by
    exact le_of_eq (by rw [w966260.1]; ring)
  exact ((pow_le_pow_iff_left₀ hd hd' two_ne_zero).1 hsq).trans w446516

end w920300.w648824.w678941
