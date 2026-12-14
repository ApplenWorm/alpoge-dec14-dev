module

public import P.M65529

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.w181844
open w903466

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {n j : ℕ} (hj : j < n)
include hj

theorem high {lam η : ℝ} {T : v298554 W n lam η} {yh : (w131897 → ZMod (p ^ n)) → W.M.F} (hy : Eqv yh) {c : ℝ≥0}
    (hc : lam ≤ c) {δ₁ δ₂ D ν : ℝ} (up : w838105 δ₁ yh fun E => lam.toNNReal • w851296 W E)
    (w443008 : ∀ E E', w369767 (v908891 E E') → dist (c • T.G j E' ⊞₂ yh (v642264 E E' p)) (c • T.G j E' ⊞₂ yh E) ≤ δ₂)
    (hD : ∀ E E' : w131897 → ZMod (p ^ n), w369767 E → w369767 E' → w225675 (lam.toNNReal • w851296 W E ⊞₂ c • T.G j E') ≤ D)
    (hν : ∀ E, w369767 E → w225675 (w962033 (yh E)) ≤ ν) :
    w838105 (δ₁ + 2 * δ₂ + 2 * √(2 * D * ν)) yh fun E => lam.toNNReal • T.f j E := fun E E₀ hu => by
  obtain ⟨w087680, w472889, w680519⟩ := w250976.1 hu
  obtain ⟨w384364, w076732, w015061⟩ := w264918 (ZMod (p ^ n)) hu.1
  obtain ⟨E', w143549, w833858⟩ := w264918 (ZMod (p ^ n)) (hu.1.v908891 w076732.1)
  have i₀ : Indep E₀ w384364 := (w667195 w015061 (w240671 _ _)).symm
  have fL : ∀ A B : w131897 → ZMod (p ^ n), w704569 (v642264 A B p) (v908891 A B) := fun A B => by unfold v642264; w539688
  obtain ⟨w931784, w872934⟩ : w369767 (v642264 E₀ w384364 p) ∧ Indep (v642264 E₀ w384364 p) w384364 := shift w472889 i₀ (by w539688)
  set l := lam.toNNReal
  have w228972 := T.w907751 j hj.le
  have w043592 : ∀ {L}, w369767 L → w521195 (c • T.G j L) := fun hL => (w228972.w252960 _ hL).smul c
  have w605166 : ∀ {L}, w369767 L → v050344 L (c • T.G j L) := fun hL => w630077 w228972.eqv hL (w656511 _) c
  have w461042 : v050344 (v642264 E₀ w384364 p) (l • w851296 W (v642264 E₀ w384364 p)) := w979112 (w866599 w931784.1) l
  set x := l • w851296 W (v642264 E₀ w384364 p) ⊞₂ c • T.G j w384364 with hx
  have fx : v050344 (v908891 E₀ w384364) x := w005887 (w461042.mono (fL _ _)) ((w605166 w076732).mono (w240671 _ _))
  have w733626 : w521195 x := (w025576 w872934 ((w386961 w931784.1).smul l) w461042 (w605166 w076732)).2 (w043592 w076732)
  have w314734 : w831599 E₀ x = l • T.f j E₀ := T.w557169 j hj c hc E₀ w384364 (w291054 w472889 w076732 i₀)
  have step : ∀ {A A' : w131897 → ZMod (p ^ n)}, w369767 A → w369767 A' → Indep A (v908891 E₀ w384364) →
      Indep A' (v908891 (v908891 A E₀) w384364) →
      dist (w831599 (v908891 E₀ A) ((c • T.G j A' ⊞₂ yh A) ⊞₂ x)) (yh A ⊞₂ l • T.f j E₀) ≤ √(2 * D * ν) ∧
      (c • T.G j A' ⊞₂ yh (v642264 A A' p)) ⊞₂ x =
        (c • T.G j A' ⊞₂ c • T.G j w384364) ⊞₂ (yh (v642264 A A' p) ⊞₂ l • w851296 W (v642264 E₀ w384364 p)) ∧
      w369767 (v908891 (v642264 A A' p) (v642264 E₀ w384364 p)) := fun {A A'} w871664 w318793 iA w816853 => by
    have w971534 : v050344 (v908891 (v908891 A E₀) w384364) (yh A) := (hy.v062926 w871664).mono (by w539688)
    have fx' : v050344 (v908891 (v908891 A E₀) w384364) x := fx.mono (by w539688)
    obtain ⟨w977210, iL⟩ : w369767 (v908891 (v642264 A A' p) (v642264 E₀ w384364 p)) ∧ Indep (v908891 (v642264 A A' p) (v642264 E₀ w384364 p)) (v908891 A' w384364) :=
      shift (f := fun ω => (((p : ℤ) : ZMod (p ^ n)) * A' ω, ((p : ℤ) : ZMod (p ^ n)) * w384364 ω))
        (w291054 w871664 w472889 (w667195 iA (w918754 _ _))) (w816853.v084743 (iA.v084743 i₀).1).2 (by w539688)
    refine ⟨?_, ?_, w977210⟩
    · rw [← (w408906 w816853 (w043592 w318793) (w605166 w318793) w971534 fx').2,
        w106827 w816853 (by w539688) (w043592 w318793) (w605166 w318793) (w005887 w971534 fx'), w661912 (yh A), w661912 (yh A), ← w314734]
      have := w882685 iA.symm (w918754 _ _) (w656511 A) fx (hy.v062926 w871664) w733626
        (w314734 ▸ ((T.w628497 j hj).w252960 _ w472889).smul l) (hD _ _ w931784 w076732) ((w845051 (hy.v062926 w871664)).symm ▸ hν A w871664)
      rwa [w845051 (hy.v062926 w871664)] at this
    · rw [hx, w661912 (l • w851296 W _)]
      exact (w986775 iL.symm (w043592 w318793) (w043592 w076732)
        ((w025576 (w667195 w816853 (w240671 _ _)) (w043592 w318793) (w605166 w318793) (w605166 w076732)).2 (w043592 w076732))
        ((w605166 w318793).mono (w918754 _ _)) ((w605166 w076732).mono (w240671 _ _))
        ((hy.v062926 (w250976.1 w977210).1).mono (w918754 _ _)) (w461042.mono (w240671 _ _))).2.2
  have w070530 : Indep E (v908891 E₀ w384364) := ((w667195 w015061 (by w539688 : w704569 (v908891 E₀ E) (v908891 E E₀))).v084743
    w680519.symm).1.symm.mono (w656511 _) (by w539688)
  obtain ⟨w871664, iA⟩ := shift w087680 w070530 (w918754 _ _)
  obtain ⟨w318793, w816853⟩ := shift w143549 w833858 (w240671 _ _)
  obtain ⟨a₀, b₀, w977210⟩ := step w087680 w143549 w070530 w833858
  obtain ⟨a₁, b₁, -⟩ := step w871664 w318793 iA (w667195 w816853 (by w539688))
  have w547837 := (w834225 _ _ x).trans (w443008 E E' (w291054 w087680 w143549 (w667195 w833858 (by w539688)).symm))
  have w913945 := (w834225 _ _ x).trans (w443008 _ _ (w291054 w871664 w318793 (w667195 w816853 (by w539688)).symm))
  have flat := T.w375785 j hj.le _ _ (w291054 w143549 w076732 (w667195 w833858 (w240671 _ _)))
  rw [b₀] at w547837
  rw [b₁, ← w658576, flat, w658576, show v642264 (fun ω => E ω + E₀ ω) (fun ω => E' ω + w384364 ω) p =
    fun ω => v642264 E E' p ω + v642264 E₀ w384364 p ω from funext fun ω => by simp only [v642264]; ring] at w913945
  have mid := (w478103 (c • T.G j E' ⊞₂ c • T.G j w384364) _ _).trans (up _ _ w977210)
  have w043798 := (w207485 (v908891 E₀ E) _ _).trans ((dist_triangle4 _ _ _ _).trans
    (add_le_add (add_le_add ((dist_comm _ _).trans_le w913945) mid) w547837))
  have part : w704569 (v908891 E₀ E) (v908891 E₀ fun ω => E ω + E₀ ω) := fun ω ω' e => by
    simp only [v908891, Prod.mk.injEq] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [w542026 (Z' := v908891 E₀ E) (by w539688) part, dist_comm] at a₁
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add a₁ w043798) a₀).trans_eq (by ring))

variable {s : Sc} {C₀ : ℕ} (h : v037641 s n C₀ p) {T : v298554 W n s.lam s.v066965} {q : ℕ} [NeZero q] {δ : ℝ}
  {yo : (w131897 → ZMod q) → W.M.F} (hS : w681938 T j δ yo) {ρ : ℝ≥0}
include h hS

theorem low (w158248 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hρ : 1 ≤ ρ) {D ν : ℝ}
    (hD : ∀ E E' : w131897 → ZMod (p ^ n), w369767 E → w369767 E' → w225675 (ρ • T.q j E ⊞₂ s.w900349 • w851296 W E') ≤ D)
    (hν : ∀ E : w131897 → ZMod (p ^ n), w369767 E → w225675 (w962033 (w654339 s.w900349 ρ yo E)) ≤ ν) :
    w838105 (ρ * (δ + 1) + 2 * (√(2 * D * ν) + √(s.lam ^ 2 / ρ))) (fun E => s.w900349 • T.G (j + 1) E) (w654339 s.w900349 ρ yo) :=
    fun E' E hu => by
  obtain ⟨w143549, w087680, w680519⟩ := w250976.1 hu
  obtain ⟨X, w275999, iX⟩ := w264918 (ZMod q) hu.1
  have w553957 := w291054 w275999 w087680 (w667195 iX (w240671 _ _))
  obtain ⟨B, w918499, w571457⟩ := w264918 (ZMod (p ^ n)) (w143549.1.v908891 w553957.1)
  have w228972 := T.w146884 j hj
  have w406260 := w121644 w553957
  set w847231 := v156606 X fun ω => -w136914 E ω with w133151
  have w213160 : w704569 w847231 (v908891 X E) := by rw [w133151]; w539688
  have step : ∀ {B₁ A : w131897 → ZMod (p ^ n)}, w369767 (v908891 B₁ A) → Indep (v908891 B₁ A) (v908891 X E) →
      dist (w831599 (v908891 A E) ((ρ • T.q j B₁ ⊞₂ s.w900349 • w851296 W fun ω => A ω + B₁ ω) ⊞₂ w916375 s.w900349 ρ yo X E))
        (s.w900349 • T.G (j + 1) A ⊞₂ w654339 s.w900349 ρ yo E) ≤ √(2 * D * ν) + √(s.lam ^ 2 / ρ) ∧
      (ρ • T.q j B₁ ⊞₂ s.w900349 • w851296 W fun ω => A ω + B₁ ω) ⊞₂ w916375 s.w900349 ρ yo X E =
        ρ • (T.q j B₁ ⊞₂ yo w847231) ⊞₂ s.w900349 • w851296 W (v908891 (fun ω => A ω + B₁ ω) X) := fun {B₁ A} w758919 w211639 => by
    obtain ⟨w170436, w871664, i₁⟩ := w250976.1 w758919
    obtain ⟨uS, w609057⟩ := shift w871664 i₁.symm (w656511 B₁)
    have w770535 := (w228972.w252960 _ w170436).smul ρ
    have w824006 := (w386961 (W := W) uS.1).smul s.w900349
    have w733864 : v050344 (v908891 B₁ A) (ρ • T.q j B₁) := w630077 w228972.eqv w170436 (w918754 _ _) ρ
    have w461042 : v050344 (v908891 B₁ A) (s.w900349 • w851296 W fun ω => A ω + B₁ ω) := w630077 w401404 uS (by w539688) _
    have w733626 := (w025576 w609057.symm w770535 (w630077 w228972.eqv w170436 (w656511 _) ρ) (w979112 (w866599 uS.1) s.w900349)).2 w824006
    constructor
    · have e := w295944 (w315389 w228972.eqv ρ) s.w900349 (w291054 w871664 w170436 i₁.symm)
      obtain ⟨n₄, w451989⟩ := T.w196907 j hj ρ hρ A w871664
      have e' := w306526 s.w900349 ρ hS.eqv w553957
      have := w882685 w211639 (w240671 _ _) (w240671 _ _) (w005887 w733864 w461042) (w590803 s.w900349 ρ hS.eqv w553957) w733626 (e ▸ n₄)
        (hD _ _ w170436 uS) (e' ▸ hν E w087680)
      rw [← e, ← e'] at this
      exact (dist_triangle _ _ _).trans (add_le_add this ((w834225 _ _ _).trans (Real.le_sqrt_of_sq_le w451989)))
    · rw [w916375, ← (w986775 w211639 w770535 w824006 w733626 w733864 w461042 (w630077 hS.eqv w406260 w213160 ρ)
        (w630077 w401404 w275999 (w918754 _ _) _)).2.2, (w878789 (w211639.mono (by w539688) (w918754 _ _))).1, w658576,
        w658576]
  have i₀ : Indep (v908891 B E') (v908891 X E) := (w571457.v084743 (iX.v084743 w680519).2).1
  have u₀ := w291054 w918499 w143549 (w667195 w571457 (w918754 _ _))
  obtain ⟨u₁, i₁⟩ : w369767 (v908891 (fun ω => B ω + (w398963 _ (w136914 X) ω - E ω)) fun ω => E' ω + E ω) ∧
      Indep (v908891 (fun ω => B ω + (w398963 _ (w136914 X) ω - E ω)) fun ω => E' ω + E ω) (v908891 X E) :=
    shift (f := fun ω => (w398963 _ (w136914 X) ω - E ω, E ω)) u₀ i₀ (by w539688)
  obtain ⟨a₀, b₀⟩ := step u₀ i₀
  obtain ⟨a₁, b₁⟩ := step u₁ i₁
  have w118672 : w851296 W (v908891 (fun ω => (E' ω + E ω) + (B ω + (w398963 _ (w136914 X) ω - E ω))) X) =
      w851296 W (v908891 (fun ω => E' ω + B ω) X) := by
    refine w715882 (fun ω ω' e => ?_) fun ω ω' e => ?_ <;>
      simp only [v908891, Prod.mk.injEq, w398963, w136914] at e ⊢ <;> obtain ⟨e₁, e₂⟩ := e
    · exact ⟨by rw [e₂]; linear_combination e₁, e₂⟩
    · exact ⟨by rw [e₂] at e₁; linear_combination e₁, e₂⟩
  have part : w704569 (v908891 E' E) (v908891 (fun ω => E' ω + E ω) E) := fun ω ω' e => by
    simp only [v908891, Prod.mk.injEq] at e ⊢
    exact ⟨by simpa [e.2] using e.1, e.2⟩
  have w194333 : Indep B w847231 := w667195 w571457 (w161581 w213160 (w240671 _ _))
  have w807418 := hS.w807418 w847231 w406260 B w918499 w194333
  have wrap := (w401992 w275999 (V := fun ω => -w136914 E ω) (w667195 iX (by w539688)) (m := (p : ℝ) ^ n)
    fun ω => by simpa using w564940 E ω).trans w158248
  have dq := w305471 h.w179413 h.w746282 w228972.eqv (v171196.1 (T.w213170 j hj)) (w250976.1 u₁).1
    (shift (f := fun ω => ((w847231 ω).val : ZMod (p ^ n))) w918499 w194333 (by w539688)).1
    ((w344807 fun ω w713276 hw => w713276 (by
      have := congrArg (Int.cast : ℤ → ZMod (p ^ n)) hw
      simp only [Int.cast_add, Int.cast_neg, w009770] at this
      rw [w398963, sub_eq_add_neg, ← this, w136914, Int.cast_natCast])).trans
      (wrap.trans (by linarith [h.v467792 3, h.v467792 4])))
  have w043798 : dist (ρ • (T.q j (fun ω => B ω + (w398963 _ (w136914 X) ω - E ω)) ⊞₂ yo w847231) ⊞₂
      s.w900349 • w851296 W (v908891 (fun ω => E' ω + B ω) X))
      (ρ • (T.q j B ⊞₂ yo w847231) ⊞₂ s.w900349 • w851296 W (v908891 (fun ω => E' ω + B ω) X)) ≤ ρ * (δ + 1) := by
    refine (w834225 _ _ _).trans ?_
    rw [w903466.v039638]
    refine mul_le_mul_of_nonneg_left ((dist_triangle _ _ _).trans
      ((add_le_add ((w834225 _ _ _).trans dq) w807418).trans ?_)) ρ.coe_nonneg
    linarith [h.w241360 h.w892923.2]
  rw [b₀] at a₀
  rw [b₁, w118672, w542026 (Z' := v908891 E' E) (by w539688) part, dist_comm] at a₁
  exact (dist_triangle4 _ _ _ _).trans
    ((add_le_add (add_le_add a₁ ((w207485 _ _ _).trans w043798)) a₀).trans_eq (by ring))

theorem w622592 (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {m : ℝ} (hP : w286200 T j δ m yo) {q' : ℕ} [NeZero q']
    (hm : (p : ℝ) ^ n ≤ m) (hm' : (q' : ℝ) ≤ m) {X : w131897 → ZMod q} {X' : w131897 → ZMod q'} {E : w131897 → ZMod (p ^ n)}
    (w275999 : w369767 X) (w087680 : w369767 E) (hi : Indep X (v908891 E X')) (hat : v780494 (fun ω => E ω ≠ w398963 _ (w136914 X') ω) ≤ s.J⁻¹ ^ 3) :
    dist (w831599 X' (ρ • yo X ⊞₂ s.w900349 • w851296 W (v156606 X (w136914 X')))) (w654339 s.w900349 ρ yo E) ≤ ρ * (3 * δ + 1) := by
  classical
  obtain ⟨w406260, w990987⟩ := w447101 (V := w136914 X') w275999 hi (by w539688)
  have w060147 := w291054 w406260 w087680 (w667195 w990987 (w918754 _ _))
  have w539497 : w704569 X (v908891 (v156606 X (w136914 X')) X') := fun ω ω' e => by
    simp only [v908891, Prod.mk.injEq, v156606, w136914] at e
    simpa [e.2] using e.1
  rw [w306526 s.w900349 ρ hS.eqv w060147, ← w195297 w990987 (w918754 _ _) (w590803 s.w900349 ρ hS.eqv w060147),
    ← w195297 w990987 (w240671 _ _) (w005887 (w630077 hS.eqv w275999 w539497 ρ) (w630077 w401404 w406260 (w918754 _ _) _))]
  refine (w207485 _ _ _).trans ((w834225 _ _ _).trans ?_)
  rw [w903466.v039638]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  set V : w131897 → ℤ := fun ω => if E ω = w398963 _ (w136914 X') ω then w136914 X' ω - w136914 E ω else 0 with hV
  have w249025 : w704569 V (v908891 E X') := by rw [hV]; w539688
  have one := hP.one X V w275999 (w667195 hi w249025) fun ω => by
    have h₁ : (w136914 E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast w413338 E ω
    have h₂ := w413338 X' ω
    have h₃ := w675263 E ω
    have h₄ := w675263 X' ω
    simp only [hV]
    split_ifs with e
    · refine ⟨(pow_dvd_pow _ hj).trans ?_, ?_⟩
      · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, w009770, e, w398963, sub_self]
      · rw [Int.cast_sub, abs_le]
        constructor <;> linarith
    · exact ⟨dvd_zero _, by rw [Int.cast_zero, abs_zero]; linarith⟩
  have up := w305471 h.w179413 hq hS.eqv hS.up (w447101 w275999 hi w249025).1 (w121644 w060147)
    ((w344807 fun ω w713276 e => w713276 (by simp only [v156606, hV, ite_eq_left e]; push_cast; ring)).trans hat)
  linarith [dist_triangle_left (yo X) (yo (v156606 (v156606 X (w136914 X')) fun ω => -w136914 E ω)) (yo (v156606 X V)),
    h.w241360 h.w892923.2]

end w357961.w080701.w181844
