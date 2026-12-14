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

theorem high {lam η : ℝ} {T : v298554 W n lam η} {yh : (w131897 → ZMod (p ^ n)) → W.M.F} (hy : Eqv yh)
    {c : ℝ≥0} (hc : lam ≤ c)
    {δ₁ δ₂ D ν : ℝ} (up : w838105 δ₁ yh fun E => lam.toNNReal • w851296 W E)
    (w443008 : ∀ E E', w369767 (v908891 E E') →
      dist (c • T.G j E' ⊞₂ yh (v642264 E E' p)) (c • T.G j E' ⊞₂ yh E) ≤ δ₂)
    (hD : ∀ E E' : w131897 → ZMod (p ^ n), w369767 E → w369767 E' →
      w225675 (lam.toNNReal • w851296 W E ⊞₂ c • T.G j E') ≤ D)
    (hν : ∀ E, w369767 E → w225675 (w962033 (yh E)) ≤ ν) :
    w838105 (δ₁ + 2 * δ₂ + 2 * √(2 * D * ν)) yh fun E => lam.toNNReal • T.f j E := by
  intro E E' hu
  beta_reduce
  obtain ⟨w087680, w143549, w537415⟩ := w250976.1 hu
  obtain ⟨E'', w556292, i''⟩ := w264918 (ZMod (p ^ n)) hu.1
  have i₁ := w257808 i'' w537415
  have w305762 := w667195 i'' (w918754 _ _)
  obtain ⟨w977210, iL⟩ : w369767 (v642264 E' E'' p) ∧ Indep (v642264 E' E'' p) (v908891 E'' E) :=
    shift (f := fun ω => ((p : ℤ) : ZMod (p ^ n)) * E'' ω) w143549 i₁ (by w539688)
  have w661457 := w667195 iL (w918754 _ _)
  have i₂ := w257808 i₁ w305762
  have i₃ := w257808 iL w305762
  obtain ⟨w871664, iA⟩ := shift w087680 i₂ (w918754 E' E'')
  obtain ⟨w918499, w571457⟩ := shift w087680 i₃ (w918754 (v642264 E' E'' p) E'')
  have w165667 : w704569 (v908891 (v642264 E' E'' p) E'') (v908891 E' E'') := fun ω ω' e => by
    simp only [v908891, Prod.mk.injEq] at e ⊢
    simp [v642264, e.1, e.2]
  have w816853 := w667195 iA w165667
  have w365380 := w257808 (w257808 w816853 w661457) (w667195 w816853 (w918754 _ _))
  have w769371 := w257808 (w257808 w571457 w661457) (w667195 w571457 (w918754 _ _))
  have w131807 := w667195 (w257808 w571457 w661457) (w810160 (w240671 _ _) (w918754 _ _))
  have w392112 := w667195 (w257808 i₃ w661457) (w810160 (w240671 _ _) (w918754 _ _))
  have w824006 := (w386961 (W := W) w977210.1).smul lam.toNNReal
  have w228972 := T.w907751 j hj.le
  have w043592 := (w228972.w252960 _ w556292).smul c
  have w588463 : ∀ A, w369767 A → Indep (v642264 E' E'' p) (v908891 E'' A) →
      lam.toNNReal • w851296 W (v642264 E' E'' p) ⊞₂ (c • T.G j E'' ⊞₂ yh A) =
        (lam.toNNReal • w851296 W (v642264 E' E'' p) ⊞₂ c • T.G j E'') ⊞₂ yh A := fun A w871664 hi =>
    (w408906 hi w824006 (w979112 (w866599 w977210.1) _) (w630077 w228972.eqv w556292 (w918754 _ _) c)
      ((hy.v062926 w871664).mono (w240671 _ _))).2
  have w678882 : ∀ A, w369767 A → Indep E'' (v908891 (v642264 E' E'' p) A) →
      c • T.G j E'' ⊞₂ (yh A ⊞₂ lam.toNNReal • w851296 W (v642264 E' E'' p)) =
        (lam.toNNReal • w851296 W (v642264 E' E'' p) ⊞₂ c • T.G j E'') ⊞₂ yh A := fun A w871664 hi => by
    rw [w661912 (yh A), (w408906 hi w043592 (w630077 w228972.eqv w556292 (w656511 _) c)
      (w979112 ((w866599 w977210.1).mono (w918754 _ _)) _) ((hy.v062926 w871664).mono (w240671 _ _))).2,
      w661912 (c • T.G j E'')]
  have line := T.w557169 j hj c hc E' E'' (w291054 w143549 w556292 (w667195 i₁ (w918754 _ _)))
  have fx := w005887 (w979112 ((w866599 w977210.1).mono (w161581 (w918754 _ _) w165667)) lam.toNNReal)
      (w630077 w228972.eqv w556292 (w240671 _ _) c)
  have w733626 := (w025576 w661457 w824006 (w979112 (w866599 w977210.1) _)
    (w630077 w228972.eqv w556292 (w656511 _) c)).2 w043592
  have w086941 : w521195 (w831599 E' (lam.toNNReal • w851296 W (v642264 E' E'' p) ⊞₂ c • T.G j E'')) := by
    rw [line]; exact ((T.w628497 j hj).w252960 _ w143549).smul _
  have proj : ∀ A, w369767 A → Indep (v908891 E' E'') A →
      dist (w831599 (v908891 E' A) ((lam.toNNReal • w851296 W (v642264 E' E'' p) ⊞₂ c • T.G j E'') ⊞₂ yh A))
        (lam.toNNReal • T.f j E' ⊞₂ yh A) ≤ √(2 * D * ν) := fun A w871664 hi => by
    have := w882685 (D := D) (ν := ν) hi (w918754 E' E'') (w656511 A) fx
      (hy.v062926 w871664) w733626 w086941
      (hD _ _ w977210 w556292) (by rw [w845051 (hy.v062926 w871664)]; exact hν A w871664)
    rwa [line, w845051 (hy.v062926 w871664)] at this
  have part : w704569 (v908891 E' E) (v908891 E' fun ω => E ω + E' ω) := fun ω ω' e => by
    simp only [v908891, Prod.mk.injEq] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  have d₁ := proj _ w871664 iA.symm
  rw [w542026 (by w539688) part] at d₁
  have d₂ := proj E w087680 i₂.symm
  have hδ₂ := dist_nonneg.trans (w443008 E E'' (w291054 w087680 w556292 w305762.symm))
  rw [w661912 (yh _), w661912 (yh E)]
  refine (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add ((dist_comm _ _).trans_le d₁)
    ((w207485 (v908891 E' E) _ _).trans (?_ : _ ≤ δ₁ + δ₂))) d₂).trans (by linarith))
  have w387220 : v642264 (fun ω => E ω + E' ω) E'' p = fun ω => E ω + v642264 E' E'' p ω :=
    funext fun ω => by simp only [v642264]; ring
  have w191004 := w443008 _ _ (w291054 w871664 w556292 (w667195 iA (w240671 _ _)))
  rw [w387220] at w191004
  have w860810 := up E (v642264 E' E'' p) (w291054 w087680 w977210 (w667195 i₃ (w918754 _ _)))
  rw [← w588463 _ w871664 w365380, ← w678882 E w087680 w392112]
  exact (dist_triangle _ _ _).trans ((add_le_add
    ((w478103 _ _ _).trans ((dist_comm _ _).trans_le w191004))
    (show _ ≤ δ₁ by rw [w588463 _ w918499 w769371, ← w678882 _ w918499 w131807]; exact (w478103 _ _ _).trans w860810)).trans
      (by linarith))

variable {s : Sc} {C₀ : ℕ} (h : v037641 s n C₀ p) {T : v298554 W n s.lam s.v066965} {q : ℕ} [NeZero q] {δ : ℝ}
  {yo : (w131897 → ZMod q) → W.M.F} (hS : w681938 T j δ yo) {ρ : ℝ≥0}
include h hS

theorem low (w158248 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hρ : 1 ≤ ρ) {D ν : ℝ}
    (hD : ∀ E E' : w131897 → ZMod (p ^ n), w369767 E → w369767 E' → w225675 (ρ • T.q j E ⊞₂ s.w900349 • w851296 W E') ≤ D)
    (hν : ∀ E : w131897 → ZMod (p ^ n), w369767 E → w225675 (w962033 (w654339 s.w900349 ρ yo E)) ≤ ν) :
    w838105 (ρ * (δ + 1) + 2 * (√(2 * D * ν) + √(s.lam ^ 2 / ρ)))
      (fun E => s.w900349 • T.G (j + 1) E) (w654339 s.w900349 ρ yo) := by
  intro A B hu
  simp only [Sc.w900349] at hD hν ⊢
  obtain ⟨w871664, w918499, w773620⟩ := w250976.1 hu
  obtain ⟨W', w406260, w990987⟩ := w264918 (ZMod q) hu.1
  obtain ⟨C₀, w259060, iC⟩ := w264918 (ZMod (p ^ n)) (w406260.1.v908891 hu.1)
  have w265623 : Indep W' B := w667195 w990987 (w240671 _ _)
  have w275999 := w447101 (V := w136914 B) w406260 w265623 (by w539688)
  have w340402 := w291054 w275999.1 w918499 w275999.2
  have w816853 := w257808 (w667195 w990987 (w810160 (w240671 _ _) (w918754 _ _))) w773620.symm
  obtain ⟨uS, w609057⟩ := shift w871664 w816853 (w240671 W' B)
  obtain ⟨w384214, w253077⟩ := shift (f := fun ω => ((v156606 W' (w136914 B) ω).val - B ω : ZMod (p ^ n))) w259060 iC
    fun ω ω' e => by simp only [v908891, Prod.mk.injEq] at e; simp only [v156606, w136914, e.1, e.2.2]
  obtain ⟨w656764, -⟩ := shift (f := fun ω => ((W' ω).val : ZMod (p ^ n))) w259060
    (w667195 iC (w918754 _ _)) fun ω ω' e => by simp only [e]
  have base : ∀ {A' C' : w131897 → ZMod (p ^ n)}, Indep C' (v908891 A' (v908891 W' B)) → Indep A' (v908891 W' B) →
      Indep (v908891 A' C') (v908891 W' B) := fun h h' =>
    w838602 (h.v084743 h').1 (w810160 (w240671 _ _) (w918754 _ _))
  have b₀ := base (w667195 iC (by w539688)) w816853
  have b₁ := base (w667195 w253077 (by w539688)) w609057
  have w544947 := T.w196907 j hj ρ hρ
  have w745872 := T.w146884 j hj
  have side : ∀ A' C', w369767 A' → w369767 C' → Indep A' C' → Indep (v908891 A' C') (v908891 W' B) →
      dist (v551651 W s.lam.toNNReal (fun E' => ρ • T.q j E') A' ⊞₂ w654339 s.lam.toNNReal ρ yo B)
        (w831599 (v908891 A' B) ((ρ • T.q j C' ⊞₂ s.lam.toNNReal • w851296 W fun ω => A' ω + C' ω) ⊞₂
          w916375 s.lam.toNNReal ρ yo (v156606 W' (w136914 B)) B)) ≤
          √(2 * D * ν) := fun A' C' w318793 w587541 w901435 b => by
    obtain ⟨w302286, w340177⟩ := shift w318793 w901435 (w656511 C')
    have w246276 := w295944 (w315389 w745872.eqv ρ) s.lam.toNNReal (w291054 w318793 w587541 w901435)
    have := w882685 (D := D) (ν := ν) (w667195 b (by w539688))
      (w918754 A' C') (w240671 _ B)
      (w005887 (w630077 w745872.eqv w587541 (w240671 _ _) ρ) (w630077 w401404 w302286 (by w539688) _))
      (w590803 _ ρ hS.eqv w340402) ((w025576 w340177.symm ((w745872.w252960 _ w587541).smul ρ)
        (w630077 w745872.eqv w587541 (w656511 _) ρ) (w630077 w401404 w302286 (w656511 _) _)).2
          ((w386961 w302286.1).smul _))
      (by have := (w544947 A' w318793).1; rwa [w246276] at this) (hD _ _ w587541 w302286)
      (by have := hν B w918499; rwa [w306526 _ ρ hS.eqv w340402] at this)
    rw [dist_comm, w246276, w306526 _ ρ hS.eqv w340402]
    exact this
  have d₀ := side A C₀ w871664 w259060 (w667195 iC (by w539688)).symm b₀
  have d₁ := side _ _ uS w384214 (w667195 w253077 (by w539688)).symm b₁
  rw [w542026 (Z := v908891 (fun ω => A ω + B ω) B) (Z' := v908891 A B) (by w539688) (fun ω ω' e => by
    simp only [v908891, Prod.mk.injEq] at e ⊢
    exact ⟨by simpa [e.2] using e.1, e.2⟩)] at d₁
  have w154686 : ∀ A' C', w369767 A' → w369767 C' → Indep A' C' →
      Indep (v908891 A' C') (v908891 W' B) →
      (ρ • T.q j C' ⊞₂ s.lam.toNNReal • w851296 W fun ω => A' ω + C' ω) ⊞₂
          w916375 s.lam.toNNReal ρ yo (v156606 W' (w136914 B)) B =
        ρ • (T.q j C' ⊞₂ yo W') ⊞₂
          s.lam.toNNReal • w851296 W (v908891 (fun ω => A' ω + C' ω) (v156606 W' (w136914 B))) :=
      fun A' C' w318793 w587541 w901435 b => by
    obtain ⟨w302286, w340177⟩ := shift w318793 w901435 (w656511 C')
    have i := w667195 (w838602 b
      (by w539688 : w704569 (v908891 C' fun ω => A' ω + C' ω) (v908891 A' C')))
      (by w539688 : w704569 (v908891 W' (v156606 W' (w136914 B))) (v908891 W' B))
    have hW : v156606 (v156606 W' (w136914 B)) (fun ω => -w136914 B ω) = W' :=
      funext fun ω => by simp only [v156606]; push_cast; ring
    rw [w916375, hW, ← (w986775 i ((w745872.w252960 _ w587541).smul ρ) ((w386961 w302286.1).smul _)
      ((w025576 w340177.symm ((w745872.w252960 _ w587541).smul ρ) (w630077 w745872.eqv w587541 (w656511 _) ρ)
        (w630077 w401404 w302286 (w656511 _) _)).2 ((w386961 w302286.1).smul _))
      (w630077 w745872.eqv w587541 (w918754 _ _) ρ) (w630077 w401404 w302286 (w240671 _ _) _)
      (w630077 hS.eqv w406260 (w918754 _ _) ρ) (w630077 w401404 w275999.1 (w240671 _ _) _)).2.2,
      ← w658576, ← w658576,
      ← (w878789 (w667195 (w838602 i (w240671 _ _)) (w240671 _ _))).1]
  have hF : w851296 W (v908891 (fun ω => A ω + B ω + (C₀ ω + ((v156606 W' (w136914 B) ω).val - B ω : ZMod (p ^ n))))
      (v156606 W' (w136914 B))) =
      w851296 W (v908891 (fun ω => A ω + C₀ ω) (v156606 W' (w136914 B))) := by
    refine w715882 (fun ω ω' e => ?_) (fun ω ω' e => ?_) <;>
      simp only [v908891, Prod.mk.injEq] at e ⊢ <;> refine ⟨?_, e.2⟩
    · linear_combination e.1 + congrArg (fun x : ZMod q => (x.val : ZMod (p ^ n))) e.2
    · linear_combination e.1 - congrArg (fun x : ZMod q => (x.val : ZMod (p ^ n))) e.2
  have core := (w207485 (v908891 A B) _ _).trans_eq (congrArg₂ dist
    (w154686 _ _ uS w384214 (w667195 w253077 (by w539688)).symm b₁)
    (w154686 A C₀ w871664 w259060 (w667195 iC (by w539688)).symm b₀))
  rw [hF] at core
  have w962180 := w305471 (by linarith [h.w144903]) h.w746282 w745872.eqv (v171196.1 (T.w213170 j hj)) w384214 w656764
    ((w344807 (B := fun ω => w136914 (v156606 W' (w136914 B)) ω ≠ w136914 W' ω + w136914 B ω) fun ω w713276 heq => w713276 (by
      have := congrArg (fun z : ℤ => (z : ZMod (p ^ n))) heq
      simp only [w136914, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] at this
      beta_reduce
      linear_combination this)).trans
      ((w401992 (V := w136914 B) w406260 (w667195 w265623 (by w539688)) (m := (p : ℝ) ^ n)
        fun ω => by exact_mod_cast w564940 B ω).trans (w158248.trans
        (pow_le_pow_of_le_one (inv_nonneg.2 (by linarith [h.w144903]))
          (inv_le_one_of_one_le₀ (by linarith [h.w144903])) (by norm_num)))))
  have kw := h.w241360 h.w892923.2
  have w604354 : _ ≤ δ + 1 := ((dist_triangle _ _ _).trans (add_le_add
    ((w834225 _ _ (yo W')).trans w962180)
    (hS.w807418 W' w406260 C₀ w259060 (w667195 iC (w918754 _ _))))).trans (by linarith)
  have g₁ := Real.le_sqrt_of_sq_le (w544947 _ uS).2
  have g₀ := Real.le_sqrt_of_sq_le (w544947 A w871664).2
  rw [dist_comm] at g₁ d₀
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add ((w834225 _ _ _).trans g₁)
    ((dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add d₁
      (core.trans ((w834225 _ _ _).trans
      ((w903466.v039638 _ _ _).trans_le (mul_le_mul_of_nonneg_left w604354 ρ.coe_nonneg))))) d₀)))
        ((w834225 _ _ _).trans g₀)).trans_eq (by ring))

theorem w622592 (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {m : ℝ}
    (hP : w286200 T j δ m yo)
    {q' : ℕ} [NeZero q'] (hm : (p : ℝ) ^ n ≤ m) (hm' : (q' : ℝ) ≤ m)
    {X : w131897 → ZMod q} {X' : w131897 → ZMod q'} {E : w131897 → ZMod (p ^ n)}
    (w275999 : w369767 X) (w087680 : w369767 E) (hi : Indep X (v908891 E X'))
    (hat : v780494 (fun ω => E ω ≠ w398963 _ (w136914 X') ω) ≤ s.J⁻¹ ^ 3) :
    dist (w831599 X' (ρ • yo X ⊞₂ s.w900349 • w851296 W (v156606 X (w136914 X')))) (w654339 s.w900349 ρ yo E) ≤
      ρ * (3 * δ + 1) := by
  obtain ⟨w292639, iY⟩ := w447101 (V := w136914 X') w275999 hi (by w539688)
  have w467934 := w291054 w292639 w087680 (w667195 iY (w918754 _ _))
  rw [w306526 s.w900349 ρ hS.eqv w467934, ← w195297 iY (w918754 E X') (w590803 s.w900349 ρ hS.eqv w467934), w916375,
    ← w195297 hi (w240671 E X') (w005887 (w630077 hS.eqv w275999 (w918754 _ _) ρ)
      (w630077 w401404 w292639 (by w539688) s.w900349))]
  refine (w207485 _ _ _).trans ((w834225 _ _ _).trans ?_)
  rw [w903466.v039638]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  rw [show v156606 (v156606 X (w136914 X')) (fun ω => -w136914 E ω) =
    v156606 X (fun ω => w136914 X' ω - w136914 E ω) from funext fun ω => by simp only [v156606]; push_cast; ring]
  have w443008 := hP.one X (fun ω => w136914 X' ω - w136914 (w398963 (p ^ n) (w136914 X')) ω) w275999
    (w667195 hi (by w539688)) fun ω => by
    have h₁ : (w136914 (w398963 (p ^ n) (w136914 X')) ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast w413338 _ ω
    refine ⟨(pow_dvd_pow _ hj).trans ?_, ?_⟩
    · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, w009770]
      simp [w398963]
    · rw [Int.cast_sub, abs_le]
      constructor <;> linarith [w413338 X' ω, w675263 (w398963 (p ^ n) (w136914 X')) ω, w675263 X' ω]
  have w962180 := w305471 (by linarith [h.w144903]) hq hS.eqv hS.up
    (w447101 (V := (fun ω => w136914 X' ω - w136914 (w398963 (p ^ n) (w136914 X')) ω)) w275999 hi (by w539688)).1
    (w447101 (V := (fun ω => w136914 X' ω - w136914 E ω)) w275999 hi (by w539688)).1
    ((w344807 fun ω w713276 heq => w713276 (by simp only [v156606, w136914, heq])).trans hat)
  have kw := h.w241360 h.w892923.2
  have := dist_triangle (yo X) (yo (v156606 X (fun ω => w136914 X' ω - w136914 (w398963 (p ^ n) (w136914 X')) ω)))
    (yo (v156606 X (fun ω => w136914 X' ω - w136914 E ω)))
  rw [dist_comm] at w443008
  linarith

end w357961.w080701.w181844
