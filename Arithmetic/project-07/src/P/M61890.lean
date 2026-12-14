module
public import P.M65529
public import P.M50171
public import P.M88361
public import P.M91534

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.w181844
variable [w439130.w181769.v080436]
open w903466
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {n j : ℕ} (hj : j < n)
include hj
variable {s : Sc} {C₀ : ℕ} (h : w439130.w181769.v037641 s n C₀ p) {T : v298554 W n s.lam (w439130.w181769.v066965 s)} {q : ℕ} [NeZero q] {δ : ℝ}
  {yo : (w131897 → ZMod q) → W.M.F} (hS : w681938 T j δ yo) {ρ : ℝ≥0}
include h hS
theorem _root_.w439130.w181769.w778792 (w158248 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hρ : 1 ≤ ρ) {D ν : ℝ}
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
theorem _root_.w439130.w181769.w622592 (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {m : ℝ} (hP : w286200 T j δ m yo) {q' : ℕ} [NeZero q']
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
