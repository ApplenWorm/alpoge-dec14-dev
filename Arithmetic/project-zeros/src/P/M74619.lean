module
public import P.M19417
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.w181844
open w903466

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {s : Sc} {n C₀ : ℕ}
  (h : v037641 s n C₀ p)

omit [NeZero p] in
theorem w454546 {Γ Δ : Type} [Fintype Γ] [AddCommGroup Γ] [Fintype Δ] {y : (w131897 → Γ) → W.M.F}
    (hy : Eqv y) (l : ℝ≥0) {E L : w131897 → Γ} {Q : w131897 → Δ} (hu : w369767 (v908891 E Q)) (hL : w369767 L)
    (hi : Indep (v908891 E Q) L) :
    w831599 L (y (fun ω => E ω - L ω) ⊞₂ l • w851296 W (v908891 E Q)) = v551651 W l y L := by
  obtain ⟨w087680, w378991, w115040⟩ := w250976.1 hu
  obtain ⟨uD, w830062⟩ := w337273 w087680 (hi.mono (w918754 E Q) (w656511 L)) (w656511 L)
  have w529005 : Indep Q (v908891 L E) := (hi.symm.v084743 w115040).1.symm
  have w900527 : w704569 (fun ω => E ω - L ω) (v908891 L E) := by w539688
  have w824767 : w521195 (l • w851296 W Q) := (w386961 w378991.1).smul l
  have w268104 : v050344 Q (l • w851296 W Q) := w979112 (w866599 w378991.1) l
  have w971534 : v050344 (v908891 L E) (y fun ω => E ω - L ω) := (hy.v062926 uD).mono w900527
  have w864189 : v050344 (v908891 L E) (l • w851296 W E) := w979112 ((w866599 w087680.1).mono (w240671 L E)) l
  have sum : (fun ω => L ω + (E ω - L ω)) = E := funext fun ω => add_sub_cancel _ _
  rw [(w878789 w115040).1, w658576, w661912 (l • w851296 W E), ← w867783 w529005 w824767 w268104 w971534 w864189,
    w106827 w529005 (w918754 L E) w824767 w268104 (w005887 w971534 w864189), w295944 hy l (w291054 hL uD w830062.symm),
    sum]

include h
omit [NeZero p] [W.IsDense] in
theorem w632034 {q m : ℕ} [NeZero q] [NeZero m] (hq : Real.log q ≤ s.J) {X : w131897 → ZMod q}
    {E : w131897 → ZMod m} {Q : w131897 → Fin (q / m)} (hX : Loc X) (hu : Loc (v908891 E Q))
    (hpr : v780494 (fun ω => w136914 X ω ≠ w136914 E ω + m * (Q ω : ℕ)) ≤ s.J⁻¹ ^ 3) :
    dist (w851296 W X) (w851296 W (v908891 E Q)) ≤ 2 * w927159 s := by
  let f : ZMod m × Fin (q / m) → ℕ := fun e => e.1.val + m * e.2
  have lt : ∀ e, f e < q := fun e => show e.1.val + m * e.2 < q by
    nlinarith [e.1.val_lt, Nat.mul_le_mul_left m e.2.isLt, Nat.mul_div_le q m]
  have u : ∀ e, f e / m = e.2 ∧ f e % m = e.1.val := fun e =>
    (Nat.div_mod_unique (NeZero.pos m)).2 ⟨rfl, e.1.val_lt⟩
  have inj : Function.Injective f := fun e e' h => Prod.ext
    (ZMod.val_injective m (by rw [← (u e).2, h, (u e').2]))
    (Fin.ext (by rw [← (u e).1, h, (u e').1]))
  let Z : w131897 → ZMod q := fun ω => (f (v908891 E Q ω) : ZMod q)
  have w118672 : w851296 W (v908891 E Q) = w851296 W Z := by
    refine w715882 (fun ω ω' e => inj ?_) (fun ω ω' e => by simp only [Z, e])
    rw [← Nat.mod_eq_of_lt (lt _), ← Nat.mod_eq_of_lt (lt (v908891 E Q ω'))]
    exact (ZMod.natCast_eq_natCast_iff' _ _ q).1 e
  have card : ∀ Y : w131897 → ZMod q, (Set.range Y).ncard ≤ q := fun Y =>
    (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp [Set.ncard_univ])
  rw [w118672]
  refine w667985 (by linarith [h.w144903]) hX (hu.comp fun e => (f e : ZMod q)) (card X) (card Z) hq
    ((w344807 fun ω w713276 heq => w713276 ?_).trans hpr)
  rw [← w009770 X ω, heq]; simp [Z, f, w136914]

theorem w803773 {T : v298554 W n s.lam s.v066965} {j : ℕ} (hj : j < n) {q : ℕ} [NeZero q]
    (hq : Real.log q ≤ s.J) (w158248 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hle : p ^ n ≤ q) {ρ : ℝ≥0}
    (hρ : 1 ≤ ρ) (w694965 : ρ ≤ s.lam)
    {X' : w131897 → ZMod q} {V : w131897 → ℤ} (hX : w369767 X') (hi : Indep X' V) {m : ℝ}
    (hm : ∀ ω, |(V ω : ℝ)| ≤ m) (w125084 : m / q ≤ s.J⁻¹ ^ 5) {X₀ L₀ : w131897 → ZMod (p ^ n)}
    (w823489 : w369767 X₀)
    (w000880 : v780494 (fun ω => X₀ ω ≠ w398963 _ (w136914 X') ω) ≤ 2 * s.J⁻¹ ^ 5) (w931784 : w369767 L₀)
    (w080451 : v780494 (fun ω => L₀ ω ≠ w398963 _ V ω) ≤ 2 * s.J⁻¹ ^ 5) :
    ∃ E₀, w648824 s E₀ (w136914 X') ∧ ∀ E, w648824 s E V →
      dist (w831599 V (ρ • T.q j E₀ ⊞₂ s.w900349 • w851296 W (v156606 X' V))) (s.w900349 • T.G (j + 1) E) ≤
        √(s.lam ^ 2 / ρ) + 3 := by
  obtain ⟨w292639, w020955⟩ := w447101 hX hi (w656511 V)
  have w249025 : w704569 (w398963 (p ^ n) V) V := by w539688
  obtain ⟨L, w977210, w379836, w066048⟩ := w477446 w020955.symm w249025 w931784
  obtain ⟨E, Q, w785166, w115040, pS⟩ := w528022 hle w292639 w379836.symm
  have w474865 : Indep (v908891 E Q) V := w115040.mono (w656511 _) (w240671 L V)
  have w087680 := (w250976.1 w785166).1
  obtain ⟨w472889, -⟩ := w337273 w087680 (w474865.mono (w918754 E Q) (w656511 V)) w249025
  obtain ⟨uD, -⟩ := w337273 w087680 (w115040.mono (w918754 E Q) (w918754 L V)) (w656511 L)
  obtain ⟨p₄, h4⟩ := h.v467792 3; obtain ⟨p₅, h5⟩ := h.v467792 4
  have w513829 := h.w179413; have hl := h.w746282
  have w258999 : v780494 (fun ω => w136914 (v156606 X' V) ω ≠ w136914 E ω + ((p ^ n : ℕ) : ℤ) * (Q ω : ℕ)) ≤ s.J⁻¹ ^ 5 :=
    pS.trans (by push_cast; exact w158248)
  have z : (((p ^ n : ℕ) : ℤ) : ZMod (p ^ n)) = 0 := by rw [Int.cast_natCast, ZMod.natCast_self]
  refine ⟨fun ω => E ω - w398963 (p ^ n) V ω, ⟨w472889, (w268309 w258999 ((w401992 hX hi hm).trans w125084)
    fun ω e₁ e₂ => not_not.2 ?_).trans (by linarith)⟩, fun w730869 w515585 => ?_⟩
  · have e : w136914 E ω = w136914 X' ω + V ω - ((p ^ n : ℕ) : ℤ) * (Q ω : ℕ) := by
      linarith [not_not.1 e₁, not_not.1 e₂]
    show E ω - ((V ω : ℤ) : ZMod (p ^ n)) = ((w136914 X' ω : ℤ) : ZMod (p ^ n))
    rw [← w009770 E ω, e]
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, z, zero_mul, sub_zero,
      add_sub_cancel_right]
  have hy : Eqv fun E' => ρ • T.q j E' := w315389 (T.w146884 j hj).eqv ρ
  have w206326 : v050344 (v908891 E Q) (s.w900349 • w851296 W (v908891 E Q)) := w979112 (w866599 w785166.1) _
  have w900527 : w704569 (fun ω => E ω - L ω) (v908891 (v908891 E Q) L) := by w539688
  have f₀ : w704569 (fun ω => E ω - w398963 (p ^ n) V ω) (v908891 (v908891 E Q) (w398963 (p ^ n) V)) := by w539688
  have w338389 := w005887 (w630077 (T.w146884 j hj).eqv uD w900527 ρ) (w206326.mono (w918754 _ L))
  have w031698 := w005887 (w630077 (T.w146884 j hj).eqv w472889 f₀ ρ)
    (w206326.mono (w918754 _ (w398963 (p ^ n) V)))
  have w049373 : w704569 (w398963 (p ^ n) V) (v908891 L V) := by w539688
  have d₂ : dist (w831599 V (ρ • T.q j (fun ω => E ω - w398963 (p ^ n) V ω) ⊞₂ s.w900349 • w851296 W (v908891 E Q)))
      (v551651 W s.w900349 (fun E' => ρ • T.q j E') L) ≤ ρ * (2 * 0 + 4 * w999028 s.v066965 s.lam * w927159 s) := by
    rw [← w454546 hy s.w900349 w785166 w977210 (w115040.mono (w656511 _) (w918754 L V)), w195297 w474865 w249025 w031698,
      ← w195297 w115040 w049373 w031698, ← w195297 w115040 (w918754 L V) w338389]
    refine (w207485 _ _ _).trans ((w834225 _ _ _).trans_eq (w903466.v039638 _ _ _) |>.trans
      (mul_le_mul_of_nonneg_left
        (w305471 w513829 hl (T.w146884 j hj).eqv (v171196.1 (T.w213170 j hj)) w472889 uD ?_) ρ.2))
    exact (w344807 fun ω hA hB => hA (by rw [hB])).trans (w066048.trans (by linarith))
  have d₃ : dist (v551651 W s.w900349 (fun E' => ρ • T.q j E') L) (s.w900349 • T.G (j + 1) L) ≤
      √(s.lam ^ 2 / ρ) := (le_abs_self _).trans (Real.abs_le_sqrt (T.w196907 j hj ρ hρ L w977210).2)
  have w738097 : v780494 (fun ω => L ω ≠ w730869 ω) ≤ s.J⁻¹ ^ 3 := (w268309 w066048 w515585.2
    fun ω e e' ne => ne ((not_not.1 e).trans (not_not.1 e').symm)).trans (by linarith)
  have w451989 := (w903466.v039638 s.w900349 (T.G (j + 1) L) (T.G (j + 1) w730869)).trans_le
    (mul_le_mul_of_nonneg_left
      (w305471 w513829 hl (T.w907751 (j + 1) hj).eqv (w877657 (T.w515524 (j + 1) hj)) w977210 w515585.1 w738097) s.w900349.2)
  have w742736 := w632034 (W := W) h hq w292639.1 w785166.1 (w258999.trans (by linarith))
  have hl₂ : 2 ≤ s.lam := by linarith [h.w571296, h.w115822]
  have w160814 : (s.w900349 : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have ht := h.w115822; unfold Sc.t at ht
  have he : s.v066965 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have hhi : (w999028 s.v066965 s.lam : ℝ) ≤ 2 * s.lam := by
    rw [w999028, Real.coe_toNNReal', w357961.w080701.v579514]; exact max_le (by nlinarith) (by linarith)
  have k₀ := w263417 s
  have B : s.lam * w927159 s ≤ 32⁻¹ := by nlinarith [h.w002612, mul_nonneg (by linarith : 0 ≤ s.lam) k₀]
  have C : (ρ : ℝ) * w999028 s.v066965 s.lam * w927159 s ≤ s.lam * (2 * s.lam) * w927159 s :=
    mul_le_mul_of_nonneg_right (mul_le_mul w694965 hhi (by positivity) (by linarith)) k₀
  refine ((dist_triangle _ _ _).trans (add_le_add ((dist_triangle4 _ _ _ _).trans
    (add_le_add (add_le_add ((w207485 V _ _).trans ((w478103 _ _ _).trans_eq
      (w903466.v039638 _ _ _))) d₂) d₃)) w451989)).trans ?_
  have e₁ := mul_le_mul_of_nonneg_left w742736 (by linarith : (0 : ℝ) ≤ s.lam)
  rw [w160814, NNReal.coe_one]
  linarith [h.w002612]

theorem w263080 {x x' : (w131897 → ZMod (p ^ n)) → W.M.F} {X Y : w131897 → ℤ} {Q : ℤ} {E' L₀ : w131897 → ZMod (p ^ n)}
    (hx : w762319 x) (hx' : w762319 x') (le : Le x (w851296 W)) (w931784 : w369767 L₀)
    (w080451 : v780494 (fun ω => L₀ ω ≠ w398963 _ (fun ω => X ω + Q * Y ω) ω) ≤ 2 * s.J⁻¹ ^ 5) (w143549 : w369767 E')
    (hi : Indep E' fun ω => X ω + Q * Y ω) (w671070 : v780494 (fun ω => E' ω ≠ w398963 _ Y ω) ≤ s.J⁻¹ ^ 5) :
    ∃ E₁ E₂, w369767 (v908891 E₁ E₂) ∧ v780494 (fun ω => E₁ ω ≠ w398963 _ X ω ∨ E₂ ω ≠ w398963 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, w648824 s E (fun ω => X ω + Q * Y ω) →
        dist (w831599 (fun ω => X ω + Q * Y ω) (x (v642264 E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ 8 * w927159 s := by
  obtain ⟨p₄, h4⟩ := h.v467792 3; obtain ⟨p₅, h5⟩ := h.v467792 4
  have w513829 := h.w179413; have hl := h.w746282
  have w427920 : w704569 (w398963 (p ^ n) fun ω => X ω + Q * Y ω) fun ω => X ω + Q * Y ω := by w539688
  obtain ⟨L, w977210, w540413, w066048⟩ := w477446 hi.symm w427920 w931784
  obtain ⟨w928012, w070530⟩ := w337273 w977210 (w540413.mono (w918754 _ _) (w656511 _))
    (f := fun ω => (Q : ZMod (p ^ n)) * E' ω) (by w539688)
  have w308071 := w066048.trans w080451
  refine ⟨fun ω => L ω - (Q : ZMod (p ^ n)) * E' ω, E', w291054 w928012 w143549 w070530,
    (w268309 w308071 w671070 fun ω e₁ e₂ => ?_).trans (by linarith), fun E hE => ?_⟩
  · simp only [w398963, not_or, not_not, ne_eq] at e₁ e₂ ⊢
    refine ⟨?_, e₂⟩; rw [e₁, e₂]; push_cast; ring
  have w776777 : v642264 (fun ω => L ω - (Q : ZMod (p ^ n)) * E' ω) E' Q = L :=
    funext fun ω => by simp only [v642264]; ring
  rw [w776777, w661912, w106827 w540413.symm (w240671 L _) (hx'.w252960 E' w143549) (hx'.eqv.v062926 w143549)
    ((hx.eqv.v062926 w977210).mono (w918754 L _))]
  have d₁ := w919661 w513829 hl hx.eqv (w877657 le) w977210 hi.2.1 w427920 w308071 (by linarith)
  have d₂ := w305471 w513829 hl hx.eqv (w877657 le) w977210 hE.1 ((w268309 w308071 hE.2
    fun ω e e' => fun ne => ne ((not_not.1 e).trans (not_not.1 e').symm)).trans (by linarith))
  rw [dist_comm] at d₁; simp only [NNReal.coe_one] at d₁ d₂
  linarith [dist_triangle (w831599 (fun ω => X ω + Q * Y ω) (x L)) (x L) (x E)]

end w357961.w080701.w181844
