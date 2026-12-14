module

public import P.M19417

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.w181844
open w903466

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : v037641 s n C₀ p)

omit [NeZero p] in
theorem w454546 {Γ Δ : Type} [Fintype Γ] [AddCommGroup Γ] [Fintype Δ] {y : (w131897 → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0)
    {E L : w131897 → Γ} {Q : w131897 → Δ} (hu : w369767 (v908891 E Q)) (hL : w369767 L) (hi : Indep (v908891 E Q) L) :
    w831599 L (y (fun ω => E ω - L ω) ⊞₂ l • w851296 W (v908891 E Q)) = v551651 W l y L := by
  obtain ⟨w087680, w378991, w115040⟩ := w250976.1 hu
  have w529005 : Indep Q (v908891 E L) := (w257808 hi.symm w115040).mono (w656511 _) (by w539688)
  obtain ⟨uD, w951392⟩ := w337273 w087680 (w838602 hi (w918754 _ _)) (w656511 L)
  have w971534 : v050344 (v908891 E L) (y fun ω => E ω - L ω) := (hy.v062926 uD).mono (by w539688)
  have w864189 : v050344 (v908891 E L) (l • w851296 W E) := w630077 w401404 w087680 (w918754 _ _) l
  have w824767 := (w386961 (W := W) w378991.1).smul l
  have w268104 : v050344 Q (l • w851296 W Q) := w979112 (w866599 w378991.1) l
  rw [(w878789 w115040).1, w658576, w661912 (l • w851296 W E), ← w867783 w529005 w824767 w268104 w971534 w864189,
    w106827 w529005 (w240671 _ _) w824767 w268104 (w005887 w971534 w864189), w295944 hy l (w291054 hL uD w951392.symm)]
  simp

include h
omit [NeZero p] [W.IsDense] in
theorem w632034 {q m : ℕ} [NeZero q] [NeZero m] (hq : Real.log q ≤ s.J) {X : w131897 → ZMod q} {E : w131897 → ZMod m}
    {Q : w131897 → Fin (q / m)} (hX : Loc X) (hu : Loc (v908891 E Q))
    (hpr : v780494 (fun ω => w136914 X ω ≠ w136914 E ω + m * (Q ω : ℕ)) ≤ s.J⁻¹ ^ 3) :
    dist (w851296 W X) (w851296 W (v908891 E Q)) ≤ 2 * w927159 s := by
  have back : w704569 (v908891 E Q) fun ω => w136914 E ω + m * (Q ω : ℕ) := fun ω ω' e => by
    have w038366 : E ω = E ω' := by simpa [w009770] using congrArg (Int.cast : ℤ → ZMod m) e
    have m0 : (m : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
    simp only [w136914, w038366, add_right_inj, mul_eq_mul_left_iff, m0, or_false, Nat.cast_inj] at e
    exact Prod.ext w038366 (Fin.ext e)
  have w942221 : w704569 (fun ω => w136914 E ω + m * (Q ω : ℕ)) (v908891 E Q) := by w539688
  have card : ∀ {Γ : Type} [Fintype Γ] (Z : w131897 → Γ) (f : Γ → ℤ), (Set.range (f ∘ Z)).ncard ≤ Fintype.card Γ :=
    fun Z f => by
      rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ, Set.range_comp]
      exact (Set.ncard_image_le (Set.toFinite _)).trans (Set.ncard_le_ncard (Set.subset_univ _))
  rw [w715882 (w894535 X) (by w539688 : w704569 (w136914 X) X), w715882 back w942221]
  refine w667985 h.w179413 (hX.w966344 (by w539688)) (hu.w966344 w942221) (N := q) ?_ ?_ hq hpr
  · exact (card X fun x => x.val).trans_eq (ZMod.card q)
  · refine (card (v908891 E Q) fun a => a.1.val + m * (a.2 : ℕ)).trans ?_
    simpa using Nat.mul_div_le q m

theorem w803773 {T : v298554 W n s.lam s.v066965} {j : ℕ} (hj : j < n) {q : ℕ} [NeZero q] (hq : Real.log q ≤ s.J)
    (w158248 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hle : p ^ n ≤ q) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) (w694965 : ρ ≤ s.lam)
    {X' : w131897 → ZMod q} {V : w131897 → ℤ} (hX : w369767 X') (hi : Indep X' V) {m : ℝ} (hm : ∀ ω, |(V ω : ℝ)| ≤ m)
    (w125084 : m / q ≤ s.J⁻¹ ^ 5) {X₀ L₀ : w131897 → ZMod (p ^ n)} (w823489 : w369767 X₀)
    (w000880 : v780494 (fun ω => X₀ ω ≠ w398963 _ (w136914 X') ω) ≤ 2 * s.J⁻¹ ^ 5) (w931784 : w369767 L₀)
    (w080451 : v780494 (fun ω => L₀ ω ≠ w398963 _ V ω) ≤ 2 * s.J⁻¹ ^ 5) : ∃ E₀, w648824 s E₀ (w136914 X') ∧ ∀ E, w648824 s E V →
      dist (w831599 V (ρ • T.q j E₀ ⊞₂ s.w900349 • w851296 W (v156606 X' V))) (s.w900349 • T.G (j + 1) E) ≤ √(s.lam ^ 2 / ρ) + 3 := by
  obtain ⟨w407511, w886459⟩ := h.v467792 4
  obtain ⟨w130887, w624511⟩ := h.v467792 3
  obtain ⟨L, w977210, iL, w663594⟩ := w477446 (V := w398963 (p ^ n) V) hi.symm (by w539688) w931784
  obtain ⟨E₀, w472889, w886809, w277399⟩ := w477446 (V := w398963 (p ^ n) (w136914 X')) iL.symm (by w539688) w823489
  replace w663594 := w663594.trans w080451
  replace w277399 := w277399.trans w000880
  refine ⟨E₀, ⟨w472889, w277399.trans (by linarith)⟩, fun E hE => ?_⟩
  obtain ⟨w406260, w990987⟩ := w447101 hX iL.symm (w240671 _ _)
  obtain ⟨E'', Q, w785166, w115040, split⟩ := w528022 hle w406260 w990987
  replace split := split.trans (by exact_mod_cast w158248)
  have wrap := (w401992 hX hi hm).trans w125084
  have w556292 := (w250976.1 w785166).1
  have uD := (w337273 w556292 (w115040.mono (w918754 _ _) (w918754 _ _)) (w656511 L)).1
  have w354734 : v780494 (fun ω => E₀ ω ≠ E'' ω - L ω) ≤ s.J⁻¹ ^ 3 := by
    refine (w268309 (w278166 w277399 w663594) (w278166 split wrap) fun ω h₁ h₂ => not_not.2 ?_).trans (by linarith)
    simp only [not_or, not_not, w398963] at h₁ h₂
    have := congrArg (Int.cast : ℤ → ZMod (p ^ n)) (h₂.1.symm.trans h₂.2)
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero, w009770] at this
    rw [h₁.1, h₁.2, this, add_sub_cancel_right]
  have w228972 := T.w146884 j hj
  have dq := w305471 h.w179413 h.w746282 w228972.eqv (v171196.1 (T.w213170 j hj)) w472889 uD w354734
  have w506766 := w632034 (W := W) h hq w406260.1 w785166.1 (split.trans (by linarith))
  have w327731 := w305471 h.w179413 h.w746282 (T.w907751 (j + 1) hj).eqv (w877657 (T.w515524 (j + 1) hj)) w977210 hE.1
    ((w268309 w663594 hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  set u := ρ • T.q j E₀ ⊞₂ s.w900349 • w851296 W (v156606 X' V) with hu
  set u' := ρ • T.q j (fun ω => E'' ω - L ω) ⊞₂ s.w900349 • w851296 W (v908891 E'' Q) with hu'
  have e₁ : w831599 (v908891 L V) u = w831599 V u := w195297 w886809 (w240671 _ _)
    (w005887 (w630077 w228972.eqv w472889 (by w539688) ρ) (w630077 w401404 w406260 (by w539688) _))
  have e₂ : w831599 (v908891 L V) u' = w831599 L u' := w195297 w115040 (w918754 _ _)
    (w005887 (w630077 w228972.eqv uD (by w539688) ρ) (w630077 w401404 w785166 (w918754 _ _) _))
  have e₃ : w831599 L u' = v551651 W s.w900349 (fun E' => ρ • T.q j E') L :=
    w454546 (w315389 w228972.eqv ρ) s.w900349 w785166 w977210 (w667195 w115040 (w918754 _ _))
  have w507425 := Real.le_sqrt_of_sq_le (T.w196907 j hj ρ hρ L w977210).2
  have w511481 : dist u u' ≤ 2 := by
    refine (w933315 _ _ _ _).trans ?_
    rw [w903466.v039638, w903466.v039638, h.w005002]
    have h₁ : (ρ : ℝ) * dist (T.q j E₀) (T.q j fun ω => E'' ω - L ω) ≤ s.lam * (4 * (2 * s.lam) * w927159 s) := by
      refine mul_le_mul w694965 (dq.trans ?_) dist_nonneg h.w885716.le
      have := h.w892923.2
      have := w263417 s
      rw [mul_zero, zero_add]
      gcongr
    have h₂ := mul_le_mul_of_nonneg_left w506766 h.w885716.le
    nlinarith [h.w002612, h.w241360 (ϱ := s.lam) (by linarith [h.w885716]), w263417 s, h.w885716]
  have w002626 : dist (s.w900349 • T.G (j + 1) L) (s.w900349 • T.G (j + 1) E) ≤ 1 := by
    rw [w903466.v039638, h.w005002]
    refine (mul_le_mul_of_nonneg_left w327731 h.w885716.le).trans ?_
    simpa [mul_left_comm, mul_assoc] using h.w241360 (ϱ := s.lam) (by linarith [h.w885716])
  have w994276 := (w207485 (v908891 L V) u u').trans w511481
  rw [e₁, e₂, e₃] at w994276
  linarith [dist_triangle4 (w831599 V u) (v551651 W s.w900349 (fun E' => ρ • T.q j E') L) (s.w900349 • T.G (j + 1) L)
    (s.w900349 • T.G (j + 1) E), show dist (v551651 W s.w900349 (fun E' => ρ • T.q j E') L) (s.w900349 • T.G (j + 1) L) ≤ _ from w507425]

theorem w263080 {x x' : (w131897 → ZMod (p ^ n)) → W.M.F} {X Y : w131897 → ℤ} {Q : ℤ} {E' L₀ : w131897 → ZMod (p ^ n)} (hx : w762319 x)
    (hx' : w762319 x') (le : Le x (w851296 W)) (w931784 : w369767 L₀)
    (w080451 : v780494 (fun ω => L₀ ω ≠ w398963 _ (fun ω => X ω + Q * Y ω) ω) ≤ 2 * s.J⁻¹ ^ 5) (w143549 : w369767 E')
    (hi : Indep E' fun ω => X ω + Q * Y ω) (w671070 : v780494 (fun ω => E' ω ≠ w398963 _ Y ω) ≤ s.J⁻¹ ^ 5) :
    ∃ E₁ E₂, w369767 (v908891 E₁ E₂) ∧ v780494 (fun ω => E₁ ω ≠ w398963 _ X ω ∨ E₂ ω ≠ w398963 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, w648824 s E (fun ω => X ω + Q * Y ω) →
        dist (w831599 (fun ω => X ω + Q * Y ω) (x (v642264 E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ 8 * w927159 s := by
  obtain ⟨w407511, w886459⟩ := h.v467792 4
  obtain ⟨w130887, w624511⟩ := h.v467792 3
  set V := fun ω => X ω + Q * Y ω with hV
  have w249025 : w704569 (w398963 (p ^ n) V) V := fun ω ω' e => congrArg Int.cast e
  obtain ⟨L, w977210, iL, w663594⟩ := w477446 hi.symm w249025 w931784
  replace w663594 := w663594.trans w080451
  obtain ⟨u₁, i₁⟩ := w337273 (f := fun ω => (Q : ZMod (p ^ n)) * E' ω) w977210 (w838602 iL (w918754 _ _))
    (by w539688)
  refine ⟨_, E', w291054 u₁ w143549 i₁, ?_, fun E hE => ?_⟩
  · refine (w268309 w663594 w671070 fun ω h₁ h₂ => ?_).trans (by linarith)
    simp only [not_or, not_not, w398963, hV] at h₁ h₂ ⊢
    simp [h₁, h₂]
  rw [show v642264 (fun ω => L ω - (Q : ZMod (p ^ n)) * E' ω) E' Q = L from funext fun ω => by simp [v642264], w661912,
    w106827 iL.symm (w240671 _ _) (hx'.w252960 _ w143549) (hx'.eqv.v062926 w143549) ((hx.eqv.v062926 w977210).mono (w918754 _ _))]
  have d₁ := w919661 h.w179413 h.w746282 hx.eqv (w877657 le) w977210 hi.2.1 w249025 w663594 (by linarith)
  have d₂ := w305471 h.w179413 h.w746282 hx.eqv (w877657 le) w977210 hE.1
    ((w268309 w663594 hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  simp only [NNReal.coe_one] at d₁ d₂
  linarith [dist_triangle_left (w831599 V (x L)) (x E) (x L)]

end w357961.w080701.w181844
