module

public import P.M83550
public import P.M07637

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701.w159237
open _root_.w357961 _root_.w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {D : v873289 W} {η l : ℝ} {G : w583508 W j}

abbrev w950745 (G : w583508 W j) (G' : w583508 W (j + 1)) (α : ℝ≥0) : w583508 W (j + 1) :=
  fun E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E

omit [Fact p.Prime] in
private theorem w308274 (h : w478944 p η l) {α : ℝ≥0} (hα : α ≤ 1) {k : ℕ}
    (hk : 2 * Real.exp (v489123 η) ≤ k * α)
    {γ : ℝ → ℝ≥0} (e : ∀ μ, (γ μ : ℝ) = lo η l * α * w609296 η l μ) (μ : ℝ) :
    (γ μ = 0 ∨ 2 * μ ≤ k * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) ∧
      (w991658 k γ μ : ℝ) = (k * α * lo η l - μ) * w609296 η l μ ∧
      (w942415 γ μ : ℝ) = μ * w609296 η l μ := by
  have w281919 := w970058 h
  by_cases hw : μ ∈ w247121 η l
  · have hγ : (γ μ : ℝ) = lo η l * α := by rw [e, w486056 hw, NNReal.coe_one, mul_one]
    have top : μ < lo η l * Real.exp (v489123 η) := w687288 h ▸ hw.2
    have two : 2 * μ ≤ k * (γ μ : ℝ) := by
      rw [hγ]; nlinarith [mul_le_mul_of_nonneg_left hk w281919.le]
    obtain ⟨on, off⟩ := w850323 (k := k)    (w281919.trans hw.1) two
    rw [on, off, hγ, w486056 hw, NNReal.coe_one]
    refine ⟨Or.inr ⟨hγ ▸ two, ?_⟩, by ring, by ring⟩
    nlinarith [hw.1, (NNReal.coe_le_coe.2 hα : (α : ℝ) ≤ 1), α.2]
  · have z : γ μ = 0 := by simpa [w974938 hw] using e μ
    simp [z, w991658, w942415, w974938 hw]

private theorem w611502 (h : w478944 p η l) {k : ℝ} (hk : 0 < k) (μ : ℝ) :
    |(μ / (k * lo η l) - k⁻¹) * w609296 η l μ| ≤ η / k * w609296 η l μ := by
  by_cases hw : μ ∈ w247121 η l
  · rw [w486056 hw, NNReal.coe_one, mul_one, mul_one]
    have w281919 := w970058 h
    have up : μ ≤ (1 + η) * lo η l := by
      have := hw.2; simp only [v579514, lo] at this ⊢
      nlinarith [mul_nonneg (mul_nonneg (by linarith [h.v596482] : (0 : ℝ) ≤ l) h.w512593.le)
        (by linarith [h.w173977] : (0 : ℝ) ≤ 1 - η)]
    have e : μ / (k * lo η l) - k⁻¹ = (μ / lo η l - 1) / k := by field_simp
    rw [e, abs_div, abs_of_pos hk]
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith [(one_le_div w281919).2 hw.1.le, h.w512593],
      by linarith [(div_le_iff₀ w281919).2 up]⟩) hk.le
  · simp [w974938 hw]

private def w314924 (η l : ℝ) (k : ℕ) : ℝ → ℝ≥0 :=
  {μ | 2 * μ ≤ k * (v034202 η l μ : ℝ)}.indicator (v034202 η l)
private theorem w168193 (k : ℕ) : w485894 p (w314924 η l k) :=
  (w107884 η l).v371112 (measurableSet_le (by fun_prop)
    (measurable_const.mul (measurable_coe_nnreal_real.comp (w107884 (p := p) η l).1)))

private theorem w824761 (h : w478944 p η l) (k : ℕ) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (w314924 η l k μ = 0 ∨ 2 * μ ≤ k * (w314924 η l k μ : ℝ) ∧ (w314924 η l k μ : ℝ) ≤ μ) ∧
      |(k * v034202 η l μ : ℝ) - k * w314924 η l k μ| ≤ 2 * v579514 η l * w609296 η l μ ∧
      |(w991658 k (w314924 η l k) μ : ℝ) - k * w314924 η l k μ| ≤ v579514 η l * w609296 η l μ ∧
      |(w942415 (w314924 η l k) μ : ℝ) - 0| ≤ v579514 η l * w609296 η l μ := by
  have w281919 := w970058 h
  have w802658 : 0 ≤ v579514 η l * w609296 η l μ := mul_nonneg (by rw [w687288 h]; positivity) (by simp)
  have w522020 : v034202 η l μ ≠ 0 → μ ∈ w247121 η l := fun hp => by
    have := lt_min_iff.1 (lt_of_not_ge fun le => hp (Real.toNNReal_eq_zero.2 le))
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  set S := {μ | 2 * μ ≤ k * (v034202 η l μ : ℝ)}
  by_cases hz : w314924 η l k μ = 0
  · obtain ⟨on, off⟩ := w075148 (k := k) hz
    refine ⟨Or.inl hz, ?_, by simp [on, hz, w802658], by simp [off, w802658]⟩
    rw [hz, NNReal.coe_zero, mul_zero, sub_zero]
    by_cases hp : v034202 η l μ = 0
    · simp [hp]; linarith
    have hc : μ ∉ S := fun hc => hp (by rw [← hz]; exact (Set.indicator_of_mem hc _).symm)
    rw [abs_of_nonneg (by positivity), w486056 (w522020 hp), NNReal.coe_one, mul_one]
    linarith [(w522020 hp).2, not_le.1 (show ¬ 2 * μ ≤ k * (v034202 η l μ : ℝ) from hc)]
  have hc : μ ∈ S := by by_contra hc; exact hz (Set.indicator_of_notMem hc _)
  have e : w314924 η l k μ = v034202 η l μ := Set.indicator_of_mem hc _
  have hw := w522020 (e ▸ hz)
  have w310890 : 0 < μ := w281919.trans hw.1
  have hl : v579514 η l ≤ 2 * lo η l := by simp only [v579514, lo]; nlinarith [h.w512593, h.w173977, h.v596482]
  have le : (v034202 η l μ : ℝ) ≤ μ := by
    rw [v034202, Real.coe_toNNReal']
    exact max_le ((min_le_left _ _).trans (by linarith [hw.1])) w310890.le
  obtain ⟨on, off⟩ := w850323 (k := k) w310890 (e ▸ hc : 2 * μ ≤ k * (w314924 η l k μ : ℝ))
  rw [w486056 hw, NNReal.coe_one, mul_one, mul_one, on, off, e, sub_self, abs_zero,
    sub_sub_cancel_left, abs_neg, sub_zero, abs_of_pos w310890]
  exact ⟨Or.inr ⟨hc, le⟩, by linarith [hw.2], hw.2.le, hw.2.le⟩

variable [W.IsDense] {O : w787681 D η l G} (h : w478944 p η l) (hG : w767388 D η l j G)
include h hG
theorem w864216 {G' : w583508 W (j + 1)} (hG' : O.Lift 1 (w609296 η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    O.Lift 1 (α • w609296 η l) (w950745 G G' α) := by
  have hb := ((O.w823148 h hG).smul h hG (1 - α)).box h hG (hG'.smul h hG α)
  rwa [mul_one, mul_one, tsub_add_cancel_of_le hα, _root_.smul_zero, zero_add] at hb

omit [W.IsDense] h hG in
private theorem w269544 {γ : ℝ → ℝ≥0} (hγ : w485894 p γ) (g : w234091 p j)
    (C : Finset (OnePoint (ZMod p)))
    (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = 0 ∨ 2 * μ ≤ C.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) (s) :
    w344779 O γ g C s =
      O.Z.F (w991658 C.card γ) (v231836 g s) ⊞₂ O.Z.F (w942415 γ) (v231836 g (v427928 s)) :=
  O.Z.w224904 (w618105 g) hγ C e (w812321 s)

theorem w541533 {G' : w583508 W (j + 1)} (hG' : O.Lift 1 (w609296 η l) G') {α : ℝ≥0} (hα : α ≤ 1)
    (g : w234091 p j) (C : Finset (OnePoint (ZMod p))) (hk : 2 * Real.exp (v489123 η) ≤ C.card * α) (s) :
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := w181664 (fun E => c • w950745 G G' α E) (fun E => c • G.up (j + 1) E) g
    w225675 (v812354 p C x s) ^ 2 = C.card ^ 2 * w225675 (x s) ^ 2 -
      2 * C.card * α * lo η l * (v579514 η l - lo η l) + (v579514 η l ^ 2 - lo η l ^ 2) ∧
    dist (v812354 p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = v579514 η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • v812354 p C x s)
        (w181664 (w950745 G G' (α - (C.card : ℝ≥0)⁻¹)) (w950745 G G' (C.card : ℝ≥0)⁻¹) g s) ≤
      η * √(2 * v489123 η) / C.card := by
  intro c x
  have w281919 := w970058 h
  have hc : (c : ℝ) = lo η l := Real.coe_toNNReal _ w281919.le
  have law := O.v008408 h hG
  have d₀ := w590469 g s
  have d₁ := w590469 g (v427928 s)
  have ind := w309234 (w618105 g) s
  have hq : O.Lift c (c • α • w609296 η l) fun E => c • w950745 G G' α E := by
    simpa using (w864216 h hG hG' hα).smul h hG c
  set γ := c • α • w609296 η l
  have eγ : ∀ μ, (γ μ : ℝ) = lo η l * α * w609296 η l μ := fun μ => by simp [γ, hc, mul_assoc]
  have w740982 := w308274 h hα hk eγ
  have hon := w144198 hq.w740982 C.card
  have hoff := w336957 hq.w740982
  have w482450 := w269544 (O := O) hq.w740982 g C (fun μ _ => (w740982 μ).1) s
  have w490058 := w181500 O.Z law h d₁ hoff 0 1 fun μ _ => by rw [(w740982 μ).2.2]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [w496714 h hG hq, w821170 h hG hq, w482450, w909958, O.Z.w219161 hon hoff ind, w490058,
      w181500 O.Z law h d₀ hon (C.card * α * lo η l) (-1) fun μ _ => by
        rw [(w740982 μ).2.1]; ring,
      w181500 O.Z law h d₀ hq.w740982 (lo η l * α) 0 fun μ _ => by rw [eγ]; ring]
    ring
  · rw [w265344 h hG hq, w482450, ← w360789 (O.Z.F ((C.card : ℝ≥0) • γ) (v231836 g s)),
      ← w646749 O.Z d₁, w484499 O.Z ind hon hoff (hq.w740982.smul _) w766684, w646749 O.Z d₁,
      ← w225675, w490058, w602950 O.Z law h d₀ hon (hq.w740982.smul _) 0 (-1) fun μ _ => by
        simp [(w740982 μ).2.1, eγ]; ring]
    ring
  have w579066 : 0 ≤ v489123 η := by linarith [h.w433810.1, h.w512593]
  have w456038 : (1 : ℝ) ≤ C.card * α := by linarith [Real.add_one_le_exp (v489123 η)]
  have w450000 : (0 : ℝ) < C.card := by nlinarith [(NNReal.coe_le_coe.2 hα : (α : ℝ) ≤ 1), α.2]
  have inv : (C.card : ℝ≥0)⁻¹ ≤ α := by
    rw [← NNReal.coe_le_coe, NNReal.coe_inv, NNReal.coe_natCast, inv_le_iff_one_le_mul₀' w450000]
    exact w456038
  have w484959 : (C.card : ℝ≥0) * c ≠ 0 := by
    rw [← NNReal.coe_ne_zero, NNReal.coe_mul, hc]; exact (mul_pos w450000 w281919).ne'
  have l₀ := w864216 h hG hG' (tsub_le_self.trans hα : α - (C.card : ℝ≥0)⁻¹ ≤ 1)
  have l₁ := w864216 h hG hG' (inv.trans hα)
  obtain ⟨mem, w779923⟩ := w957228 h hG hq g C s
  obtain ⟨mem', w797981⟩ := w893720 h hG l₀ l₁ g s
  have T := v224196 O h hG g
  rw [← (w526243 h hG O.T ((w536074 h hG g).1.smul _ _ mem) (w160238.w314685 mem')).1, O.T.w827884,
    ← w787681.w779923, ← w787681.w779923, w779923, w797981, w658576 _ (w344779 O γ g C s), smul_smul,
    inv_mul_cancel₀ w484959, w482450, w658576, ← O.Z.w306921 hon _ d₀, ← O.Z.w306921 hoff _ d₁,
    T.w933315 (T.w365343 (w931390 O h hG g (hon.smul _) d₀) (w931390 O h hG g (hoff.smul _) d₁))
      (T.w365343 (w931390 O h hG g l₀.w740982 d₀) (w931390 O h hG g l₁.w740982 d₁))]
  have w368481 : 0 ≤ η / C.card := div_nonneg h.w512593.le w450000.le
  have b₀ := w153329 O.Z law h d₀ (hon.smul ((C.card : ℝ≥0) * c)⁻¹) l₀.w740982 w368481 fun μ _ => by
    refine (w611502 h w450000 μ).trans_eq' ((abs_neg _).symm.trans (congrArg _ ?_))
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_sub inv,
      NNReal.coe_natCast, hc, (w740982 μ).2.1]
    field_simp
    ring
  have b₁ := w153329 O.Z law h d₁ (hoff.smul ((C.card : ℝ≥0) * c)⁻¹) l₁.w740982 w368481 fun μ _ => by
    refine (w611502 h w450000 μ).trans_eq' (congrArg _ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, hc,
      (w740982 μ).2.2]
    ring
  refine (sq_le_sq₀ dist_nonneg (div_nonneg (mul_nonneg h.w512593.le (Real.sqrt_nonneg _)) w450000.le)).1 ?_
  rw [w484499 O.Z ind (hon.smul _) (hoff.smul _) l₀.w740982 l₁.w740982]
  refine (add_le_add (pow_le_pow_left₀ dist_nonneg b₀ 2)
    (pow_le_pow_left₀ dist_nonneg b₁ 2)).trans_eq ?_
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt w579066, Real.sq_sqrt (by linarith)]
  ring

theorem w041063 {q : w583508 W (j + 1)} (hq : O.Lift (w452652 η l) (v034202 η l) q) (g : w234091 p j)
    (C : Finset (OnePoint (ZMod p))) (s) :
    let Φ := w181664 q (fun E => w452652 η l • G.up (j + 1) E) g
    dist (v812354 p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(v489123 η) := by
  intro Φ
  have law := O.v008408 h hG
  have hψ' := w168193 (p := p) (η := η) (l := l) C.card
  have w802658 : 0 ≤ v579514 η l := by rw [w687288 h]; exact mul_nonneg (w970058 h).le (Real.exp_pos _).le
  set F := fun (γ : ℝ → ℝ≥0) v => O.Z.F ((C.card : ℝ≥0) • γ) (v231836 g v)
  have swap : ∀ v, dist (F (v034202 η l) v) (F (w314924 η l C.card) v) ≤ 2 * v579514 η l * √(v489123 η) := fun v =>
    w153329 O.Z law h (w590469 g v) (hq.w740982.smul _) (hψ'.smul _) (by linarith)
      fun μ hμ => by simpa using (w824761 h C.card hμ).2.1
  have w265778 : dist (w344779 O (v034202 η l) g C s) (w344779 O (w314924 η l C.card) g C s) ≤
      2 * v579514 η l * √(v489123 η) := by
    refine (w928192 C s).trans ?_
    rcases C.eq_empty_or_nonempty with rfl | ne
    · simp; nlinarith [Real.sqrt_nonneg (v489123 η)]
    have w450000 : (0 : ℝ) < C.card := by exact_mod_cast ne.card_pos
    refine (Finset.sum_le_sum fun v _ => ?_).trans_eq (by
      rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ w450000.ne'])
    have := swap v
    simp only [F] at this
    rw [O.Z.w306921 hq.w740982 _ (w590469 g v), O.Z.w306921 hψ' _ (w590469 g v),
      w903466.v039638] at this
    rw [le_div_iff₀' w450000]; exact_mod_cast this
  have han : dist (w344779 O (w314924 η l C.card) g C s) (F (w314924 η l C.card) s) ≤
      v579514 η l * √(v489123 η) + v579514 η l * √(v489123 η) := by
    rw [w269544 hψ' g C (fun μ hμ => (w824761 h C.card hμ).1) s, ← w360789 (F _ s),
      ← w646749 O.Z (w590469 g (v427928 s))]
    refine (w933315 _ _ _ _).trans (add_le_add ?_ ?_) <;>
      refine w153329 O.Z law h (w590469 g _) ?_ ?_ w802658 fun μ hμ => ?_
    exacts [w144198 hψ' _, hψ'.smul _, by simpa using (w824761 h C.card hμ).2.2.1,
      w336957 hψ', w766684, (w824761 h C.card hμ).2.2.2]
  have w042391 : 6 * v579514 η l ≤ 7 * l := by rw [v579514]; nlinarith [h.v596482, h.w173977]
  rw [w265344 h hG hq]
  refine (dist_triangle4 _ _ (F (w314924 η l C.card) s) _).trans
    ((add_le_add_three w265778 han ((dist_comm _ _).trans_le (swap s))).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_right w042391 (Real.sqrt_nonneg (v489123 η))]

end w357961.w534253.w357961.w080701.w159237
