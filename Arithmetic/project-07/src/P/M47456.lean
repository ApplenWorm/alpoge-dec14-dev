module

public import P.M52519
public import P.M83176

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w159237
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {D : v873289 W} {η l : ℝ} {G : w583508 W j}

abbrev w950745 (G : w583508 W j) (G' : w583508 W (j + 1)) (α : ℝ≥0) : w583508 W (j + 1) := fun E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E

omit [Fact p.Prime] in
private theorem w308274 (h : w478944 p η l) {α : ℝ≥0} (hα : α ≤ 1) {k : ℕ} (hk : 2 * Real.exp (v489123 η) ≤ k * α)
    {γ : ℝ → ℝ≥0} (e : ∀ μ, (γ μ : ℝ) = lo η l * α * w609296 η l μ) (μ : ℝ) :
    (γ μ = 0 ∨ 2 * μ ≤ k * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) ∧
      (w991658 k γ μ : ℝ) = (k * α * lo η l - μ) * w609296 η l μ ∧ (w942415 γ μ : ℝ) = μ * w609296 η l μ := by
  have w281919 := w970058 h
  by_cases hw : μ ∈ w247121 η l
  · have e₁ : (γ μ : ℝ) = lo η l * α := by simpa [w486056 hw] using e μ
    have two : 2 * μ ≤ k * (γ μ : ℝ) := by
      have := mul_le_mul_of_nonneg_left hk w281919.le
      have := hw.2.trans_eq (w687288 h)
      rw [e₁]
      linarith
    obtain ⟨a, b⟩ := w850323 (w281919.trans hw.1) two
    refine ⟨.inr ⟨two, e₁ ▸ (mul_le_of_le_one_right w281919.le hα).trans hw.1.le⟩, ?_, ?_⟩
    · rw [a, e₁, w486056 hw, NNReal.coe_one]
      ring
    · rw [b, w486056 hw, NNReal.coe_one,    mul_one]
  · have e₀ : γ μ = 0 := by simpa [w974938 hw] using e μ
    simp [e₀, w075148 (k     := k) e₀, w974938 hw]

private theorem w611502 (h : w478944 p η l) {k : ℝ} (hk : 0 < k) (μ : ℝ) :
    |(μ / (k * lo η l) - k⁻¹) * w609296 η l μ| ≤ η / k * w609296 η l μ := by
  by_cases hw : μ ∈ w247121 η l
  · have w281919 := w970058 h
    have up : μ ≤ lo η l * (1 + η) := (hw.2.trans_eq (w687288 h)).le.trans (by gcongr; exact h.w433810.2.2)
    have e : μ / (k * lo η l) - k⁻¹ = (μ - lo η l) / lo η l / k := by field_simp
    rw [w486056 hw, NNReal.coe_one, mul_one, mul_one, e,
      abs_of_nonneg (div_nonneg (div_nonneg (sub_nonneg.2 hw.1.le) w281919.le) hk.le)]
    gcongr
    rw [div_le_iff₀ w281919]
    linarith
  · simp [w974938 hw]

private def w314924 (η l : ℝ) (k : ℕ) : ℝ → ℝ≥0 := {μ | 2 * μ ≤ k * (v034202 η l μ : ℝ)}.indicator (v034202 η l)
private theorem w168193 (k : ℕ) : w485894 p (w314924 η l k) := (w107884 η l).v371112 (measurableSet_le
  (measurable_id.const_mul 2) ((measurable_coe_nnreal_real.comp (w107884 (p := p) η l).1).const_mul _))
private theorem w824761 (h : w478944 p η l) (k : ℕ) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (w314924 η l k μ = 0 ∨ 2 * μ ≤ k * (w314924 η l k μ : ℝ) ∧ (w314924 η l k μ : ℝ) ≤ μ) ∧
      |(k * v034202 η l μ : ℝ) - k * w314924 η l k μ| ≤ 2 * v579514 η l * w609296 η l μ ∧
      |(w991658 k (w314924 η l k) μ : ℝ) - k * w314924 η l k μ| ≤ v579514 η l * w609296 η l μ ∧
      |(w942415 (w314924 η l k) μ : ℝ) - 0| ≤ v579514 η l * w609296 η l μ := by
  have w310890 : 0 < μ := zero_lt_one.trans_le hμ.1
  have w802658 : 0 ≤ v579514 η l := mul_nonneg (by linarith [h.w079641]) (by linarith [h.w512593])
  obtain ⟨small, supp⟩ := h.v596775 μ
  by_cases w641148 : 2 * μ ≤ k * (v034202 η l μ : ℝ)
  · have e : w314924 η l k μ = v034202 η l μ := Set.indicator_of_mem (s := {μ | 2 * μ ≤ k * (v034202 η l μ : ℝ)}) w641148 _
    have hw : μ ∈ w247121 η l := supp.1 (pos_of_ne_zero fun e₀ => by rw [e₀] at w641148; simp at w641148; linarith)
    obtain ⟨a, b⟩ := w850323 (γ := w314924 η l k) w310890 (e ▸ w641148)
    have low : η * l / 2 ≤ lo η l := by rw [lo]; nlinarith [h.w079641, h.w512593, h.w173977]
    rw [a, b, e, w486056 hw]
    refine ⟨.inr ⟨w641148, small.trans (low.trans hw.1.le)⟩, by simpa using w802658, ?_, ?_⟩ <;>
      simpa [abs_of_pos w310890] using hw.2.le
  · have e : w314924 η l k μ = 0 := Set.indicator_of_notMem (s := {μ | 2 * μ ≤ k * (v034202 η l μ : ℝ)}) w641148 _
    obtain ⟨a, b⟩ := w075148 (k := k) e
    rw [a, b, e]
    refine ⟨.inl rfl, ?_, by simpa using mul_nonneg w802658 (NNReal.coe_nonneg _),
      by simpa using mul_nonneg w802658 (NNReal.coe_nonneg _)⟩
    rw [NNReal.coe_zero, mul_zero, sub_zero, abs_of_nonneg (by positivity)]
    by_cases hw : μ ∈ w247121 η l
    · rw [w486056 hw, NNReal.coe_one]
      linarith [hw.2, not_le.1 w641148]
    · simp [w974938 hw, nonpos_iff_eq_zero.1 (not_lt.1 (mt supp.1 hw))]

variable [W.IsDense] {O : w787681 D η l G} (h : w478944 p η l) (hG : w767388 D η l j G)
include h hG
theorem w864216 {G' : w583508 W (j + 1)} (hG' : O.Lift 1 (w609296 η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    O.Lift 1 (α • w609296 η l) (w950745 G G' α) := by
  simpa [tsub_add_cancel_of_le hα] using ((O.w823148 h hG).smul h hG (1 - α)).box h hG (hG'.smul h hG α)

omit [W.IsDense] h hG in
private theorem w269544 {γ : ℝ → ℝ≥0} (hγ : w485894 p γ) (g : w234091 p j) (C : Finset (OnePoint (ZMod p)))
    (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = 0 ∨ 2 * μ ≤ C.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) (s) :
    w344779 O γ g C s = O.Z.F (w991658 C.card γ) (v231836 g s) ⊞₂ O.Z.F (w942415 γ) (v231836 g (v427928 s)) :=
  O.Z.w224904 (w618105 g) hγ C e (w812321 s)

theorem w541533 {G' : w583508 W (j + 1)} (hG' : O.Lift 1 (w609296 η l) G') {α : ℝ≥0} (hα : α ≤ 1) (g : w234091 p j)
    (C : Finset (OnePoint (ZMod p))) (hk : 2 * Real.exp (v489123 η) ≤ C.card * α) (s) :
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := w181664 (fun E => c • w950745 G G' α E) (fun E => c • G.up (j + 1) E) g
    w225675 (v812354 p C x s) ^ 2 = C.card ^ 2 * w225675 (x s) ^ 2 - 2 * C.card * α * lo η l * (v579514 η l - lo η l) +
      (v579514 η l ^ 2 - lo η l ^ 2) ∧
    dist (v812354 p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = v579514 η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • v812354 p C x s) (w181664 (w950745 G G' (α - (C.card : ℝ≥0)⁻¹)) (w950745 G G' (C.card : ℝ≥0)⁻¹) g s) ≤
      η * √(2 * v489123 η) / C.card := by
  intro c x
  have w281919 := w970058 h
  have hc : (c : ℝ) = lo η l := Real.coe_toNNReal _ w281919.le
  have hq : O.Lift c (c • α • w609296 η l) fun E => c • w950745 G G' α E := by
    simpa using (w864216 h hG hG' hα).smul h hG c
  set γ := c • α • w609296 η l
  have eγ : ∀ μ, (γ μ : ℝ) = lo η l * α * w609296 η l μ := fun μ => by simp [γ, hc, mul_assoc]
  have w740982 := w308274 h hα hk eγ
  have w482450 := w269544 (O := O) hq.w740982 g C (fun μ _ => (w740982 μ).1) s
  have law := O.v008408 h hG
  have d₀ := w590469 g s
  have d₁ := w590469 g (v427928 s)
  have ind := w309234 (w618105 g) s
  have on := w144198 hq.w740982 C.card
  have off := w336957 hq.w740982
  have w518151 := w181500 O.Z law h d₁ off 0 1 fun μ _ => by rw [(w740982 μ).2.2]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [w496714 h hG hq, w821170 h hG hq, w482450, w909958, O.Z.w219161 on off ind, w518151,
      w181500 O.Z law h d₀ on (C.card * α * lo η l) (-1) fun μ _ => by rw [(w740982 μ).2.1]; ring,
      w181500 O.Z law h d₀ hq.w740982 (lo η l * α) 0 fun μ _ => by rw [eγ]; ring]
    ring
  · rw [w265344 h hG hq, w482450, ← w360789 (O.Z.F (_ • γ) _), ← w646749 O.Z d₁,
      w484499 O.Z ind on off (hq.w740982.smul _) w766684, w646749 O.Z d₁, ← w225675, w518151,
      w602950 O.Z law h d₀ on (hq.w740982.smul _) 0 (-1) fun μ _ => by simp [(w740982 μ).2.1, eγ]; ring]
    ring
  have w488808 : (2 : ℝ) ≤ C.card * α := le_trans (by linarith [Real.add_one_le_exp (v489123 η), h.w433810.1, h.w512593]) hk
  have w475049 : (2 : ℝ) ≤ C.card := w488808.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hα)
  have w450000 : (0 : ℝ) < C.card := by linarith
  have inv : (C.card : ℝ≥0)⁻¹ ≤ α := by
    rw [← NNReal.coe_le_coe, NNReal.coe_inv, NNReal.coe_natCast, inv_le_iff_one_le_mul₀' w450000]
    linarith
  have w484959 : (C.card : ℝ≥0) * c ≠ 0 := by
    rw [← NNReal.coe_ne_zero, NNReal.coe_mul, hc]
    exact (mul_pos w450000 w281919).ne'
  have l₀ := w864216 h hG hG' (tsub_le_self.trans hα : α - (C.card : ℝ≥0)⁻¹ ≤ 1)
  have l₁ := w864216 h hG hG' (inv.trans hα)
  obtain ⟨mem, w779923⟩ := w957228 h hG hq g C s
  obtain ⟨mem', w797981⟩ := w893720 h hG l₀ l₁ g s
  have T := v224196 O h hG g
  rw [← (w526243 h hG O.T ((w536074 h hG g).1.smul _ _ mem) (w160238.w314685 mem')).1, O.T.w827884, ← w787681.w779923, ← w787681.w779923,
    w779923, w797981, w658576 _ (w344779 O γ g C s), smul_smul, inv_mul_cancel₀ w484959, w482450, w658576, ← O.Z.w306921 on _ d₀,
    ← O.Z.w306921 off _ d₁,
    T.w933315 (T.w365343 (w931390 O h hG g (on.smul _) d₀) (w931390 O h hG g (off.smul _) d₁))
      (T.w365343 (w931390 O h hG g l₀.w740982 d₀) (w931390 O h hG g l₁.w740982 d₁))]
  have w512593 : 0 ≤ η / C.card := div_nonneg h.w512593.le w450000.le
  have b₀ := w153329 O.Z law h d₀ (on.smul ((C.card : ℝ≥0) * c)⁻¹) l₀.w740982 w512593 fun μ _ => by
    refine (w611502 h w450000 μ).trans_eq' ((abs_neg _).symm.trans (congrArg _ ?_))
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_sub inv, NNReal.coe_natCast,
      hc, (w740982 μ).2.1]
    field_simp
    ring
  have b₁ := w153329 O.Z law h d₁ (off.smul ((C.card : ℝ≥0) * c)⁻¹) l₁.w740982 w512593 fun μ _ => by
    refine (w611502 h w450000 μ).trans_eq' (congrArg _ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, hc, (w740982 μ).2.2]
    ring
  have w579066 : 0 ≤ v489123 η := by linarith [h.w433810.1, h.w512593]
  refine (sq_le_sq₀ dist_nonneg (div_nonneg (mul_nonneg h.w512593.le (Real.sqrt_nonneg _)) w450000.le)).1 ?_
  rw [w484499 O.Z ind (on.smul _) (off.smul _) l₀.w740982 l₁.w740982]
  refine (add_le_add (pow_le_pow_left₀ dist_nonneg b₀ 2) (pow_le_pow_left₀ dist_nonneg b₁ 2)).trans_eq ?_
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt w579066, Real.sq_sqrt (by linarith)]
  ring

theorem w041063 {q : w583508 W (j + 1)} (hq : O.Lift (w452652 η l) (v034202 η l) q) (g : w234091 p j) (C : Finset (OnePoint (ZMod p))) (s) :
    let Φ := w181664 q (fun E => w452652 η l • G.up (j + 1) E) g
    dist (v812354 p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(v489123 η) := by
  intro Φ
  have law := O.v008408 h hG
  have ψ' := w168193 (p := p) (η := η) (l := l) C.card
  have w802658 : 0 ≤ v579514 η l := mul_nonneg (by linarith [h.w079641]) (by linarith [h.w512593])
  have pass : ∀ v, dist (O.Z.F ((C.card : ℝ≥0) • v034202 η l) (v231836 g v))
      (O.Z.F ((C.card : ℝ≥0) • w314924 η l C.card) (v231836 g v)) ≤ 2 * v579514 η l * √(v489123 η) := fun v => w153329 O.Z law h (w590469 g v) (hq.w740982.smul _) (ψ'.smul _)
    (by linarith) fun μ hμ => by simpa using (w824761 h C.card hμ).2.1
  have w265778 : dist (w344779 O (v034202 η l) g C s) (w344779 O (w314924 η l C.card) g C s) ≤ 2 * v579514 η l * √(v489123 η) := by
    rcases C.eq_empty_or_nonempty with rfl | ne
    · exact (w928192 _ s).trans (by rw [Finset.sum_empty]; positivity)
    have w450000 : (0 : ℝ) < C.card := by exact_mod_cast ne.card_pos
    refine (w928192 C s).trans ((Finset.sum_le_card_nsmul _ _ (2 * v579514 η l * √(v489123 η) / C.card) fun v _ => ?_).trans_eq ?_)
    · have := pass v
      rw [O.Z.w306921 hq.w740982 _ (w590469 g v), O.Z.w306921 ψ' _ (w590469 g v), w903466.v039638] at this
      rwa [le_div_iff₀' w450000]
    · rw [nsmul_eq_mul, mul_div_cancel₀ _ w450000.ne']
  have han : dist (w344779 O (w314924 η l C.card) g C s) (O.Z.F ((C.card : ℝ≥0) • w314924 η l C.card) (v231836 g s)) ≤
      v579514 η l * √(v489123 η) + v579514 η l * √(v489123 η) := by
    rw [w269544 ψ' g C fun μ hμ => (w824761 h C.card hμ).1, ← w360789 (O.Z.F (_ • _) _),
      ← w646749 O.Z (w590469 g (v427928 s))]
    exact (w933315 _ _ _ _).trans (add_le_add
      (w153329 O.Z law h (w590469 g s) (w144198 ψ' _) (ψ'.smul _) w802658 fun μ hμ => by
        simpa using (w824761 h C.card hμ).2.2.1)
      (w153329 O.Z law h (w590469 g _) (w336957 ψ') w766684 w802658 fun μ hμ =>
        (w824761 h C.card hμ).2.2.2))
  have w042391 : 6 * v579514 η l ≤ 7 * l := by rw [v579514]; nlinarith [h.w079641, h.w173977]
  rw [w265344 h hG hq]
  refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three w265778 han ((dist_comm _ _).trans_le (pass s))).trans ?_)
  linarith [mul_le_mul_of_nonneg_right w042391 (Real.sqrt_nonneg (v489123 η))]

end w357961.w080701.w159237
