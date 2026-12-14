module

public import P.M95856
public import P.M24480
public import P.M44247
public import P.M31659
public import P.M52545
public import P.M48652
public import P.M33990
public import P.M18102
public import P.M33164
public import P.M14136
public import P.M09622
public import P.M88122

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w947462
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field w920300.v349236.w785909

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w765001 {K : Type} [Field K] {W : w058570 K} {ι : Type} (s : Finset ι) (u v : ι → W.M.F) :
    dist (w381257 s u) (w381257 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  have key : ∀ l : List ι, dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (v i)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      exact (w933315 _ _ _ _).trans (add_le_add le_rfl ih)
  unfold w381257
  rw [← Finset.sum_map_toList]
  exact key _

theorem w409730 {σ : ℕ → ℝ} {r : ℕ} (hσ : Antitone σ) (hr : ∀ j, r ≤ j → σ j = 0) :
    ∑ j ∈ Finset.range r, ((σ j - σ (j + 1)).toNNReal : ℝ) ≤ σ 0 := by
  have h1 : ∀ j ∈ Finset.range r, ((σ j - σ (j + 1)).toNNReal : ℝ) = σ j - σ (j + 1) := fun j _ =>
    Real.coe_toNNReal _ (sub_nonneg.2 (hσ (Nat.le_succ j)))
  have h2 : ∑ j ∈ Finset.range r, (σ j - σ (j + 1)) = σ 0 - σ r := Finset.sum_range_sub' σ r
  rw [Finset.sum_congr rfl h1, h2, hr r le_rfl]
  linarith

theorem w230705 (E : w541013 L) {σ : ℕ → ℝ} {r m q : ℕ} [NeZero q] {X : w131897 → w778835 E.w.D q} (hX : w369767 X)
    (hσ : Antitone σ) (hr : ∀ j, r ≤ j → σ j = 0) (hq : w668408 E.w E.sc m q) :
    w225675 (E.v911147 σ r X) ≤ σ 0 * Real.sqrt E.sc.T := by
  unfold w541013.v911147
  refine (w883580.Field.v690086.w959298.w954858 E.w _ _).trans ?_
  have h1 : ∀ j ∈ Finset.range r, w225675 ((σ j - σ (j + 1)).toNNReal • w851296 E.w.W (E.v163401 (j + 1) X)) ≤
      ((σ j - σ (j + 1)).toNNReal : ℝ) * Real.sqrt E.sc.T := by
    intro j _
    rw [w357961.w903466.w889675]
    exact mul_le_mul_of_nonneg_left (w883580.Field.v690086.w527593.w612433 E.w hX
      (fun x => w909024 (E.w.v072991 1) (E.P ^ (j + 1)) (w136914 (E.w.v072991 1) x)) hq.2) (by positivity)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (w409730 hσ hr) (Real.sqrt_nonneg _)

theorem w887973 (E : w541013 L) {σ : ℕ → ℝ} {r q q' : ℕ} [NeZero q] [NeZero q'] {X : w131897 → w778835 E.w.D q}
    {X' : w131897 → w778835 E.w.D q'} (hX : w369767 X) (hX' : w369767 X') (hσ : Antitone σ) (hr : ∀ j, r ≤ j → σ j = 0)
    {x F : ℝ} (hx : v780494 (fun o => E.w.w623945 1 X o ≠ E.w.w623945 1 X' o) ≤ x) (hx2 : x ≤ 1 / 2)
    (hF : (r : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) ≤ F) :
    dist (E.v911147 σ r X) (E.v911147 σ r X') ≤ σ 0 * (2 * w176568 x F) := by
  unfold w541013.v911147
  refine (w765001 _ _ _).trans ?_
  have h1 : ∀ j ∈ Finset.range r, dist ((σ j - σ (j + 1)).toNNReal • w851296 E.w.W (E.v163401 (j + 1) X))
      ((σ j - σ (j + 1)).toNNReal • w851296 E.w.W (E.v163401 (j + 1) X')) ≤
      ((σ j - σ (j + 1)).toNNReal : ℝ) * (2 * w176568 x F) := by
    intro j hj
    haveI : NeZero (E.P ^ (j + 1)) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
    rw [w357961.w903466.v039638]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hc : Real.log (Fintype.card (w778835 E.w.D (E.P ^ (j + 1)))) ≤ F := by
      rw [E.w.w024311]
      push_cast
      rw [Real.log_pow, Real.log_pow]
      push_cast
      have hj' : ((j : ℝ) + 1) ≤ r := by exact_mod_cast Finset.mem_range.1 hj
      have hl : 0 ≤ Real.log (E.P : ℝ) := Real.log_natCast_nonneg _
      have h3 := mul_le_mul_of_nonneg_right hj' (mul_nonneg (Nat.cast_nonneg (Fintype.card E.w.D)) hl)
      linarith
    refine w545772 E.w.W
      (hX.1.comp (fun x => w909024 (E.w.v072991 1) (E.P ^ (j + 1)) (w136914 (E.w.v072991 1) x)))
      (hX'.1.comp (fun x => w909024 (E.w.v072991 1) (E.P ^ (j + 1)) (w136914 (E.w.v072991 1) x))) ?_ hx2 hc
    refine le_trans (w883580.w612694 (B := fun o => E.w.w623945 1 X o ≠ E.w.w623945 1 X' o) fun o h he => h ?_) hx
    show w909024 (E.w.v072991 1) (E.P ^ (j + 1)) (E.w.w623945 1 X o) = w909024 (E.w.v072991 1) (E.P ^ (j + 1)) (E.w.w623945 1 X' o)
    rw [he]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul]
  have h0 : 0 ≤ 2 * w176568 x F := by unfold w176568; positivity
  exact mul_le_mul_of_nonneg_right (w409730 hσ hr) h0

theorem w798718 : ∀ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m r q q' : ℕ) [NeZero q] [NeZero q'] (a : w354910 L) (σ : ℕ → ℝ) (X : w131897 → w778835 E.w.D q)
      (X' : w131897 → w778835 E.w.D q'), E.w323743 m a q → E.w323743 m a q' → w369767 X → w369767 X' → (r : ℝ) ≤ E.Z →
      Antitone σ → (∀ j, σ j ≤ E.g.β * E.Z) → (∀ j, r ≤ j → σ j = 0) →
      v780494 (fun o => E.w.w623945 1 X o ≠ E.w.w623945 1 X' o) ≤ (E.Υ : ℝ)⁻¹ →
      |E.S.b (E.ℛ.w293067 a q X) (E.S.v885041 (E.v911147 σ r X)) - E.S.b (E.ℛ.w293067 a q' X') (E.S.v885041 (E.v911147 σ r X'))| ≤
        E.g.β * (E.Z ^ (k + 1))⁻¹ := by
  intro k
  obtain ⟨c₀, hc₀⟩ := w920300.w192360.w170708 (L := L)
  refine ⟨max c₀ (k + 40), ?_⟩
  intro E hE m r q q' _ _ a σ X X' w604799 w168814 hX hX' w449104 hσ w319248 w928440 hpr
  have hc : k + 40 ≤ E.w229224 := le_trans (le_max_right _ _) hE.1
  have hT : 100 ≤ E.sc.T := E.sc.w487912
  have w404670 : 0 < E.sc.T := by linarith
  have w857782 : 1 ≤ E.sc.T := by linarith
  have w081952 : 1 ≤ E.Z := le_trans (by norm_num) E.w472339
  have w019127 : 0 < E.Z := by linarith
  have hZT : E.Z ^ (k + 2) ≤ E.sc.T :=
    (pow_le_pow_right₀ w081952 (by omega : k + 2 ≤ max c₀ (k + 40))).trans hE.2.1
  have w776354 : E.Z ≤ E.sc.T := (le_self_pow₀ w081952 (by omega : k + 2 ≠ 0)).trans hZT
  obtain ⟨⟨⟨he, w665466⟩, hW⟩, _⟩ := E.w654594
  obtain ⟨_, _, w874779, w691213, _⟩ := hW
  have w195375 : 1 ≤ E.g.β := (one_le_pow₀ w857782).trans w874779
  have w814361 : 0 < E.g.β := by linarith
  have w320978 : 1 ≤ E.g.β * E.sc.T := by nlinarith
  have w721042 : E.g.β * E.sc.T ≤ (E.g.β * E.sc.T) ^ E.w229224 := le_self_pow₀ w320978 (by omega)
  have w315701 : E.sc.T ^ 40 ≤ (E.g.β * E.sc.T) ^ E.w229224 :=
    (pow_le_pow_right₀ w857782 (by omega : 40 ≤ E.w229224)).trans (pow_le_pow_left₀ w404670.le (by nlinarith) _)
  have w118286 : (E.g.β * E.sc.T) ^ E.w229224 ≤ (E.Υ : ℝ) := by
    have h1 : (1 : ℝ) ≤ (E.g.β * E.sc.T) ^ E.w229224 := one_le_pow₀ w320978
    have h2 := E.w512968
    have h3 : (E.Υ : ℝ) = ((E.p.1.P : ℕ) : ℝ) ^ E.υ := by simp [w541013.Υ, w541013.P]
    have h4 : (E.g.β * E.sc.T) ^ E.w229224 * (E.g.β * E.sc.T) ^ E.w229224 ≤ E.sc.lo * E.sc.lo :=
      mul_le_mul w691213 w691213 (by positivity) (by linarith)
    rw [h3]
    nlinarith
  have w857063 : 2 * E.g.β ≤ (E.Υ : ℝ) := by nlinarith
  have w415540 : (E.Υ : ℝ)⁻¹ ≤ E.sc.τ / 2 := by
    calc (E.Υ : ℝ)⁻¹ ≤ (2 * E.g.β)⁻¹ := inv_anti₀ (by positivity) w857063
      _ = E.g.β⁻¹ / 2 := by ring
      _ ≤ E.sc.τ / 2 := by linarith
  have w331378 : (E.Υ : ℝ)⁻¹ ≤ (E.sc.T ^ 40)⁻¹ := inv_anti₀ (by positivity) (w315701.trans w118286)
  have w280692 : (0 : ℝ) ≤ (E.Υ : ℝ)⁻¹ := by positivity
  have w907708 : (E.Υ : ℝ)⁻¹ ≤ 1 / 2 := by
    have w560937 : (2 : ℝ) ≤ E.sc.T ^ 40 := by
      have := le_self_pow₀ w857782 (by norm_num : 40 ≠ 0)
      linarith
    refine w331378.trans ?_
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) w560937
  have w732630 : 0 ≤ σ 0 := by
    have := hσ (Nat.zero_le r)
    rw [w928440 r le_rfl] at this
    exact this
  have w075754 : σ 0 ≤ E.g.β * E.Z := w319248 0
  have w577631 : w733139 E.w E.sc E.w229224 E.B m a := ⟨w604799.1, w604799.2.1, E.g, E.w654594, E.w989337, w604799.2.2.2.1⟩
  have hy : dist (E.ℛ.w293067 a q X) (E.ℛ.w293067 a q' X') ≤ E.sc.e * E.sc.T ^ 2 :=
    E.ℛ.w561136 (by omega) w577631 w604799.2.2.2.2 w168814.2.2.2.2 hX hX' (hpr.trans w415540)
  have hy2 : dist (E.ℛ.w293067 a q X) (E.ℛ.w293067 a q' X') ≤ (E.sc.T ^ E.w229224)⁻¹ * E.sc.T ^ 2 :=
    hy.trans (mul_le_mul_of_nonneg_right he (by positivity))
  obtain ⟨z', w382807, w888151⟩ := hc₀ E (hE.mono (le_max_left _ _)) m q' a X' w168814 hX'
  have w116925 : w225675 z' ≤ Real.sqrt E.sc.T :=
    w936444.w152656 E.w.W.mass (Real.sqrt_nonneg _) w382807
  have hsq : Real.sqrt E.sc.T ≤ E.sc.T := by
    calc Real.sqrt E.sc.T ≤ Real.sqrt (E.sc.T ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = E.sc.T := Real.sqrt_sq w404670.le
  have w637183 : (E.sc.T ^ 3)⁻¹ ≤ E.sc.T := by
    have : (1 : ℝ) ≤ E.sc.T ^ 3 := one_le_pow₀ w857782
    calc (E.sc.T ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
      _ ≤ E.sc.T := w857782
  have w166715 : w225675 (E.ℛ.w293067 a q' X') ≤ 2 * E.sc.T := by
    have h1 : w225675 (E.ℛ.w293067 a q' X') ≤ dist (E.ℛ.w293067 a q' X') z' + w225675 z' := by
      show dist _ 0 ≤ dist _ z' + dist z' 0
      exact dist_triangle _ _ _
    linarith
  have w143865 : E.S.v485645.w907786 (E.S.v885041 (E.v911147 σ r X)) = 0 := w883580.Field.v690086.w528661.w247495 E.S.v485645 _
  have w160907 : E.S.v485645.w907786 (E.S.v885041 (E.v911147 σ r X')) = 0 := w883580.Field.v690086.w528661.w247495 E.S.v485645 _
  have hL := E.S.v485645.w917559 (E.ℛ.w293067 a q X) (E.ℛ.w293067 a q' X') w143865
  have hR := E.S.v485645.w388680 (E.ℛ.w293067 a q' X') w143865 w160907
  have w227239 : dist (E.S.v885041 (E.v911147 σ r X)) v887503.o ≤ E.g.β * E.Z * E.sc.T := by
    refine le_trans (le_of_eq (E.S.v485645.w128974 _)) ?_
    refine (w560912.w257955 E.S.v485645.w136977 _).trans ((w230705 E hX hσ w928440 w604799.2.2.2.2).trans ?_)
    exact mul_le_mul w075754 hsq (Real.sqrt_nonneg _) (by positivity)
  have w011886 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ E.Z := by
    have hP0 : (0 : ℝ) < (E.P : ℝ) := by exact_mod_cast E.p.1.P.prop.pos
    rw [← Real.log_pow]
    calc Real.log ((E.P : ℝ) ^ Fintype.card E.w.D) ≤ Real.log E.Z := Real.log_le_log (by positivity) E.pow_le
      _ ≤ E.Z - 1 := Real.log_le_sub_one_of_pos w019127
      _ ≤ E.Z := by linarith
  have w823810 : 0 ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have hF : (r : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) ≤ E.sc.T ^ 20 := by
    calc (r : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) ≤ E.Z * E.Z :=
          mul_le_mul w449104 w011886 w823810 w019127.le
      _ ≤ E.sc.T * E.sc.T := mul_le_mul w776354 w776354 w019127.le w404670.le
      _ = E.sc.T ^ 2 := by ring
      _ ≤ E.sc.T ^ 20 := pow_le_pow_right₀ w857782 (by norm_num)
  have hf := w883580.Field.v690086.w231883.w445296 hT w280692 w331378
  have hdn : dist (E.S.v885041 (E.v911147 σ r X)) (E.S.v885041 (E.v911147 σ r X')) ≤ E.g.β * E.Z * (4 * (E.sc.T ^ 10)⁻¹) := by
    refine (w883580.Field.v690086.w528661.w995829 E.S.v485645 _ _).trans
      ((w887973 E hX hX' hσ w928440 hpr w907708 hF).trans ?_)
    have h0 : 0 ≤ 2 * w176568 (E.Υ : ℝ)⁻¹ (E.sc.T ^ 20) := by unfold w176568; positivity
    calc σ 0 * (2 * w176568 (E.Υ : ℝ)⁻¹ (E.sc.T ^ 20)) ≤ (E.g.β * E.Z) * (2 * (2 * (E.sc.T ^ 10)⁻¹)) :=
          mul_le_mul w075754 (by linarith) h0 (by positivity)
      _ = E.g.β * E.Z * (4 * (E.sc.T ^ 10)⁻¹) := by ring
  have w671926 : 0 < E.Z ^ (k + 1) := by positivity
  have w155338 : E.Z * E.Z ^ (k + 1) ≤ E.sc.T := by
    have : E.Z * E.Z ^ (k + 1) = E.Z ^ (k + 2) := by ring
    rw [this]
    exact hZT
  have w216720 : 4 * E.sc.T ^ 3 * (E.Z * E.Z ^ (k + 1)) ≤ E.sc.T ^ E.w229224 := by
    have h5 : E.sc.T ^ 5 ≤ E.sc.T ^ E.w229224 := pow_le_pow_right₀ w857782 (by omega)
    have w911673 : 4 * E.sc.T ^ 3 * (E.Z * E.Z ^ (k + 1)) ≤ 4 * E.sc.T ^ 3 * E.sc.T :=
      mul_le_mul_of_nonneg_left w155338 (by positivity)
    calc 4 * E.sc.T ^ 3 * (E.Z * E.Z ^ (k + 1)) ≤ 4 * E.sc.T ^ 3 * E.sc.T := w911673
      _ = E.sc.T ^ 4 * 4 := by ring
      _ ≤ E.sc.T ^ 4 * E.sc.T := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = E.sc.T ^ 5 := by ring
      _ ≤ E.sc.T ^ E.w229224 := h5
  have w957931 : 32 * E.sc.T * (E.Z * E.Z ^ (k + 1)) ≤ E.sc.T ^ 10 := by
    have w376869 : E.sc.T ≤ E.sc.T ^ 8 := le_self_pow₀ w857782 (by norm_num)
    have w911673 : 32 * E.sc.T * (E.Z * E.Z ^ (k + 1)) ≤ 32 * E.sc.T * E.sc.T :=
      mul_le_mul_of_nonneg_left w155338 (by positivity)
    calc 32 * E.sc.T * (E.Z * E.Z ^ (k + 1)) ≤ 32 * E.sc.T * E.sc.T := w911673
      _ = E.sc.T ^ 2 * 32 := by ring
      _ ≤ E.sc.T ^ 2 * E.sc.T ^ 8 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = E.sc.T ^ 10 := by ring
  have w593734 : 2 * dist (E.ℛ.w293067 a q X) (E.ℛ.w293067 a q' X') * dist (E.S.v885041 (E.v911147 σ r X)) v887503.o ≤
      E.g.β * (E.Z ^ (k + 1))⁻¹ / 2 := by
    calc 2 * dist (E.ℛ.w293067 a q X) (E.ℛ.w293067 a q' X') * dist (E.S.v885041 (E.v911147 σ r X)) v887503.o
        ≤ 2 * ((E.sc.T ^ E.w229224)⁻¹ * E.sc.T ^ 2) * (E.g.β * E.Z * E.sc.T) := by
          gcongr
      _ = (2 * E.sc.T ^ 3 * E.Z * E.g.β) * (E.sc.T ^ E.w229224)⁻¹ := by ring
      _ ≤ (2 * E.sc.T ^ 3 * E.Z * E.g.β) * (4 * E.sc.T ^ 3 * (E.Z * E.Z ^ (k + 1)))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) w216720) (by positivity)
      _ = E.g.β * (E.Z ^ (k + 1))⁻¹ / 2 := by field_simp; ring
  have w362322 : 2 * w225675 (E.ℛ.w293067 a q' X') * dist (E.S.v885041 (E.v911147 σ r X)) (E.S.v885041 (E.v911147 σ r X')) ≤
      E.g.β * (E.Z ^ (k + 1))⁻¹ / 2 := by
    calc 2 * w225675 (E.ℛ.w293067 a q' X') * dist (E.S.v885041 (E.v911147 σ r X)) (E.S.v885041 (E.v911147 σ r X'))
        ≤ 2 * (2 * E.sc.T) * (E.g.β * E.Z * (4 * (E.sc.T ^ 10)⁻¹)) := by
          gcongr
      _ = (16 * E.sc.T * E.Z * E.g.β) * (E.sc.T ^ 10)⁻¹ := by ring
      _ ≤ (16 * E.sc.T * E.Z * E.g.β) * (32 * E.sc.T * (E.Z * E.Z ^ (k + 1)))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) w957931) (by positivity)
      _ = E.g.β * (E.Z ^ (k + 1))⁻¹ / 2 := by field_simp; ring
  calc |E.S.b (E.ℛ.w293067 a q X) (E.S.v885041 (E.v911147 σ r X)) - E.S.b (E.ℛ.w293067 a q' X') (E.S.v885041 (E.v911147 σ r X'))|
      ≤ |E.S.b (E.ℛ.w293067 a q X) (E.S.v885041 (E.v911147 σ r X)) - E.S.b (E.ℛ.w293067 a q' X') (E.S.v885041 (E.v911147 σ r X))| +
        |E.S.b (E.ℛ.w293067 a q' X') (E.S.v885041 (E.v911147 σ r X)) - E.S.b (E.ℛ.w293067 a q' X') (E.S.v885041 (E.v911147 σ r X'))| :=
        abs_sub_le _ _ _
    _ ≤ 2 * dist (E.ℛ.w293067 a q X) (E.ℛ.w293067 a q' X') * dist (E.S.v885041 (E.v911147 σ r X)) v887503.o +
        2 * w225675 (E.ℛ.w293067 a q' X') * dist (E.S.v885041 (E.v911147 σ r X)) (E.S.v885041 (E.v911147 σ r X')) := add_le_add hL hR
    _ ≤ E.g.β * (E.Z ^ (k + 1))⁻¹ / 2 + E.g.β * (E.Z ^ (k + 1))⁻¹ / 2 := add_le_add w593734 w362322
    _ = E.g.β * (E.Z ^ (k + 1))⁻¹ := by ring

end w920300.w541013.w947462

end
