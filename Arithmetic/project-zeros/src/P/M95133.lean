module

public import P.M77476
public import P.M14988
public import P.M37888

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem w999083 {X : Type*} [MetricSpace X] [w903466 X] (x y : X) : w530770 x y = w530770 y x := by
  simp only [w530770, dist_comm]
  ring

private theorem w129084 (E : w541013 L) (hE : E.v364617 7) :
    (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) ≤ E.sc.T := by
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w019127 : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.w472339
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.p.1.P.prop.one_lt.le
  have hP0 : (0 : ℝ) < (E.P : ℝ) := lt_of_lt_of_le one_pos hP1
  have htop : ((E.top : ℕ) : ℝ) = (E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by simp [w541013.top]
  rw [htop, Real.log_pow]
  have w011886 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos hP0 _) E.pow_le
  have w985095 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos w019127).trans (by linarith)
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have w810743 : E.Z ≤ E.Z ^ 6 := by
    calc E.Z = E.Z ^ 1 := (pow_one _).symm
      _ ≤ E.Z ^ 6 := pow_le_pow_right₀ w081952 (by norm_num)
  calc (Fintype.card E.w.D : ℝ) * (⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ))
        = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := by
        apply mul_le_mul hceil (w011886.trans w985095) _ (by positivity)
        exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hP1)
    _ ≤ E.Z ^ 7 := by
        nlinarith [mul_nonneg (sub_nonneg.2 w810743) (by linarith : (0 : ℝ) ≤ E.Z - 1),
          mul_nonneg w019127.le (by linarith [E.w472339] : (0 : ℝ) ≤ E.Z - 2)]
    _ ≤ E.sc.T := hE.2.1

theorem w922576 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r : ℕ) (a : ν → w354910 L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, w131897 → w778835 E.w.D (q i)) (Ê : ν → w131897 → w778835 E.w.D (E.P ^ r)) {Γ : Type} [Fintype Γ]
      (V : w131897 → Γ) (z : E.w.W.M.F), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (m : ℝ) ≤ E.Z →
      (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.w323743 m (a i) (q i)) → (∀ i, E.w328791 m r (E.Z ^ k')⁻¹ (a i)) →
      (∀ i, E.v886155 m r (q i)) → E.w295295 X → w369767 (fun ω => ((fun i => Ê i ω), V ω)) →
      (∀ i, v780494 (fun ω => Ê i ω ≠ E.v163401 r (X i) ω) ≤ E.sc.τ / 8) → E.v970510 z → w225675 z ≤ E.Z ^ κ → v050344 V z →
      w530770 (E.S.v040221 (E.w158919 a q X)) (E.S.v040221 z) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, w253493⟩ := w722392 (L := L) κ (k + κ + 1)
  obtain ⟨c₂, hST⟩ := w175363.w745175 (L := L) κ (k + 1)
  refine ⟨k', max (max c₁ c₂) 7, ?_⟩
  intro E hE ν _ _ m r a q _ X Ê Γ _ V z hν _hm hr w363919 w918993 w930558 hX w542075 w763468 hz w815141 hzV
  have w371426 : E.v364617 c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have w463963 : E.v364617 c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have w327930 : E.v364617 7 := hE.mono (le_max_right _ _)
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w019127 : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.w472339
  have w578864 : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have h5 : (r : ℝ) ≤ E.Z ^ 5 := hr.trans (pow_le_pow_right₀ w081952 (by norm_num))
    exact_mod_cast h5.trans (Nat.le_ceil _)
  obtain ⟨w220291, w213188, hres⟩ := w219128.w591237 E r w578864 Ê V w542075
  have w367671 : ∀ i, q i ≤ E.top := fun i => by
    rcases (w930558 i).2.2 with h | h
    · exact le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _))) h
    · exact h.le
  have w738224 : ∀ i, E.v886155 m r E.top := fun i =>
    ⟨(w930558 i).1.trans (by exact_mod_cast w367671 i), (w930558 i).2.1.trans (w367671 i), Or.inr rfl⟩
  have w472528 : ∀ i, E.w323743 m (a i) E.top := fun i => by
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := w363919 i
    exact ⟨h1, h2, h3, h4, h5.trans (by exact_mod_cast w367671 i), w129084 E w327930⟩
  haveI : ∀ i : ν, NeZero ((fun _ : ν => E.top) i) := fun _ => E.w278884
  have hXs : E.w295295 (q := fun _ : ν => E.top) w220291 := w063112.w812984 (E := fun ω i => w220291 i ω) (E' := V) w213188
  have w646015 : ∀ i, v780494 (fun o => E.v163401 r (X i) o ≠ E.v163401 r (w220291 i) o) ≤ E.sc.τ / 8 := fun i => by
    rw [hres i]
    have he : (fun o => E.v163401 r (X i) o ≠ Ê i o) = (fun o => Ê i o ≠ E.v163401 r (X i) o) :=
      funext fun o => propext ne_comm
    rw [he]
    exact w763468 i
  have hdist := w253493 E w371426 m r a q (fun _ => E.top) X w220291 hν w363919 w472528 w918993 w930558 w738224 hX hXs w646015
  have w237077 := hST E w463963 m a (fun _ => E.top) w220291 V z hν w472528 w213188 hz hzV
  have hlip := w366186 (E.S.v040221 z) (E.S.v040221 (E.w158919 a q X))
    (E.S.v040221 (E.w158919 a (fun _ => E.top) w220291))
  have w254702 : w225675 (E.S.v040221 z) = w225675 z := w920300.w379801.w704844.w659298 (S := E.S) z
  have hκ : E.Z ^ κ * (E.Z ^ (k + κ + 1))⁻¹ = (E.Z ^ (k + 1))⁻¹ := by
    rw [show k + κ + 1 = κ + (k + 1) by ring, pow_add, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ w019127.ne'), one_mul]
  have w032394 : w225675 (E.S.v040221 z) * dist (E.S.v040221 (E.w158919 a q X)) (E.S.v040221 (E.w158919 a (fun _ => E.top) w220291)) ≤
      (E.Z ^ (k + 1))⁻¹ := by
    rw [w254702, ← hκ]
    exact mul_le_mul w815141 hdist dist_nonneg (by positivity)
  have hfin : 2 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    have h1 : 0 < (E.Z ^ k)⁻¹ := by positivity
    have h2 : 2 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one w019127]
      linarith [E.w472339]
    nlinarith
  rw [w999083] at w237077 ⊢
  have h3 := (abs_le.mp hlip).2
  linarith

end w920300.w541013

end
