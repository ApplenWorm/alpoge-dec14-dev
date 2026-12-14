module
public import P.M25131
public import P.M90104
public import P.M86804
public import P.M94142
public import P.M93608
public import P.M07097
public import P.M87874

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace w883580.Field
open w357961 w903466 v767560 w080701

namespace v166225
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w789412 (p : v921748 L) {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) :
    (h.res p).red S = h.w858548 p.1.ι S :=
  h.w509221 p S

theorem w176756 (p : v921748 L) (y : h.W.M.F) (a : ℝ) : (h.w420401 p y).step a = (h.res p).red (y.step a) := by
  simp only [v166225.w420401, w507421.w420401, w560912.w040377]

theorem w463663 {J : Type} [Fintype J] [DecidableEq J] (P : Nat.Primes) (ι : 𝓞 L →+* w637941 P)
    (A : J → h.W.M.Sub Unit) : h.w858548 ι (w904492.w264436 A) ≤ w904492.w264436 fun j => h.w858548 ι (A j) := by
  unfold w904492.w264436
  refine le_iInf fun j => (h.w262759 ι (iInf_le _ j)).trans ?_
  have h4 := h.w255849 ι (fun (_ : Unit) (i : J) => if i = j then (1 : 𝓞 L) else 0) (⊤ : h.W.M.Sub J) (A j)
  rw [top_inf_eq] at h4
  convert h4.trans inf_le_right using 3
  · congr 1
    ext a b
    by_cases hb : b = j <;> simp [hb, toF, Matrix.map, Matrix.of_apply]
  · congr 1
    ext a b
    by_cases hb : b = j <;> simp [hb, Matrix.map, Matrix.of_apply]

theorem w332777 {k : ℕ} (E : h.w555175 k) (p : v921748 L) {E₁ E₂ : w904492.v999155 (h.A.res p.1.P).M k}
    (h₁ : E.w540751 p E₁) (h₂ : E.w540751 p E₂) : E₁ = E₂ := by
  rcases E₁ with ⟨g, dt, ap, z, R, it⟩
  rcases E₂ with ⟨g', w092209, ap', z', R', it'⟩
  obtain ⟨hg1, w922698, hR1⟩ := h₁
  obtain ⟨hg2, hz2, w043364⟩ := h₂
  have e1 : g = g' := funext fun v => (hg1 v).trans (hg2 v).symm
  have e2 : z = z' := funext fun v => (w922698 v).trans (hz2 v).symm
  have w694113 : R = R' := hR1.trans w043364.symm
  subst e1 e2 w694113
  rfl

theorem w569828 (n : ℕ) (f : ℕ → ℝ) : ∑ e ∈ Finset.Icc 1 n, f e = ∑ e ∈ Finset.range n, f (e + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← ih, Finset.sum_Icc_succ_top (by omega)]

def w650870 {k : ℕ} {K : Type} [Field K] {M' : w322504.{0} K} (E : h.w555175 k) (E' : w904492.v999155 M' k) : ℝ :=
  ∑ e ∈ Finset.Icc 1 (2 * E.w492462), (w322504.w553964 (E'.w915440 e) - w322504.w553964 (E.w915440 e))

variable {k : ℕ} (E : h.w555175 k) (p : v921748 L) (E' : w904492.v999155 (h.A.res p.1.P).M k)

theorem w864523 (hE : E.w540751 p E') (e : ℕ) : (h.res p).red (E.w915440 e) ≤ E'.w915440 e := by
  obtain ⟨hg, hz, hR⟩ := hE
  have h1 : E.w915440 e = (w982506.lam E.z E.R).v663963 ((w793363 E.w858857 E.R e).map (algebraMap (𝓞 L) L)) :=
    w797651 (algebraMap (𝓞 L) L) E.tov999155 E.w858857 E.cast E.one e
  have h2 : E'.w915440 e = (w982506.lam E'.z E'.R).v663963 ((w793363 E.w858857 E'.R e).map p.1.ι) :=
    w797651 p.1.ι E' E.w858857 hg E.one e
  rw [hR] at h2
  rw [h1, h2, h.w789412]
  have h3 := h.w255849 p.1.ι (w793363 E.w858857 E.R e) (⊤ : h.W.M.Sub (Fin e)) (w982506.lam E.z E.R)
  rw [top_inf_eq] at h3
  refine h3.trans (inf_le_right.trans (v747052.Sub.v698166 _ ?_))
  refine (h.w463663 p.1.P p.1.ι _).trans (le_of_eq ?_)
  unfold w982506.lam
  congr 1
  funext i
  rw [← h.w789412, ← h.w176756, hz]

theorem w661855 (hE : E.w540751 p E') : 0 ≤ h.w650870 E E' := by
  unfold w650870
  refine Finset.sum_nonneg fun e _ => sub_nonneg.2 ?_
  have h1 := w322504.w168669 (h.w864523 E p E' hE e)
  rwa [(h.res p).w884336] at h1

theorem w100921 (hE : E.w540751 p E') (q : L × L) (q' : w637941 p.1.P × w637941 p.1.P) (hq : q ≠ 0) (hq' : q' ≠ 0) :
    w225675 ((E'.h (h.A.res p.1.P).mass).v892529 q') ^ 2 = w225675 ((E.h h.W.mass).v892529 q) ^ 2 + 2 * h.w650870 E E' := by
  obtain ⟨hg, hz, hR⟩ := hE
  have w181890 : E'.w492462 = E.w492462 := by unfold w904492.v999155.w492462; rw [hR]
  have s1 := w904492.v999155.w584842 E' hq'
  have s2 := w904492.v999155.w584842 E.tov999155 hq
  have hm : ∀ v, (E'.z v).v463997 = (E.z v).v463997 := fun v => by rw [hz v]; exact (h.w194888 p _).1
  have m1 : (h.A.res p.1.P).M.v296260 = 1 := (h.A.res p.1.P).mass
  have w066881 : h.W.M.v296260 = 1 := h.W.mass
  simp only [hm, w181890, m1] at s1
  rw [w066881] at s2
  rw [w650870, w569828, Finset.sum_sub_distrib, s1, s2]
  simp only [w904492.v999155.h]
  ring

theorem w341980 : ∃ c : ℝ, ∀ w809109 ≥ c, h.w085846 w809109 := by
  classical
  obtain ⟨c, hc⟩ := w508407.w470306 h
  refine ⟨max c 0, fun w809109 w916902 k E => ?_⟩
  let ex : v921748 L → ℝ := fun p =>
    if hx : ∃ E' : w904492.v999155 (h.A.res p.1.P).M k, E.w540751 p E' then h.w650870 E hx.choose else 0
  have hex : ∀ p (E' : w904492.v999155 (h.A.res p.1.P).M k), E.w540751 p E' → ex p = h.w650870 E E' := by
    intro p E' hE
    have hx : ∃ E'' : w904492.v999155 (h.A.res p.1.P).M k, E.w540751 p E'' := ⟨E', hE⟩
    simp only [ex, dif_pos hx]
    rw [h.w332777 E p hx.choose_spec hE]
  refine ⟨ex, fun p => ?_, fun s => ?_, fun p E' hE => ⟨fun q q' hq hq' => ?_, fun q hq => ?_⟩⟩
  · simp only [ex]
    split_ifs with hx
    · exact h.w661855 E p _ hx.choose_spec
    · exact le_rfl
  · have hsub : ∑ p ∈ s, ex p * h.w866283 p =
        ∑ p ∈ s.filter (fun p => ∃ E' : w904492.v999155 (h.A.res p.1.P).M k, E.w540751 p E'), ex p * h.w866283 p := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs with hx
      · rfl
      · simp [ex, dif_neg hx]
    rw [hsub]
    refine (hc E _ ex fun p hp => ?_).trans ?_
    · have hx := (Finset.mem_filter.1 hp).2
      exact ⟨hx.choose, hx.choose_spec, by simp only [ex, dif_pos hx]; rfl⟩
    · have w463900 : 0 ≤ Real.log (2 * E.H * E.w492462) := by
        rcases Nat.eq_zero_or_pos E.w492462 with h0 | h0
        · simp [h0]
        · apply Real.log_nonneg
          have e1 : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
          have e2 : (1 : ℝ) ≤ E.w492462 := by exact_mod_cast h0
          nlinarith
      have hcc : c ≤ w809109 := le_trans (le_max_left _ _) w916902
      have key : c * (E.w492462 : ℝ) ^ 2 * Real.log (2 * E.H * E.w492462) ≤ w809109 * (E.w492462 : ℝ) ^ 2 * Real.log (2 * E.H * E.w492462) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcc (by positivity)) w463900
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [hex p E' hE]
    exact h.w100921 E p E' hE q q' hq hq'
  · rw [hex p E' hE]
    exact w693467.w426773 h E p E' hE q hq

end v166225

end w883580.Field
