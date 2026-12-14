import P.M87277
import P.M50120

noncomputable section

namespace w439130.w902588.Height

open Module
open scoped NNReal Classical

namespace w452501

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [w030724 Ω F]

theorem w438283 (hc : w325526) (X : Frame Ω F) (c n : ℤ) {s : F} (hs0 : s ≠ 0) :
    (X.R n 0).map (LinearMap.mul Ω F s) = X.R (c + n) (-(v964276 Ω s + c • X.K)) := by
  have hM := hc.w633397
  have hI := hc.w335429
  have hds : ∀ P : w877358 Ω F, (v964276 Ω s + c • X.K) P = P.v121985 s + c * X.K P := fun P => by
    simp [v432712 hc.w907986 hs0]
  ext p
  simp only [Submodule.mem_map, LinearMap.mul_apply']
  unfold Frame.R
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [hI] at hq ⊢
    intro P
    have h1 := P.w058150 hM ((P.w428718 hs0).2 le_rfl) (hq P)
    refine P.w826404 ?_ h1
    simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul, hds,
      add_zero, add_mul]
    omega
  · intro hp
    refine ⟨p / s, ?_, mul_div_cancel₀ p hs0⟩
    rw [hI] at hp ⊢
    intro P
    by_cases hp0 : p = 0
    · simp [hp0, w877358.w919951]
    have h1 := (P.w428718 hp0).1 (hp P)
    refine (P.w428718 (div_ne_zero hp0 hs0)).2 ?_
    rw [P.w620740 hM hp0 hs0]
    simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul, hds,
      add_zero, add_mul] at h1 ⊢
    omega

end w452501

open w452501

theorem w905964 : w318098 := by
  intro hc ha hb hn L Ω F _ _ _ _ _ _ t ht hg C c w009678 s hs hs0
  have hdl := ha.degree L Ω t ht F F F
  have hI := hc.w335429
  obtain ⟨E, hE⟩ : ∃ E : v211053 Ω F, E = v964276 Ω s + c • C.X.K := ⟨_, rfl⟩
  have w076856 : (0 : v211053 Ω F) ≤ E := Finsupp.le_def.2 fun P => by
    have h1 := (hI Ω F _ s).1 hs P
    rw [P.w428718 hs0] at h1
    simp only [hE, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, v432712 hc.w907986 hs0,
      Finsupp.coe_zero, Pi.zero_apply, add_zero] at h1 ⊢
    omega
  have w187450 := hc.w350606 Ω F C.X
  have w795580 : E.v957260 = c * (2 * w236986 Ω F - 2) := by
    rw [hE, v211053.w763942, v211053.w276862, hc.w962636 Ω F s hs0, w187450, zero_add]
  refine ⟨E, w076856, w795580, fun n hn2 => ?_⟩
  obtain ⟨w632474, -, -, -, mulC⟩ := hb L Ω F t ht hg C c w009678
  obtain ⟨w579996, -, -, -, -⟩ := hb L Ω F t ht hg C n hn2
  obtain ⟨w348002, -, -, -, -⟩ := hb L Ω F t ht hg C (c + n) (by omega)
  have w428092 := w438283 hc C.X c n hs0
  rw [← hE] at w428092
  have hle : C.X.R (c + n) (-E) ≤ C.X.R (c + n) 0 :=
    w916034 hI (Finsupp.le_def.2 fun P => by
      have := Finsupp.le_def.1 w076856 P
      simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.coe_zero, Pi.zero_apply] at this ⊢
      omega)
  have w528758 : w092911 (C.ν (c + n)) ((C.X.R n 0).map (LinearMap.mul Ω F s)) := by
    rw [w428092]; exact hdl.sub _ _ _ w348002 hle
  have bound : ∀ b : w267866 L t, ∀ v ∈ C.X.R c 0, ∀ q ∈ C.X.R n 0,
      C.ν (c + n) b (v * q) ≤ C.ν c b v * C.ν n b q := fun b v w573381 q hq => (mulC n hn2 b v w573381 q hq).1
  have pos : ∀ b : w267866 L t, 0 < C.ν c b s := fun b => by
    obtain ⟨r, e, w477261, w041700⟩ := w632474.1 b
    rw [← w477261] at hs
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hs
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra h
      push Not at h
      exact hs0 (by simp [h])
    rw [w041700 a]
    exact lt_of_lt_of_le (by simpa [pos_iff_ne_zero] using hi) (Finset.le_sup (Finset.mem_univ i))
  have hml := hdl.map_le (C.ν n) (C.ν (c + n)) (LinearMap.mul Ω F s) (C.X.R n 0) (fun b => C.ν c b s)
    w579996 w528758 pos (hdl.line (C.ν c) (C.X.R c 0) s w632474 hs hs0).1
    (fun b q hq => by rw [LinearMap.mul_apply']; exact bound b s hs q hq)
  have w441061 : C.X.R n 0 ⊓ LinearMap.ker (LinearMap.mul Ω F s) = ⊥ := by
    rw [LinearMap.ker_eq_bot.2 (mul_right_injective₀ hs0), inf_bot_eq]
  rw [w441061, (hn L Ω t ht F (C.ν n) (C.X.R n 0) 0 w579996).1, w428092] at hml
  have hrk := hc.w556807 Ω F ((c + n) • C.X.K + -E) (by
    rw [v211053.w763942, v211053.w276862, v211053.w354840, w795580, w187450]; nlinarith)
  rw [v211053.w763942, v211053.w276862, v211053.w354840, w795580, w187450] at hrk
  have w419971 : (finrank Ω (C.X.R (c + n) (-E)) : ℝ) = (2 * n - 1) * (w236986 Ω F - 1) := by
    have h2 : ((finrank Ω (C.X.R (c + n) (-E)) : ℤ) : ℝ) = ((2 * n - 1) * (w236986 Ω F - 1) : ℤ) := by
      unfold Frame.R; rw [hrk]; ring_nf
    push_cast at h2
    exact h2
  refine ⟨?_, fun a hna => ?_⟩
  · unfold v201174 w525959
    rw [neg_zero, ← w419971]
    linarith
  · have w971250 := (hn L Ω t ht F (C.ν c) (C.X.R c 0) 0 w632474).2.2.2 s hs hs0
    have hsub : (Ω ∙ s) ≤ C.X.R c 0 := (Submodule.span_singleton_le_iff_mem _ _).2 hs
    have w158693 : w092911 (C.ν (c + n)) (Submodule.map₂ (LinearMap.mul Ω F) (Ω ∙ s) (C.X.R n 0)) := by
      rw [Submodule.map₂_span_singleton_eq_map]; exact w528758
    have w342257 := hdl.tensor (C.ν c) (C.ν n) (C.ν (c + n)) (LinearMap.mul Ω F) (Ω ∙ s) (C.X.R n 0) _ _
      (hdl.sub _ _ _ w632474 hsub) w579996 w158693
      (fun b v w573381 q hq => by rw [LinearMap.mul_apply']; exact bound b v (hsub w573381) q hq) w971250 hna
    rwa [Submodule.map₂_span_singleton_eq_map, w428092, neg_add_eq_sub] at w342257

end w439130.w902588.Height
