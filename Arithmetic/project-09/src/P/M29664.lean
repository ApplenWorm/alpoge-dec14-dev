module

public import P.M13429

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w115140
open w903466 v767560
variable {K : Type} [Field K] {W : w058570 K} [W.IsDense] {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

theorem w535709 {a c : (w131897 → Γ) → W.M.F} (ha : w762319 a) (hc : w762319 c) (flat : Le c c)
    (compl : ∀ E, w369767 E → a E ⊞₂ c E = w851296 W E) {E E' : w131897 → Γ} (hE : w369767 (v908891 E E')) :
    ∃ a', a E' ⊞₂ a' = 0 ∧ (∀ v, v050344 E v → w903466.w478944 (a E') a' v) ∧
      (∀ x, v050344 E' x → w521195 x → w530770 x (w851296 W E') ≤ w530770 x (a E') + w530770 x (c E') → w903466.w478944 (a E') a' x) ∧
      ∀ b, v050344 (fun ω => E ω + E' ω) b → w521195 b →
        w530770 b (w851296 W fun ω => E ω + E' ω) ≤ w530770 b (c fun ω => E ω + E' ω) → w903466.w478944 (a E') a' b := by
  obtain ⟨Z, -, w512847⟩ := w264918 Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.w503276 w512847.symm
  have u₁ := w812984 hE
  have w188269 := w949131 hE
  have ind := w882778 hE
  have w461016 := w882778 (w082672 hE)
  have ind₂ := w882778 (w298491 hE)
  have u₃ := w949131 (w082672 hE)
  have w123209 : ∀ v : W.M.F, v050344 E v → B.w662836 v := fun v w573381 =>
    (w573381.mono (Z' := v908891 E E') fun _ _ e => congrArg Prod.fst e).on hB.ge
  have w442274 : ∀ v : W.M.F, v050344 E' v → B.w662836 v := fun v w573381 =>
    (w573381.mono (Z' := v908891 E E') fun _ _ e => congrArg Prod.snd e).on hB.ge
  have w885844 : ∀ v : W.M.F, v050344 (fun ω => E ω + E' ω) v → B.w662836 v := fun v w573381 =>
    (w573381.mono (Z' := v908891 E E') fun _ _ e => congrArg (fun z : Γ × Γ => z.1 + z.2) e).on hB.ge
  have F₁ := w866599 (W := W) u₁.1
  have F₂ := w866599 (W := W) w188269.1
  have top : B.top W = w851296 W E ⊞₂ w851296 W E' := hB.top.trans (w878789 ind).1
  have sum : a E' ⊞₂ (w851296 W E ⊞₂ c E') = B.top W := by
    rw [w661912 (a E'), ← (w408906 ind (w386961 u₁.1) F₁ (hc.eqv.v062926 w188269) (ha.eqv.v062926 w188269)).2,
      w661912 (c E'), compl E' w188269, top]
  obtain ⟨w224517, -, -, w990904⟩ := v387518 ⟨ha.w252960 _ w188269, w442274 _ (ha.eqv.v062926 w188269)⟩
    ⟨(w025576 ind (w386961 u₁.1) F₁ (hc.eqv.v062926 w188269)).2 (hc.w252960 _ w188269),
      (w607628 B).1.box _ (w123209 _ F₁) _ (w442274 _ (hc.eqv.v062926 w188269))⟩ sum
  have par : ∀ u, B.w662836 u → w530770 u (w851296 W E ⊞₂ w851296 W E') ≤ w530770 u (a E') + w530770 u (w851296 W E ⊞₂ c E') →
      w903466.w478944 (a E') ((w851296 W E ⊞₂ c E') ⊞₂ B.v480196 W) u := fun u hu h =>
    (w224517.w584887 u).1 ((w990904 u hu).2 (top ▸ h))
  refine ⟨_, w224517, fun v w573381 => par v (w123209 v w573381) ?_, fun x hx hN h => par x (w442274 x hx) ?_,
    fun b hb hN h => par b (w885844 b hb) ?_⟩
  · rw [w661912 (w851296 W E), w661912 (w851296 W E), w044525 v, w044525 v, w044525 v,
      w316527 ind.symm (w386961 w188269.1) F₂ F₁ w573381, w316527 ind.symm (hc.w252960 _ w188269) (hc.eqv.v062926 w188269) F₁ w573381,
      w145035 ind.symm (ha.w252960 _ w188269) (ha.eqv.v062926 w188269) w573381, zero_add]
  · rwa [w044525 x (_ ⊞₂ _), w044525 x (_ ⊞₂ _), w316527 ind (w386961 u₁.1) F₁ F₂ hx,
      w316527 ind (w386961 u₁.1) F₁ (hc.eqv.v062926 w188269) hx, w044525 _ x, w044525 _ x]
  · have w154686 : w851296 W E ⊞₂ c E' = ((c fun ω => E ω + E' ω) ⊞₂ c E') ⊞₂ a E := by
      rw [flat E E' hE, ← compl E u₁, w661912 (a E), w661912 _ (c E'), w661912 _ (c E'),
        (w408906 ind.symm (hc.w252960 _ w188269) (hc.eqv.v062926 w188269) (hc.eqv.v062926 u₁) (ha.eqv.v062926 u₁)).2]
    have h₁ := w828581 b ((c fun ω => E ω + E' ω) ⊞₂ c E') (a E)
    have h₂ := w828581 b (c fun ω => E ω + E' ω) (c E')
    rw [w145035 w461016.symm hN hb (ha.eqv.v062926 u₁)] at h₁
    rw [w145035 ind₂.symm hN hb (hc.eqv.v062926 w188269)] at h₂
    rw [← w291415 E E' hE, w661912, w044525, w316527 ind₂ (w386961 w188269.1) F₂ (w866599 u₃.1) hb, w044525, w154686,
      w145035 ind₂.symm hN hb (ha.eqv.v062926 w188269)]
    linarith

theorem w454546 {a c x b : (w131897 → Γ) → W.M.F} (ha : w762319 a) (hc : w762319 c) (hx : w762319 x) (hb : w762319 b)
    (hxb : w762319 fun E => x E ⊞₂ b E) (flat : Le c c) (w915873 : Le x x) (le : Le x fun E => x E ⊞₂ b E)
    (neg : ∀ E, w369767 E → x (fun ω => -E ω) = x E) (compl : ∀ E, w369767 E → a E ⊞₂ c E = w851296 W E)
    (add : ∀ E, w369767 E → w530770 (x E) (w851296 W E) ≤ w530770 (x E) (a E) + w530770 (x E) (c E))
    (w821279 : ∀ E, w369767 E → w530770 (b E) (w851296 W E) ≤ w530770 (b E) (c E)) (ϱ : ℝ≥0) {E E' : w131897 → Γ} (hE : w369767 (v908891 E E')) :
    w831599 E ((x E' ⊞₂ ϱ • a E') ⊞₂ ((x fun ω => E ω + E' ω) ⊞₂ b fun ω => E ω + E' ω)) = x E := by
  obtain ⟨a', w224517, w880548, w230980, w411916⟩ := w535709 ha hc flat compl hE
  have u₁ := w812984 hE
  have w188269 := w949131 hE
  have w461016 := w882778 (w082672 hE)
  have ind₂ := w882778 (w298491 hE)
  have u₃ := w949131 (w082672 hE)
  set S : w131897 → Γ := fun ω => E ω + E' ω with hS
  have w013764 := (w140289 (X := W.M.F) E').1.smul ϱ _ (ha.eqv.v062926 w188269)
  have split : (x E' ⊞₂ ϱ • a E') ⊞₂ (x S ⊞₂ b S) = (x E' ⊞₂ (x S ⊞₂ b S)) ⊞₂ ϱ • a E' := by
    rw [w661912, (w408906 ind₂.symm (hxb.w252960 _ u₃) (hxb.eqv.v062926 u₃) (hx.eqv.v062926 w188269) w013764).2, w661912 _ (x E')]
  have w403448 : w903466.w478944 (a E') a' (x E' ⊞₂ (x S ⊞₂ b S)) := by
    rw [(w408906 ind₂ (hx.w252960 _ w188269) (hx.eqv.v062926 w188269) (hx.eqv.v062926 u₃) (hb.eqv.v062926 u₃)).2, w661912 (x E'),
      w915873 E E' hE]
    exact w903466.w478944.box w224517
      (w903466.w478944.box w224517 (w880548 _ (hx.eqv.v062926 u₁)) (w230980 _ (hx.eqv.v062926 w188269) (hx.w252960 _ w188269) (add _ w188269)))
      (w411916 _ (hb.eqv.v062926 u₃) (hb.w252960 _ u₃) (w821279 _ u₃))
  have shift : x E' ⊞₂ (x S ⊞₂ b S) = x E ⊞₂ (x S ⊞₂ b S) := by
    have := le (fun ω => -E ω) S (w523873 (w082672 hE) ((Equiv.neg Γ).prodCongr (Equiv.refl Γ)))
    simpa only [hS, neg_add_cancel_left, neg E u₁] using this
  have cone := w140289 (X := W.M.F) E
  rw [w831599, w394038 cone.1 cone.2 (z' := x E) fun v w573381 => ?_]
  · exact w999090 (cone.1.w014900 cone.2) (hx.eqv.v062926 u₁)
  · rw [split, w044525, w903466.w478944.w828581 (w586972 w224517 ϱ) (w403448.v391426 ϱ) ((w880548 v w573381).v391426 ϱ), shift,
      w044525 v, w044525 v, w145035 (w882778 hE).symm ((ha.w252960 _ w188269).smul ϱ) w013764 w573381, add_zero, w661912,
      w316527 w461016.symm (hxb.w252960 _ u₃) (hxb.eqv.v062926 u₃) (hx.eqv.v062926 u₁) w573381]

end w357961.w080701.w115140
