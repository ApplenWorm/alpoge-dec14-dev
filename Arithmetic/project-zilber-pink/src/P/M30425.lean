module

public import P.M60858

namespace w357961.w534253.w357961.w080701.w036615
export _root_.w357961.w080701.w036615 (Is w932892 top)
end w357961.w534253.w357961.w080701.w036615
namespace w357961.w534253.w357961.w080701.w036615.Is
export _root_.w357961.w080701.w036615.Is (top)
end w357961.w534253.w357961.w080701.w036615.Is
namespace w357961.w534253.w357961.w080701.v050344
export _root_.w357961.w080701.v050344 (v187697 on)
end w357961.w534253.w357961.w080701.v050344
namespace w357961.w534253.w357961.w080701.Indep
export _root_.w357961.w080701.Indep (symm)
end w357961.w534253.w357961.w080701.Indep
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w328863 w890365 w887121 v777704 w394038)
end w357961.w534253.w357961.w080701
namespace w357961.w534253.w357961.w080701.w369767
export _root_.w357961.w080701.w369767 (w503276)
end w357961.w534253.w357961.w080701.w369767
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w534253.w357961.w080701.w115140
open _root_.w357961 _root_.w357961.w080701

open w903466 v767560

variable {K : Type} [Field K] {W : w058570 K} [W.IsDense]
  {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

private theorem w978299 {Δ Θ : Type} {Z : w131897 → Δ} {Z' : w131897 → Θ} (h : Indep Z Z') {y : W.M.F}
    (hy : v050344 Z y) :
    w530770 y (w851296 W (v908891 Z Z')) = w530770 y (w851296 W Z) := by
  rw [(w878789 h).1, w903466.w661912, w903466.w044525,
    w316527 h.symm (w386961 h.2.1) (w866599 h.2.1) (w866599 h.1) hy, w903466.w044525]

theorem w535709 {a c : (w131897 → Γ) → W.M.F} (ha : w762319 a) (hc : w762319 c) (flat : Le c c)
    (compl : ∀ E, w369767 E → a E ⊞₂ c E = w851296 W E) {E E' : w131897 → Γ} (hE : w369767 (v908891 E E')) :
    ∃ a', a E' ⊞₂ a' = 0 ∧ (∀ v, v050344 E v → w903466.w478944 (a E') a' v) ∧
      (∀ x, v050344 E' x → w521195 x → w530770 x (w851296 W E') ≤ w530770 x (a E') + w530770 x (c E') → w903466.w478944 (a E') a' x) ∧
      ∀ b, v050344 (fun ω => E ω + E' ω) b → w521195 b →
        w530770 b (w851296 W fun ω => E ω + E' ω) ≤ w530770 b (c fun ω => E ω + E' ω) → w903466.w478944 (a E') a' b := by
  have u1 := w812984 hE
  have w780697 := w949131 hE
  have ind := w882778 hE
  have w197837 := (w882778 (w298491 hE)).symm
  have w954925 := w882778 (w082672 hE)
  obtain ⟨B, hB, -⟩ := w369767.w503276 hE (Z := fun _ : w131897 => ()) (by
    obtain ⟨I, hI⟩ := hE.1
    exact w188743 (I' := ∅) hI (fun _ _ _ => rfl) (Finset.disjoint_empty_right I))
  obtain ⟨B₁, hB₁, w916795⟩ := w369767.w503276 u1 ind
  obtain ⟨B₂, hB₂, w297010⟩ := w369767.w503276 w780697 (Indep.symm ind)
  obtain ⟨B₃, w028606, w551805⟩ := w369767.w503276 w780697 (Indep.symm w197837)
  obtain ⟨B₄, w654516, w564963⟩ := w369767.w503276 u1 w954925
  have w461042 := w866599 (W := W) u1.1
  have w824006 := w386961 (W := W) u1.1
  have w504650 : ∀ {y : W.M.F} {Δ : Type} {Z : w131897 → Δ}, v050344 Z y → w704569 Z (v908891 E E') → B.w662836 y :=
    fun hy w512847 => v050344.on (v050344.mono hy w512847) hB.ge
  have fst : w704569 E (v908891 E E') := fun _ _ => congrArg Prod.fst
  have snd : w704569 E' (v908891 E E') := fun _ _ => congrArg Prod.snd
  have zero : ∀ {B' : w036615} {Δ : Type} {Z : w131897 → Δ} {x y : W.M.F}, B'.Is Z → w521195 x → v050344 Z x →
      w036615.w932892 W B' y → w903466.w530770 y x = 0 := fun w512847 hx fx hy =>
    (w903466.w044525 _ _).trans (w887121 hx (v050344.on fx w512847.ge) hy)
  set w972207 := w903466.box (w851296 W E) (c E') with hxc
  have top : w903466.box (a E') w972207 = w036615.top W B := by
    have h₁ := (w890365 w824006 (v050344.on w461042 hB₁.ge)
      (v050344.v187697 (hc.eqv.v062926 w780697) w916795) (v050344.v187697 (ha.eqv.v062926 w780697) w916795)).2
    rw [w036615.Is.top hB, (w878789 ind).1, ← compl E' w780697, hxc,
      w903466.w661912, ← h₁, w903466.w661912 (c E')]
  have cm := v387518 ⟨ha.w252960 E' w780697, w504650 (ha.eqv.v062926 w780697) snd⟩
    ⟨w328863 w824006 (v050344.on w461042 hB₁.ge) (v050344.v187697 (hc.eqv.v062926 w780697) w916795)
      (hc.w252960 E' w780697), (w607628 B).1.box _ (w504650 w461042 fst) _ (w504650 (hc.eqv.v062926 w780697) snd)⟩ top
  refine ⟨_, cm.1, fun v w573381 => ?_, fun x hx w733626 hle => ?_, fun b hb nb hle => ?_⟩
  · rw [← cm.1.w083920, cm.2.2.2 v (w504650 w573381 fst), w036615.Is.top hB, w978299 ind w573381]
    linarith [zero hB₂ (ha.w252960 E' w780697) (ha.eqv.v062926 w780697) (v050344.v187697 w573381 w297010),
      zero hB₂ (hc.w252960 E' w780697) (hc.eqv.v062926 w780697) (v050344.v187697 w573381 w297010), w903466.w828581 v (w851296 W E) (c E')]
  · rw [← cm.1.w083920, cm.2.2.2 x (w504650 hx snd), w036615.Is.top hB,
      w715882 (Z' := v908891 E' E) (fun _ _ e => by simp_all) (fun _ _ e => by simp_all),
      w978299 ind.symm hx]
    linarith [zero hB₁ w824006 w461042 (v050344.v187697 hx w916795), w903466.w828581 x (w851296 W E) (c E')]
  · have hu := w504650 hb fun _ _ => congrArg fun z : Γ × Γ => z.1 + z.2
    have assoc := (w890365 (hc.w252960 E' w780697) (v050344.on (hc.eqv.v062926 w780697) hB₂.ge)
      (v050344.v187697 (hc.eqv.v062926 u1) w297010) (v050344.v187697 (ha.eqv.v062926 u1) w297010)).2
    have split : w972207 = w903466.box (a E) (w903466.box (c fun ω => E ω + E' ω) (c E')) := by
      rw [flat E E' hE, hxc, ← compl E u1, w903466.w661912 (a E),
        w903466.w661912 (w903466.box (c E) (a E)), w903466.w661912 (a E), w903466.w661912 (c E) (c E'),
        assoc]
    rw [← cm.1.w083920, cm.2.2.2 b hu, w036615.Is.top hB,
      w715882 (Z' := v908891 (fun ω => E ω + E' ω) E')
        (fun _ _ e => by
          simp only [v908891, Prod.mk.injEq] at e ⊢
          exact ⟨by rw [e.2] at e; exact add_right_cancel e.1, e.2⟩)
        (fun _ _ e => by simp_all [v908891]),
      w978299 w197837 hb, ← hxc, split]
    linarith [zero w028606 (ha.w252960 E' w780697) (ha.eqv.v062926 w780697) (v050344.v187697 hb w551805),
      zero w028606 (hc.w252960 E' w780697) (hc.eqv.v062926 w780697) (v050344.v187697 hb w551805),
      zero w654516 (ha.w252960 E u1) (ha.eqv.v062926 u1) (v050344.v187697 hb w564963),
      w903466.w828581 b (a E) (w903466.box (c fun ω => E ω + E' ω) (c E')),
      w903466.w828581 b (c fun ω => E ω + E' ω) (c E')]

theorem w454546 {a c x b : (w131897 → Γ) → W.M.F} (ha : w762319 a) (hc : w762319 c) (hx : w762319 x) (hb : w762319 b)
    (hxb : w762319 fun E => x E ⊞₂ b E) (flat : Le c c) (w915873 : Le x x) (le : Le x fun E => x E ⊞₂ b E)
    (neg : ∀ E, w369767 E → x (fun ω => -E ω) = x E) (compl : ∀ E, w369767 E → a E ⊞₂ c E = w851296 W E)
    (add : ∀ E, w369767 E → w530770 (x E) (w851296 W E) ≤ w530770 (x E) (a E) + w530770 (x E) (c E))
    (w821279 : ∀ E, w369767 E → w530770 (b E) (w851296 W E) ≤ w530770 (b E) (c E)) (ϱ : ℝ≥0) {E E' : w131897 → Γ}
    (hE : w369767 (v908891 E E')) :
    w831599 E ((x E' ⊞₂ ϱ • a E') ⊞₂ ((x fun ω => E ω + E' ω) ⊞₂ b fun ω => E ω + E' ω)) = x E := by
  obtain ⟨a', w224517, p₁, p₂, p₃⟩ := w535709 ha hc flat compl hE
  have v₁ := w812984 hE
  have v₂ := w949131 hE
  have v₃ := w949131 (w082672 hE)
  have i₁ := w882778 (w082672 hE)
  have i₂ := w882778 (w298491 hE)
  set T : w131897 → Γ := fun ω => E ω + E' ω with hT
  have fa := (w140289 (X := W.M.F) E').1.smul ϱ _ (ha.eqv.v062926 v₂)
  have re : (x E' ⊞₂ ϱ • a E') ⊞₂ (x T ⊞₂ b T) = (x E' ⊞₂ (x T ⊞₂ b T)) ⊞₂ ϱ • a E' := by
    rw [w661912, (w408906 i₂.symm (hxb.w252960 _ v₃) (hxb.eqv.v062926 v₃) (hx.eqv.v062926 v₂) fa).2,
      w661912 _ (x E')]
  have w794211 : w903466.w478944 (a E') a' (x E' ⊞₂ (x T ⊞₂ b T)) := by
    rw [(w408906 i₂ (hx.w252960 _ v₂) (hx.eqv.v062926 v₂) (hx.eqv.v062926 v₃) (hb.eqv.v062926 v₃)).2,
      w661912 (x E'), w915873 E E' hE]
    exact w903466.w478944.box w224517 (w903466.w478944.box w224517 (p₁ _ (hx.eqv.v062926 v₁))
      (p₂ _ (hx.eqv.v062926 v₂) (hx.w252960 _ v₂) (add _ v₂)))
      (p₃ _ (hb.eqv.v062926 v₃) (hb.w252960 _ v₃) (w821279 _ v₃))
  have sh : x E' ⊞₂ (x T ⊞₂ b T) = x E ⊞₂ (x T ⊞₂ b T) := by
    simpa only [hT, neg_add_cancel_left, neg E v₁] using
      le (fun ω => -E ω) T (w523873 (w082672 hE) ((Equiv.neg Γ).prodCongr (Equiv.refl Γ)))
  have K := w140289 (X := W.M.F) E
  rw [w831599, w394038 K.1 K.2 (z' := x E) fun v w573381 => ?_]
  · exact w999090 (K.1.w014900 K.2) (hx.eqv.v062926 v₁)
  rw [re, w044525, w903466.w478944.w828581 (w586972 w224517 ϱ) (w794211.v391426 ϱ) ((p₁ v w573381).v391426 ϱ), sh,
    w044525 v, w044525 v, w145035 (w882778 hE).symm ((ha.w252960 _ v₂).smul ϱ) fa w573381, add_zero,
    w661912, w316527 i₁.symm (hxb.w252960 _ v₃) (hxb.eqv.v062926 v₃) (hx.eqv.v062926 v₁) w573381]

end w357961.w534253.w357961.w080701.w115140
