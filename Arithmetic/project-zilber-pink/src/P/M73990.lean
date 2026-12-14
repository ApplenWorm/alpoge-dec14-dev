module
public import P.M19620
public import P.M51880
public import P.M62551

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace w883580.Field
open w357961 w357961.w080701 w903466

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem w935414 {p : h.W.M.F} (hp : w610132 p) (I : Finset v642603) : (w036615.v114596 I).w932892 h.W p := by
  haveI := h.w175832
  have h0 : w964890 (∅ : Finset v642603) p := fun g _ _ _ => hp g
  have := h0.v187697 (W := h.W) (Finset.disjoint_empty_right I)
  simpa [w036615.w932892, w036615.v114596] using this

theorem w149585 {I J : Finset v642603} (hIJ : Disjoint I J) {u : h.W.M.F} (hu : w964890 J u) :
    (w036615.v114596 I).w932892 h.W u := by
  haveI := h.w175832
  have := hu.v187697 (W := h.W) hIJ
  simpa [w036615.w932892, w036615.v114596] using this

theorem w256782 {I : Finset v642603} {u : h.W.M.F} (hu : w964890 I u) : (w036615.v114596 I).w662836 u := by
  simpa [w036615.w662836, w036615.v114596] using hu

theorem w238597 (I : Finset v642603) :
    w848504 {y : h.W.M.F | w521195 y ∧ (w036615.v114596 I).w662836 y} := by
  have hc := (w607628 (X := h.W.M.F) (w036615.v114596 I)).1
  obtain ⟨_, hb, hs⟩ := h.w038301
  refine ⟨?_, ?_, ?_⟩
  · simp only [Set.mem_setOf_eq]
    exact ⟨fun p _ => by simp, hc.zero⟩
  · intro c x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    exact ⟨hs c x hx.1, hc.smul c x hx.2⟩
  · intro x hx y hy
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    exact ⟨hb x y hx.1 hy.1, hc.box x hx.2 y hy.2⟩

theorem w917598 : w062227 {y : h.W.M.F | w610132 y} := by
  have hc := (w070370 (X := h.W.M.F)).1
  refine ⟨hc.zero, hc.smul, hc.box, fun x _ y _ z hz => ?_⟩
  rw [w044525, (h.w097699 z hz x y).1, w044525 x z, w044525 y z]

theorem w915645 {I : Finset v642603} {x : h.W.M.F} (hx : w964890 I x) :
    h.v708981 x ∈ {y : h.W.M.F | w521195 y ∧ (w036615.v114596 I).w662836 y} ∧ w610132 (w962033 x) ∧ x = h.v708981 x ⊞₂ w962033 x :=
  ⟨⟨(h.w212095 x).1, h.w256782 ((h.w051416 x I (fun _ => (0 : ℕ))).1 hx)⟩,
    (h.w021369 x x 0 1).1, (h.w212095 x).2.1⟩

theorem v586606 (I J : Finset v642603) (hIJ : Disjoint I J) (x x' u u' : h.W.M.F) (hx : w964890 I x)
    (hx' : w964890 I x') (hu : w964890 J u) (hu' : w964890 J u') :
    (x ⊞₂ u) ⊞₂ (x' ⊞₂ u') = (x ⊞₂ x') ⊞₂ (u ⊞₂ u') ∧ w530770 x u = w530770 (w962033 x) (w962033 u) ∧
      w530770 (x ⊞₂ u) (x' ⊞₂ u') = w530770 x x' + w530770 u u' + w530770 (w962033 x) (w962033 u') + w530770 (w962033 x') (w962033 u) := by
  haveI := h.w175832
  have hJI : Disjoint J I := hIJ.symm
  set w700252 := {y : h.W.M.F | w521195 y ∧ (w036615.v114596 I).w662836 y}
  set w525168 := {y : h.W.M.F | w521195 y ∧ (w036615.v114596 J).w662836 y}
  have w151872 : w848504 w700252 := h.w238597 I
  have w175595 : w848504 w525168 := h.w238597 J
  have w096610 : ∀ y ∈ w700252, w521195 y ∧ (w036615.v114596 I).w662836 y := fun y hy => hy
  have w771071 : ∀ y ∈ w525168, w521195 y ∧ (w036615.v114596 J).w662836 y := fun y hy => hy
  obtain ⟨w763218, w722186, ex⟩ := h.w915645 hx
  obtain ⟨w497258, w269715, ex'⟩ := h.w915645 hx'
  obtain ⟨w550217, w007390, w012213⟩ := h.w915645 hu
  obtain ⟨w203376, w509276, w411761⟩ := h.w915645 hu'
  set w949345 := h.v708981 x
  set w641043 := h.v708981 x'
  set w484899 := h.v708981 u
  set w105796 := h.v708981 u'
  set w322294 := w962033 x
  set w254554 := w962033 x'
  set pu := w962033 u
  set pu' := w962033 u'
  have w129756 := fun {p : h.W.M.F} (hp : w610132 p) => h.w935414 hp I
  have w195518 := fun {p : h.W.M.F} (hp : w610132 p) => h.w935414 hp J
  have w043257 := (w720760 (W := h.W) (w036615.v114596 I).I).1
  have w334091 := (w720760 (W := h.W) (w036615.v114596 J).I).1
  have w718424 : ∀ y y' : h.W.M.F, (w036615.v114596 I).w932892 h.W y → (w036615.v114596 I).w932892 h.W y' →
      (w036615.v114596 I).w932892 h.W (y ⊞₂ y') := by
    intro y y' hy hy'
    simp only [w036615.w932892, w036615.v114596, inv_one, one_smul] at hy hy' ⊢
    exact w043257.box y hy y' hy'
  have w042941 : ∀ y y' : h.W.M.F, (w036615.v114596 J).w932892 h.W y → (w036615.v114596 J).w932892 h.W y' →
      (w036615.v114596 J).w932892 h.W (y ⊞₂ y') := by
    intro y y' hy hy'
    simp only [w036615.w932892, w036615.v114596, inv_one, one_smul] at hy hy' ⊢
    exact w334091.box y hy y' hy'
  have w455039 := h.w149585 hIJ hu
  have w982511 := h.w149585 hIJ hu'
  have F := h.w917598
  have w056523 : ∀ a b : h.W.M.F, w610132 a → w610132 b → w610132 (a ⊞₂ b) := fun a b ha hb =>
    (w070370 (X := h.W.M.F)).1.box a ha b hb
  have A1 : x ⊞₂ u = w949345 ⊞₂ (w322294 ⊞₂ u) := by
    rw [(w890365 w763218.1 w763218.2 (w129756 w722186) w455039).2, ← ex]
  have A2 : x' ⊞₂ u' = w641043 ⊞₂ (w254554 ⊞₂ u') := by
    rw [(w890365 w497258.1 w497258.2 (w129756 w269715) w982511).2, ← ex']
  have B := w280000 w151872 w096610 w763218 w497258 (w718424 _ _ (w129756 w722186) w455039) (w718424 _ _ (w129756 w269715) w982511)
  rw [← A1, ← A2] at B
  have C := w280000 w151872 w096610 w763218 w497258 (w129756 w722186) (w129756 w269715)
  rw [← ex, ← ex'] at C
  have D1 : w322294 ⊞₂ u = w484899 ⊞₂ (pu ⊞₂ w322294) := by
    rw [(w890365 w550217.1 w550217.2 (w195518 w007390) (w195518 w722186)).2, ← w012213, w661912]
  have D2 : w254554 ⊞₂ u' = w105796 ⊞₂ (pu' ⊞₂ w254554) := by
    rw [(w890365 w203376.1 w203376.2 (w195518 w509276) (w195518 w269715)).2, ← w411761, w661912]
  have D := w280000 w175595 w771071 w550217 w203376 (w195518 (w056523 _ _ w007390 w722186)) (w195518 (w056523 _ _ w509276 w269715))
  rw [← D1, ← D2] at D
  have E := w280000 w175595 w771071 w550217 w203376 (w195518 w007390) (w195518 w509276)
  rw [← w012213, ← w411761] at E
  have w079071 : w530770 (pu ⊞₂ w322294) (pu' ⊞₂ w254554) = w530770 pu pu' + w530770 pu w254554 + (w530770 w322294 pu' + w530770 w322294 w254554) := by
    rw [F.add _ w509276 _ w269715 _ (w056523 _ _ w007390 w722186), w044525 (pu ⊞₂ w322294) pu', w044525 (pu ⊞₂ w322294) w254554,
      F.add _ w007390 _ w722186 _ w509276, F.add _ w007390 _ w722186 _ w269715, w044525 pu' pu, w044525 pu' w322294,
      w044525 w254554 pu, w044525 w254554 w322294]
    ring
  have w332428 : (pu ⊞₂ w322294) ⊞₂ (pu' ⊞₂ w254554) = (pu ⊞₂ pu') ⊞₂ (w322294 ⊞₂ w254554) := by
    rw [w062227.v084743 F w007390 w722186 (w056523 _ _ w509276 w269715), ← w062227.v084743 F w722186 w509276 w269715,
      w661912 w322294 pu', w062227.v084743 F w509276 w722186 w269715, ← w062227.v084743 F w007390 w509276 (w056523 _ _ w722186 w269715)]
  refine ⟨?_, ?_, ?_⟩
  ·
    have w807115 := w151872.box _ w763218 _ w497258
    have w711809 := w175595.box _ w550217 _ w203376
    rw [B.2.2, C.2.2, (w890365 w807115.1 w807115.2 (w129756 (w056523 _ _ w722186 w269715))
        (w718424 _ _ w455039 w982511)).2.symm]
    congr 1
    rw [D.2.2, w332428, w661912 (w322294 ⊞₂ w254554), E.2.2,
      (w890365 w711809.1 w711809.2 (w195518 (w056523 _ _ w007390 w509276)) (w195518 (w056523 _ _ w722186 w269715))).2]
  ·
    have w747348 := (w280000 w151872 w096610 w763218 w151872.zero (w129756 w722186) w455039).2.1
    rw [← ex, w305512, w087532, zero_add] at w747348
    have w583709 := (w280000 w175595 w771071 w550217 w175595.zero (w195518 w007390) (w195518 w722186)).2.1
    rw [← w012213, w305512, w087532, zero_add] at w583709
    rw [w747348, w044525 w322294 u, w583709, w044525 pu w322294]
  ·
    rw [B.2.1, D.2.1, w079071, C.2.1, E.2.1, w044525 w254554 pu]
    ring

end Ext

end w883580.Field
