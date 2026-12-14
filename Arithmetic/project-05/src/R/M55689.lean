import Mathlib
import R.M61719
import R.M88821
import R.M04576
import R.M23305
import R.M28136
import R.M40628
import R.M21671
import R.M34858
import R.M95276
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace w947660

private theorem w195591 {Y W V : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (r : V ⟶ pullback g g) [AlgebraicGeometry.Flat r]
    [AlgebraicGeometry.Surjective r] (t : w129261 W) (u : w129261 V)
    (h1 : w095652 (r ≫ pullback.fst g g) u t)
    (h2 : w095652 (r ≫ pullback.snd g g) u t) :
    ∃ B : w129261 Y, w095652 g t B := by
  have hA : w095652 (pullback.fst g g) (t.w254409 (pullback.fst g g)) t :=
    w804897 t (pullback.fst g g)
  have hC : w095652 (pullback.snd g g) (t.w254409 (pullback.snd g g)) t :=
    w804897 t (pullback.snd g g)
  have w447083 : w095652 r ((t.w254409 (pullback.fst g g)).w254409 r)
      (t.w254409 (pullback.fst g g)) :=
    w804897 (t.w254409 (pullback.fst g g)) r
  have w050874 : w095652 r ((t.w254409 (pullback.snd g g)).w254409 r)
      (t.w254409 (pullback.snd g g)) :=
    w804897 (t.w254409 (pullback.snd g g)) r
  have e1 : u.v472058 ((t.w254409 (pullback.fst g g)).w254409 r) :=
    h1.v633342 (w447083.comp hA)
  have e2 : u.v472058 ((t.w254409 (pullback.snd g g)).w254409 r) :=
    h2.v633342 (w050874.comp hC)
  exact w473221 g t
    (w095652.v478784 w447083 w050874 (e1.symm.trans e2))

private theorem w132206 {X X' V : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] (α : V ⟶ X') [AlgebraicGeometry.Flat α]
    [AlgebraicGeometry.Surjective α] (s : w129261 X') (B : w129261 X) (u : w129261 V)
    (h1 : w095652 α u s) (h2 : w095652 (α ≫ φ) u B) :
    w095652 φ s B := by
  have hbc : w095652 φ (B.w254409 φ) B := w804897 B φ
  have w240319 : w095652 α ((B.w254409 φ).w254409 α) (B.w254409 φ) :=
    w804897 (B.w254409 φ) α
  have e : u.v472058 ((B.w254409 φ).w254409 α) := h2.v633342 (w240319.comp hbc)
  exact hbc.w548173 (w095652.v478784 h1 w240319 e).symm

theorem w755037 (R : w364034.{u})
    (hR : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.IsAffine Y] (i : ℕ),
      i < (R k Y p).length → (R k Y p).center i ≠ ⊤) :
    w764544 R := by
  intro hcover k hk w532320 Y p w165133 w164383 hpred
  have : AlgebraicGeometry.IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace ↥(Spec (CommRingCat.of k)) := inferInstance
  have : CompactSpace ↥Y := QuasiCompact.compactSpace_of_compactSpace p
  obtain ⟨ι, hι, U, w581553, w292569⟩ := w015549 Y
  have : AlgebraicGeometry.IsAffine (w850701 Y U) := w288151 Y U w581553
  have : CompactSpace ↥(w850701 Y U) := inferInstance
  have : AlgebraicGeometry.Surjective (w533316 Y U) :=
    w763726 Y U w292569
  obtain ⟨V, sV, r, w440107, w603476, w548506, w609872, w596202, w765972, hrq⟩ :=
    w617561 Y p U w581553 (w850701 Y U)
      (w533316 Y U ≫ p) (w533316 Y U) rfl
  have : AlgebraicGeometry.Etale
      (r ≫ pullback.fst (w533316 Y U) (w533316 Y U)) :=
    w033489 Y U (w850701 Y U) (w533316 Y U) V r
  have : AlgebraicGeometry.Etale
      (r ≫ pullback.snd (w533316 Y U) (w533316 Y U)) :=
    w739887 Y U (w850701 Y U) (w533316 Y U) V r
  have : AlgebraicGeometry.Surjective
      (r ≫ pullback.fst (w533316 Y U) (w533316 Y U)) :=
    w593917 Y U w292569 (w850701 Y U)
      (w533316 Y U) V r
  have : AlgebraicGeometry.Surjective
      (r ≫ pullback.snd (w533316 Y U) (w533316 Y U)) :=
    w324232 Y U (w850701 Y U)
      (w533316 Y U) V r
  have w094685 : (r ≫ pullback.fst (w533316 Y U) (w533316 Y U)) ≫
      (w533316 Y U ≫ p) = sV := by
    rw [Category.assoc]
    exact hrq
  have w423175 : (r ≫ pullback.snd (w533316 Y U) (w533316 Y U)) ≫
      (w533316 Y U ≫ p) = sV := by
    have h := w173317 Y U (w850701 Y U)
      (w533316 Y U) V r
    have h3 := congrArg (fun m => m ≫ p) h
    simp only [Category.assoc] at h3
    rw [Category.assoc, ← h3]
    exact hrq
  have w038255 := hcover k (w850701 Y U) V (w533316 Y U ≫ p) sV
    (r ≫ pullback.fst (w533316 Y U) (w533316 Y U)) w094685
    (fun y => AlgebraicGeometry.Surjective.surj y)
  have w342257 := hcover k (w850701 Y U) V (w533316 Y U ≫ p) sV
    (r ≫ pullback.snd (w533316 Y U) (w533316 Y U)) w423175
    (fun y => AlgebraicGeometry.Surjective.surj y)
  obtain ⟨B, hB⟩ := w195591 (w533316 Y U) r
    (R k (w850701 Y U) (w533316 Y U ≫ p)) (R k V sV) w038255 w342257
  refine ⟨B, hB.w602709
    (fun i hi => hR k (w850701 Y U) (w533316 Y U ≫ p) i hi), ?_⟩
  intro W' q' w763690 w562492 w041951 w647743 φ w940879 w125346 w986448
  have : AlgebraicGeometry.Surjective φ := ⟨w986448⟩
  obtain ⟨V', w577872, r', w342551, w045837, w787008, w913059, w125901, w557875, w153740⟩ :=
    w617561 Y p U w581553 W' q' φ w125346
  have : AlgebraicGeometry.Etale (r' ≫ pullback.fst φ (w533316 Y U)) :=
    w033489 Y U W' φ V' r'
  have : AlgebraicGeometry.Etale (r' ≫ pullback.snd φ (w533316 Y U)) :=
    w739887 Y U W' φ V' r'
  have : AlgebraicGeometry.Surjective (r' ≫ pullback.fst φ (w533316 Y U)) :=
    w593917 Y U w292569 W' φ V' r'
  have : AlgebraicGeometry.Surjective (r' ≫ pullback.snd φ (w533316 Y U)) :=
    w324232 Y U W' φ V' r'
  have hα : (r' ≫ pullback.fst φ (w533316 Y U)) ≫ q' = w577872 := by
    rw [Category.assoc]
    exact w153740
  have hβ : (r' ≫ pullback.snd φ (w533316 Y U)) ≫ (w533316 Y U ≫ p) = w577872 := by
    have h := w173317 Y U W' φ V' r'
    have h3 := congrArg (fun m => m ≫ p) h
    simp only [Category.assoc] at h3
    rw [Category.assoc, ← h3, w125346]
    exact w153740
  have hu1 := hcover k W' V' q' w577872 (r' ≫ pullback.fst φ (w533316 Y U)) hα
    (fun y => AlgebraicGeometry.Surjective.surj y)
  have hu2 := hcover k (w850701 Y U) V' (w533316 Y U ≫ p) w577872
    (r' ≫ pullback.snd φ (w533316 Y U)) hβ
    (fun y => AlgebraicGeometry.Surjective.surj y)
  have w909443 : (r' ≫ pullback.fst φ (w533316 Y U)) ≫ φ
      = (r' ≫ pullback.snd φ (w533316 Y U)) ≫ w533316 Y U := by
    simp only [Category.assoc]
    exact w173317 Y U W' φ V' r'
  have hfin : w095652 ((r' ≫ pullback.fst φ (w533316 Y U)) ≫ φ)
      (R k V' w577872) B := by
    rw [w909443]
    exact hu2.comp hB
  exact w132206 φ (r' ≫ pullback.fst φ (w533316 Y U))
    (R k W' q') B (R k V' w577872) hu1 hfin

end w947660

end
