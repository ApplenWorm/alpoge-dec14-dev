module
public import P.M98546
import P.M41472

@[expose] public section

noncomputable section

namespace w439130.w250134

open w563048.V w655421 IntermediateField Module Polynomial

namespace v760493

variable {k L w091031 w084172 : Type} [Field k] [Field L] [Algebra k L] [Field w091031] [Field w084172] [Algebra w091031 w084172]
  {R : v760493 k L w091031 w084172}
variable [IsAlgClosed k] [w523590 k L] [IsAlgClosed w091031] [w523590 w091031 w084172]

variable {sp : v921748 k L → v921748 w091031 w084172}

omit [IsAlgClosed k] [w523590 k L] [IsAlgClosed w091031] [w523590 w091031 w084172] in
theorem v358790 (sp : v921748 k L → v921748 w091031 w084172) (D : w385141 k L) : (D.mapDomain sp).degree = D.degree :=
  Finsupp.degree_mapDomain sp D

omit [IsAlgClosed k] [w523590 k L] [IsAlgClosed w091031] [w523590 w091031 w084172] in
theorem w817238 (sp : v921748 k L → v921748 w091031 w084172) {D : w385141 k L} (hD : 0 ≤ D) (P : v921748 k L) :
    0 ≤ D.mapDomain sp ∧ D P ≤ D.mapDomain sp (sp P) := by
  classical
  refine ⟨Finsupp.mapDomain_nonneg hD, ?_⟩
  have w220781 : 0 ≤ D - Finsupp.single P (D P) := fun Q => by
    rcases eq_or_ne Q P with rfl | hQ
    · simp
    · simpa [Finsupp.single_apply, hQ.symm] using hD Q
  have hsplit : D = Finsupp.single P (D P) + (D - Finsupp.single P (D P)) := by abel
  have e := congrArg (fun E => E.mapDomain sp (sp P)) hsplit
  simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.add_apply,
    Finsupp.single_eq_same] at e
  have := Finsupp.mapDomain_nonneg (f := sp) w220781 (sp P)
  rw [Finsupp.coe_zero, Pi.zero_apply] at this
  omega

theorem w300617.w315848 (w217862 : R.w300617 sp) {f : L} (hf : R.v055553 f = 1) :
    w269440 w091031 (R.v711957 f) = (w269440 k f).mapDomain sp := by
  have hfb : R.v711957 f ≠ 0 := w275686.2 hf
  have w029106 : f ≠ 0 := by
    rintro rfl
    exact hfb w466770
  have hmem : f ∈ w169090 (-w269440 k f) := (w756711 w029106).2 (by simp)
  have hle := (w756711 hfb).1 (w217862 _ f hmem)
  have hn : Finsupp.mapDomain sp (-w269440 k f) = -Finsupp.mapDomain sp (w269440 k f) :=
    map_neg (Finsupp.mapDomain.addMonoidHom sp) _
  rw [hn] at hle
  have e := w819055 (D := -w269440 w091031 (R.v711957 f)) (E := -(w269440 k f).mapDomain sp)
    (by rw [← sub_nonneg, sub_neg_eq_add]; simpa [add_comm] using hle)
    (by rw [map_neg, map_neg, v358790, w559978, w559978])
  exact neg_inj.1 e

theorem w300617.w769842 (w217862 : R.w300617 sp) {t : L} (ht : R.w595652 t) :
    (w269440 w091031 (R.v711957 t))⁻ = (w269440 k t)⁻.mapDomain sp := by
  have w802162 : R.v711957 t ≠ 0 := fun e => ht.transcendental (e ▸ isAlgebraic_zero)
  have hle := (w756711 w802162).1 (w217862 _ t (w411529 t))
  refine w819055 ?_ (by rw [v358790, ht.w852077])
  rw [negPart_def]
  refine sup_le ?_ (Finsupp.mapDomain_nonneg (negPart_nonneg _))
  rw [← sub_nonneg, sub_neg_eq_add]
  simpa [add_comm] using hle

theorem v407544.w939303 (h : R.v407544) {D : w385141 k L}
    (hD : 2 * (w236986 k L : ℤ) - 1 ≤ D.degree) : v750528 (D.mapDomain sp) = v750528 D := by
  have e₁ := w691504 hD
  have e₂ := w691504 (k := w091031) (L := w084172) (D := D.mapDomain sp)
    (by rw [v358790, ← h.w858492]; exact hD)
  rw [v358790, ← h.w858492] at e₂
  omega

theorem w300617.w360570 (w217862 : R.w300617 sp) (h : R.v407544) {D : w385141 k L}
    (hD : 2 * (w236986 k L : ℤ) - 1 ≤ D.degree) : R.w389292 (w169090 D) = w169090 (D.mapDomain sp) := by
  obtain ⟨t, ht⟩ := h.w500693
  exact ht.w265268 (fun f hf => w217862 D f hf) (h.w939303 hD).le

theorem w300617.w338508 (w217862 : R.w300617 sp) {D : w385141 k L} {s : L}
    (hs : s ∈ w169090 D) (h0 : R.v711957 s ≠ 0) {P : v921748 k L}
    (hP : (sp P).v121985 (R.v711957 s) = -D.mapDomain sp (sp P)) : P.v121985 s = -D P := by
  have w573381 : R.v055553 s = 1 := w275686.1 h0
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact h0 w466770
  have hE : 0 ≤ w269440 k s + D := (w756711 hs0).1 hs
  have key := (w817238 sp hE P).2
  rw [Finsupp.mapDomain_add, ← w217862.w315848 w573381, Finsupp.add_apply, Finsupp.add_apply, w042603,
    w042603, hP] at key
  have lo := (w904456 hs0).1 hs P
  omega

theorem w674479 {x : L} (hx : Transcendental w091031 (R.v711957 x)) {D : w385141 k L} (hD : 0 ≤ D)
    (hm : x ∈ w169090 D) (hd : D.degree ≤ (w269440 w091031 (R.v711957 x))⁻.degree) : R.w595652 x := by
  have w573381 := w091378 hx
  have hxk : Transcendental k x := w133170 hx
  have hx0 : x ≠ 0 := fun e => hxk (e ▸ isAlgebraic_zero)
  refine ⟨w800039.2 w573381.le, hx, le_antisymm (w059433 hx) ?_⟩
  have hle : (w269440 k x)⁻ ≤ D := by
    rw [negPart_def]
    refine sup_le ?_ hD
    rw [← sub_nonneg, sub_neg_eq_add]
    simpa [add_comm] using (w756711 hx0).1 hm
  have w795580 : (w269440 k x)⁻.degree ≤ D.degree := by
    have := w094055.w073840 (sub_nonneg.2 hle)
    rw [map_sub] at this
    omega
  have a := w674317 hxk
  have b := w674317 hx
  omega

end v760493

end w439130.w250134
