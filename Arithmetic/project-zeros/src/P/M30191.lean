module

public import P.M04222
public import P.M02714
public import P.M73990
public import P.M12969

@[expose] public section

noncomputable section

namespace w920300.w196431.w712472

open w357961 w357961.w903466 w357961.w080701 w883580.Field w920300.w196431

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w188791 (h : Ext L) (z : h.W.M.F) : w225675 (w962033 z) ≤ w225675 z := by
  obtain ⟨-, hip, -⟩ := w304560 (w070370 (X := h.W.M.F)).1 (w070370 (X := h.W.M.F)).2 z
  have w808304 : w530770 z (w962033 z) = w225675 (w962033 z) ^ 2 := hip
  have h1 := (abs_le.1 (w248048 z (w962033 z))).2
  have ha : 0 ≤ w225675 (w962033 z) := dist_nonneg
  have hb : 0 ≤ w225675 z := dist_nonneg
  nlinarith

theorem w677492 {I J : Finset v642603} (w513829 : w518530 J) : Disjoint (I.image (v642603.v602423 0)) J := by
  rw [Finset.disjoint_left]
  intro n hn w273250
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
  exact w513829 _ w273250 m rfl

theorem w807308 (h : Ext L) {I J : Finset v642603} (w513829 : w518530 J) {y z : h.W.M.F}
    (hy : w964890 I y) (hz : w964890 J z) :
    w530770 ((w590413 h).φ y) z = w530770 (w962033 y) (w962033 z) := by
  obtain ⟨g, hg⟩ := (w590413 h).spec I
  have hc : w964890 (I.image (v642603.v602423 0)) ((w590413 h).φ y) := w166595 (w203095 h) hy
  rw [(h.v586606 _ J (w677492 w513829) _ _ z z hc hc hz hz).2.1, hg y hy, (w406459 g y).1]

theorem w827374 (h : Ext L) (y : h.W.M.F) : y ∈ closure {y : h.W.M.F | w748083 y} := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨I, y', hd, -, hw⟩ := w234940.w596493 h y hε
  exact ⟨y', ⟨I, w494930 fun t => w322504.w684433 (hw t)⟩, hd⟩

theorem w285117 (h : Ext L) {z : h.W.M.F} {J : Finset v642603} (w513829 : w518530 J) (hzJ : w964890 J z)
    (y : h.W.M.F) : -(w225675 (w962033 y) * w225675 z) ≤ w530770 ((w590413 h).φ y) z := by
  have h1 : Continuous (w590413 h).φ := (w322504.w483992 (v879687 (w203095 h))
    (fun A => w971034 (w203095 h) Unit A)).continuous
  have h2 : Continuous (w962033 : h.W.M.F → h.W.M.F) :=
    (v767560.w576907 ((w070370 (X := h.W.M.F)).1.w014900 (w070370 (X := h.W.M.F)).2)).continuous
  have hcont : Continuous fun y : h.W.M.F => w530770 ((w590413 h).φ y) z + w225675 (w962033 y) * w225675 z :=
    (w491093.comp (h1.prodMk continuous_const)).add
      ((continuous_dist.comp (h2.prodMk continuous_const)).mul continuous_const)
  have hclosed : IsClosed {y : h.W.M.F | 0 ≤ w530770 ((w590413 h).φ y) z + w225675 (w962033 y) * w225675 z} :=
    isClosed_le continuous_const hcont
  have hsub : {y : h.W.M.F | w748083 y} ⊆
      {y : h.W.M.F | 0 ≤ w530770 ((w590413 h).φ y) z + w225675 (w962033 y) * w225675 z} := by
    rintro y ⟨I, hI⟩
    simp only [Set.mem_ofPred_eq]
    rw [w807308 h w513829 hI hzJ]
    have e1 := (abs_le.1 (w248048 (w962033 y) (w962033 z))).1
    have e2 := w188791 h z
    have w694113 : 0 ≤ w225675 (w962033 y) := dist_nonneg
    nlinarith
  have := closure_minimal hsub hclosed (w827374 h y)
  simp only [Set.mem_ofPred_eq] at this
  linarith

end w920300.w196431.w712472
