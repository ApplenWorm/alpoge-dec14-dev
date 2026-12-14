import P.M46398

noncomputable section
namespace w439130.v240138.w307511
open w563048.V IntermediateField Module

variable {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F] [w523590 k F]

omit [IsAlgClosed k] [CharZero k] [w523590 k F] in
theorem w603616 (D : w385141 k F) (P : v921748 k F) : D⁺ P = max (D P) 0 := by
  show (D ⊔ 0) P = _
  rw [Finsupp.sup_apply]
  rfl

omit [IsAlgClosed k] [CharZero k] [w523590 k F] in
theorem v333188 (D : w385141 k F) (P : v921748 k F) : D⁻ P = max (-D P) 0 := by
  show ((-D) ⊔ 0) P = _
  rw [Finsupp.sup_apply]
  rfl

omit [IsAlgClosed k] [CharZero k] [w523590 k F] in
theorem w352799 {x : F} {P : v921748 k F} (h : 1 < P.1 x) (a : k) : P.v121985 (x - algebraMap k F a) = P.v121985 x := by
  have c : P.1 (-algebraMap k F a) < P.1 x := by rw [Valuation.map_neg]; exact (w425345 P a).trans_lt h
  simp only [v921748.v121985, sub_eq_add_neg, Valuation.map_add_eq_of_lt_left _ c]

omit [CharZero k] in
theorem w376578 {x : F} {P : v921748 k F} (h : P.1 x ≤ 1) {a : k} (ha : P.ev x ≠ a) :
    P.v121985 (x - algebraMap k F a) = 0 := by
  have e : x - algebraMap k F a = (x - algebraMap k F (P.ev x)) + algebraMap k F (P.ev x - a) := by
    rw [map_sub]; ring
  have one : P.1 (algebraMap k F (P.ev x - a)) = 1 := P.2.2 _ (sub_ne_zero.2 ha)
  have lt : P.1 (x - algebraMap k F (P.ev x)) < P.1 (algebraMap k F (P.ev x - a)) := by rw [one]; exact P.w350113 h
  rw [v921748.v121985, e, Valuation.map_add_eq_of_lt_right _ lt, one]
  simp

omit [CharZero k] in
theorem w206825 {x : F} (tr : Transcendental k x) {P : v921748 k F} (h : P.1 x ≤ 1) : 0 < w802353 x P := by
  have w253539 : x - algebraMap k F (P.ev x) ≠ 0 := fun e =>
    tr (by rw [sub_eq_zero] at e; rw [e]; exact isAlgebraic_algebraMap _)
  exact (P.v456744 w253539).2 (P.w350113 h)

omit [CharZero k] in
theorem w964037 {x : F} (tr : Transcendental k x) (T : Finset k) (P : v921748 k F) (hP : 1 < P.1 x ∨ P.ev x ∈ T) :
    w802353 x P = ∑ a ∈ T, (w269440 k (x - algebraMap k F a))⁺ P - (w269440 k x)⁻ P := by
  simp only [w603616, v333188, w042603]
  rcases le_or_gt (P.1 x) 1 with h | h
  · have hT : P.ev x ∈ T := hP.resolve_left (not_lt.2 h)
    rw [Finset.sum_eq_single (P.ev x) (fun b _ hb => by rw [w376578 h (Ne.symm hb)]; simp)
      (fun h' => absurd hT h')]
    have h1 : 0 ≤ P.v121985 x := (P.w866371 x).2 h
    have h2 := w206825 tr h
    rw [w802353] at h2 ⊢
    rw [max_eq_left h2.le, max_eq_right (by omega)]
    ring
  · have h1 : P.v121985 x < 0 := lt_of_not_ge fun c => (not_le.2 h) ((P.w866371 x).1 c)
    rw [Finset.sum_eq_zero (fun b _ => by rw [w352799 h]; exact max_eq_right h1.le), w802353, P.w694623 h,
      map_zero, sub_zero, max_eq_left (by omega)]
    ring

omit [CharZero k] in
theorem w456906 {x : F} (T : Finset k) (A : Finset (v921748 k F)) (hA : ∀ P, P ∈ A ↔ 1 < P.1 x ∨ P.ev x ∈ T)
    {a : k} (ha : a ∈ T) : (w269440 k (x - algebraMap k F a))⁺.support ⊆ A := fun P hP => by
  by_contra c
  rw [hA, not_or, not_lt] at c
  rw [Finsupp.mem_support_iff, w603616, w042603, w376578 c.1 (fun e => c.2 (e ▸ ha))] at hP
  simp at hP

omit [CharZero k] in
theorem w947780 {x : F} (T : Finset k) (A : Finset (v921748 k F)) (hA : ∀ P, P ∈ A ↔ 1 < P.1 x ∨ P.ev x ∈ T) :
    (w269440 k x)⁻.support ⊆ A := fun P hP => by
  by_contra c
  rw [hA, not_or, not_lt] at c
  rw [Finsupp.mem_support_iff, v333188, w042603, max_eq_right (by linarith [(P.w866371 x).2 c.1])] at hP
  exact hP rfl

omit [IsAlgClosed k] [CharZero k] [w523590 k F] in
theorem w354781 {D : w385141 k F} {A : Finset (v921748 k F)} (h : D.support ⊆ A) : D.degree = ∑ P ∈ A, D P :=
  (Finsupp.degree_apply D).trans (Finset.sum_subset h fun _ _ hP => Finsupp.notMem_support_iff.1 hP)

omit [IsAlgClosed k] [CharZero k] [w523590 k F] in
theorem w326600 (x : F) (a : k) : k⟮x - algebraMap k F a⟯ = k⟮x⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]
    exact sub_mem (mem_adjoin_simple_self k x) (IntermediateField.algebraMap_mem _ a)
  · rw [adjoin_simple_le_iff]
    have := add_mem (mem_adjoin_simple_self k (x - algebraMap k F a))
      (IntermediateField.algebraMap_mem k⟮x - algebraMap k F a⟯ a)
    rwa [sub_add_cancel] at this

theorem w941258 {x : F} (tr : Transcendental k x) {d : Derivation k F F} (hd : d ≠ 0) (hx : d x = 1) {C : w385141 k F}
    (hC : w714403 d C) (T : Finset k) (A : Finset (v921748 k F)) (hA : ∀ P, P ∈ A ↔ 1 < P.1 x ∨ P.ev x ∈ T) :
    ∑ P ∈ A, C P = finrank k⟮x⟯ F * ((T.card : ℤ) - 1) - A.card := by
  have w069996 : ∀ a : k, Transcendental k (x - algebraMap k F a) := fun a c =>
    tr (by simpa using c.add (isAlgebraic_algebraMap (R := k) (A := F) a))
  have e1 : ∑ P ∈ A, C P = ∑ P ∈ A, (w802353 x P - 1) := Finset.sum_congr rfl fun P _ => w779733 hd hx tr hC P
  have e2 : ∑ P ∈ A, w802353 x P = ∑ P ∈ A, (∑ a ∈ T, (w269440 k (x - algebraMap k F a))⁺ P - (w269440 k x)⁻ P) :=
    Finset.sum_congr rfl fun P hP => w964037 tr T P ((hA P).1 hP)
  have w694113 : ∀ a ∈ T, ∑ P ∈ A, (w269440 k (x - algebraMap k F a))⁺ P = finrank k⟮x⟯ F := fun a ha => by
    rw [← w354781 (w456906 T A hA ha), w978816 (w069996 a), w326600]
  have w033666 : ∑ P ∈ A, (w269440 k x)⁻ P = finrank k⟮x⟯ F := by rw [← w354781 (w947780 T A hA), w674317 tr]
  rw [e1, Finset.sum_sub_distrib, e2, Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_congr rfl w694113, w033666]
  simp
  ring

end w439130.v240138.w307511
