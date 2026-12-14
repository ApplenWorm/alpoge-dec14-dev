module

public import P.M40673

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w891550
variable {B Z W V : Type} [Fintype B] [DecidableEq B] [Fintype V] [DecidableEq V] {D : w974874 B}
  (t : w771790 D Z W)

theorem w614943 : ∑ b, t.v125779 b = ∑ b, w772680 (D.v048733 b) * Real.log (Fintype.card t.w084172) +
    ∑ j, D.v725453 j * Real.log (Fintype.card t.w806956) := by
  simp only [w771790.v125779, sum_add_distrib, ← mul_sum, ← sum_mul, sum_fiberwise]
  ring

theorem w360847 :
    v949032 (w595371 (w917848 (fun _ : B => t.w084172) fun b => w764941 V fun q : Q D => q.isLeft ∧ v253188 D q = b)
      (w917848 (fun _ : D.J => t.w806956) fun j => w764941 V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)))
      (v493246 t V ∅) := by
  rw [w917848, w917848, w203622]
  refine w497049 (Equiv.refl _) (fun _ => one_mul _) ?_
  rintro (v | q)
  · exact Loc.w787579 (fun _ => Classical.arbitrary _) fun h _ x => by simp [w262843, w514807]
  have hf : ∀ (h : w932335 t) (k : w630910 t), w262843 t V ∅ (.inr q) h (k, Classical.arbitrary _) = v777704 (k = w519636 t q h) :=
    fun h k => w991290 t (w798362 q) ..
  rcases q with a | j | j
  · exact Loc.w519636 (w519636 t (.inl a)) _ (fun x k => v777704 (x.1 (D.node a) = k.1)) (fun h _ => hf h)
      fun h _ x => by simp [w519636, v253188, w514807]
  · exact Loc.w519636 (w519636 t (.inr (.inl j))) _ (fun x k => v777704 (x.2 j = k.2)) (fun h _ => hf h)
      fun h _ x => by simp [w519636, w514807]
  · exact Loc.w519636 (w519636 t (.inr (.inr j))) _ (fun x k => v777704 (x.2 j = k.2)) (fun h _ => hf h)
      fun h _ x => by simp [w519636, w514807]

theorem w885242 : v493246 t V ∅ ≠ 0 :=
  (w360847 t).v915263 (w085598 (w839514 _ _) (w839514 _ _))

theorem w765207 (F : Flat) (y : V → v297605) :
    ∑ b, t.v125779 b ≤ F.val (w156992 (v493246 t V ∅) (D.w357705 y)) := by
  have h := F.v163401 (w360847 t) (D.w357705 y)
  rw [F.mul _ _ _ (w839514 _ _) (w839514 _ _), w763026, w763026] at h
  simpa only [w823426, w002292, w498748, w614943] using h

def w746031 (H : Finset D.C) : Q D → Prop
  | .inr (.inr j) => D.w522467 j ∈ H
  | q => ¬w579790 H q

def w148276 (H : Finset D.C) : V ⊕ Q D → w932335 t × v426013 t → w630910 t × v426013 t → ℚ
  | .inl _, _, _ => 1
  | .inr (.inl a), h, x => w238639 t (w579790 H (.inl a)) (.inl a) (w519636 t (.inl a) h.1) x.1 x.2
  | .inr (.inr (.inl j)), h, x =>
    v777704 (x.2 j = h.2 j) * if D.w522467 j ∈ H then 1 else v777704 (x.1 = w519636 t (.inr (.inl j)) h.1)
  | .inr (.inr (.inr j)), h, x => v777704 (x.1 = w519636 t (.inr (.inr j)) h.1) *
    if D.w522467 j ∈ H then t.η j (h.1.1 (D.w860584 j)) (h.2 j) (h.1.2 j) else 1

omit [Fintype B] [DecidableEq B] in
theorem w107285 {H : Finset D.C} {j : D.J} : w579790 H (.inr (.inl j)) ↔ D.w522467 j ∈ H := by simp [w579790, w345442]

omit [Fintype B] [DecidableEq B] in
theorem w948332 {H : Finset D.C} {j : D.J} : ¬w579790 H (.inr (.inr j)) := by simp [w579790, w345442]

omit [DecidableEq V] in
theorem w196536 (H : Finset D.C) : v493246 t V H = v840495 (fun _ => 1) (w148276 t H) := by
  funext x
  simp only [v493246, v840495, one_mul, Fintype.sum_prod_type (α₁ := w932335 t)]
  refine sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_eq_single (fun j => (x (.inr (.inr (.inl j)))).2 j) fun o ho => ?_]
  · simp only [Fintype.prod_sum_type, w262843, w148276, Sum.elim_inl, Sum.elim_inr, ← prod_mul_distrib]
    congr 2
    refine prod_congr rfl fun j _ => ?_
    rw [w991290 t w948332]
    by_cases hj : D.w522467 j ∈ H
    · simp [w546648 t (w107285.2 hj), hj, post, w519636, mul_comm]
    · simp [w991290 t (mt w107285.1 hj), hj]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 ho
    exact prod_eq_zero (mem_univ (.inr (.inr (.inl j)))) (by simp [w148276, w689352 hj.symm])

theorem w329422 (H : Finset D.C) :
    v949032 (v493246 t V H) (w595371 (w595371 (w917848 (fun _ : B => t.w084172) fun b => w764941 V fun q : Q D => w746031 H q ∧ v253188 D q = b)
      (w917848 (fun _ : D.J => t.w806956) fun j => w764941 V fun q : Q D =>
        q = .inr (.inr j) ∨ (D.w522467 j ∉ H ∧ q = .inr (.inl j))))
      (w917848 t.Dc fun j => w764941 V fun q : Q D => q = .inr (.inl j) ∨ (D.w522467 j ∈ H ∧ q = .inr (.inr j)))) := by
  rw [w196536, w917848, w917848, w917848, w203622, w203622]
  refine w497049 (Equiv.refl _) (fun _ => by simp) fun p => ?_
  refine Loc.w384789 (w253085 (w253085 (w670536 _ p) (w670536 _ p))
    (w670536 _ p)) id (w148276 t H p) ?_ (fun h _ y => by rw [w935483, w935483]; rfl) fun _ _ _ => rfl
  rintro h h' ⟨⟨hl, hm⟩, hc⟩
  funext x
  rcases p with v | a | j | j
  · rfl
  · by_cases ha : w579790 H (.inl a)
    · simp [w148276, w546648 t ha, post]
    · simp [w148276, w519636, hl (D.node a) (w049142.2 ⟨ha, rfl⟩)]
  · have hcj := hc j (by simp)
    by_cases hj : D.w522467 j ∈ H
    · simp [w148276, hj, hcj]
    · simp [w148276, w519636, hj, hcj, hm j (by simp [hj]), hl (D.w860584 j) (w049142.2 ⟨mt w107285.1 hj, rfl⟩)]
  · have w242643 := hm j (by simp)
    by_cases hj : D.w522467 j ∈ H
    · simp [w148276, w519636, hj, w242643, hc j (by simp [hj]), hl (D.w860584 j) (w049142.2 ⟨hj, rfl⟩)]
    · simp [w148276, w519636, hj, w242643]

theorem w816669 (F : Flat) (y : V → v297605) (H : Finset D.C) :
    F.val (w156992 (v493246 t V H) (D.w357705 y)) ≤
      ∑ b, w772680 (w986322 D '' {q | w746031 H q ∧ v253188 D q = b}) * Real.log (Fintype.card t.w084172) +
        ∑ j, D.v725453 j * Real.log (Fintype.card t.w806956) - ∑ j with D.w522467 j ∈ H,
          D.v725453 j * (Real.log (Fintype.card t.w806956) - Real.log (Fintype.card (t.Dc j))) := by
  refine (F.v163401 (w329422 t H) _).trans ?_
  rw [F.mul _ _ _ (w085598 (w839514 _ _) (w839514 _ _)) (w839514 _ _),
    F.mul _ _ _ (w839514 _ _) (w839514 _ _), w763026, w763026, w763026, add_assoc, add_sub_assoc,
    sum_filter, ← sum_add_distrib, ← sum_sub_distrib]
  simp only [w823426]
  refine add_le_add le_rfl (sum_le_sum fun j _ => le_of_eq ?_)
  by_cases hj : D.w522467 j ∈ H
  · simp only [hj, not_true, false_and, or_false, true_and, w971940, w498748, ite_true]
    ring
  · simp only [hj, not_false_iff, false_and, or_false, true_and, w971940, or_comm (a := _ = Sum.inr (Sum.inr j)),
      w498748, ite_false]
    ring

variable {ε γ₀ : ℝ} (hD : D.w767388 ε γ₀)
include hD

theorem w832524 (F : Flat) (y : V → v297605) :
    F.val (w156992 (v493246 t V ∅) (D.w357705 y)) ≤ ∑ b, t.v125779 b := by
  refine (w816669 t F y ∅).trans ?_
  simp only [notMem_empty, filter_false, sum_empty, sub_zero, w614943]
  exact add_le_add (sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (w378221 hD fun _ h => h.2)
    (Real.log_natCast_nonneg _)) le_rfl

omit [Fintype B] in
theorem w756774 (i : D.C) :
    w772680 (w986322 D '' {q | w746031 {i} q ∧ v253188 D q = D.w120581 i}) ≤ w772680 (D.v048733 (D.w120581 i)) - D.w476309 i := by
  refine le_trans (w217900 ?_ ((Set.toFinite _).union (Set.toFinite _)).isBounded) (hD.rem i)
  rintro _ ⟨a | j | j, hq, rfl⟩
  · exact .inl ⟨a, ⟨hq.2, fun h => hq.1 (w407889.2 h)⟩, rfl⟩
  · exact .inl ⟨D.w392221 j, ⟨hq.2, fun h => hq.1 (w407889.2 ((hD.w434994 j).symm.trans h))⟩, rfl⟩
  · exact .inr ⟨j, mem_singleton.1 hq.1, rfl⟩

theorem w928467 (F : Flat) (y : V → v297605) (i : D.C) :
    F.val (w156992 (v493246 t V {i}) (D.w357705 y)) ≤ ∑ b, t.v125779 b - t.w542240 i := by
  refine (w816669 t F y {i}).trans ?_
  have h : ∑ b, w772680 (w986322 D '' {q | w746031 {i} q ∧ v253188 D q = b}) ≤ ∑ b, w772680 (D.v048733 b) - D.w476309 i := by
    rw [← add_sum_erase _ _ (mem_univ (D.w120581 i)), ← add_sum_erase _ _ (mem_univ (D.w120581 i))]
    have := sum_le_sum (s := univ.erase (D.w120581 i)) fun b _ =>
      w378221 (r := fun q => w746031 {i} q ∧ v253188 D q = b) hD fun _ h => h.2
    linarith [w756774 hD i]
  have := mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg (Fintype.card t.w084172))
  simp only [mem_singleton, w614943, w771790.w542240, ← sum_mul]
  linarith

end w357961.v174784.w891550
