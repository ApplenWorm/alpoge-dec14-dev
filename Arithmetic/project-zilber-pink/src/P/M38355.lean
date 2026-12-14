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
      (w917848 (fun _ : D.J => t.w806956) fun j =>
        w764941 V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)))
      (v493246 t V ∅) := by
  rw [w917848, w917848, w203622, v493246]
  refine w497049 (Equiv.refl _) (fun _ => mul_one 1) fun p => ?_
  rcases p with v | a | j | j
  · exact Loc.w787579 (fun _ => Classical.arbitrary (w630910 t × v426013 t)) fun h _ y => by
      simp [w514807, w262843]
  · exact Loc.w519636 (w519636 t _) (fun k => (k, Classical.arbitrary (v426013 t)))
      (fun y k => v777704 (y.1 (D.node a) = k.1)) (fun h _ k => w991290 t (w798362 _) _ _ _ _)
      fun h _ y => by simp [w514807, w519636, v253188]
  all_goals
    exact Loc.w519636 (w519636 t _) (fun k => (k, Classical.arbitrary (v426013 t)))
      (fun y k => v777704 (y.2 j = k.2)) (fun h _ k => w991290 t (w798362 _) _ _ _ _)
      fun h _ y => by simp [w514807, w519636, v253188]

theorem w885242 : v493246 t V ∅ ≠ 0 :=
  (w360847 t).v915263 (w085598 (w839514 _ _) (w839514 _ _))

theorem w765207 (F : Flat) (y : V → v297605) :
    ∑ b, t.v125779 b ≤ F.val (w156992 (v493246 t V ∅) (D.w357705 y)) := by
  refine Eq.trans_le ?_ (F.v163401 (w360847 t) _)
  rw [F.mul _ _ _ (w839514 _ _) (w839514 _ _), w763026, w763026, w614943]
  simp only [w823426, w002292, w498748]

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
theorem w107285 {H : Finset D.C} {j : D.J} : w579790 H (.inr (.inl j)) ↔ D.w522467 j ∈ H := by
  simp [w579790, w345442]

omit [Fintype B] [DecidableEq B] in
theorem w948332 {H : Finset D.C} {j : D.J} : ¬w579790 H (.inr (.inr j)) := by
  simp [w579790, w345442]

omit [DecidableEq V] in
theorem w196536 (H : Finset D.C) : v493246 t V H = v840495 (fun _ => 1) (w148276 t H) := by
  funext x
  simp only [v493246, v840495, Fintype.sum_prod_type, one_mul]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [Fintype.sum_eq_single fun j => (x (.inr (.inr (.inl j)))).2 j]
  · simp only [Fintype.prod_sum_type, ← prod_mul_distrib]
    refine congrArg₂ _ rfl (congrArg₂ _ rfl (prod_congr rfl fun j _ => ?_))
    dsimp only [w262843, w148276, Sum.elim_inr]
    by_cases hj : D.w522467 j ∈ H
    · rw [w546648 t (w107285.2 hj), w991290 t w948332, if_pos hj, if_pos hj]
      simp [post, w519636, mul_comm]
    · rw [w991290 t (mt w107285.1 hj), w991290 t w948332, if_neg hj, if_neg hj]
      simp
  · intro o ho
    obtain ⟨j, hj⟩ := Function.ne_iff.1 ho
    exact prod_eq_zero (mem_univ (.inr (.inr (.inl j))))
      (mul_eq_zero_of_left (w689352 (Ne.symm hj)) _)

theorem w329422 (H : Finset D.C) :
    v949032 (v493246 t V H) (w595371 (w595371 (w917848 (fun _ : B => t.w084172) fun b =>
            w764941 V fun q : Q D => w746031 H q ∧ v253188 D q = b)
      (w917848 (fun _ : D.J => t.w806956) fun j => w764941 V fun q : Q D =>
        q = .inr (.inr j) ∨ (D.w522467 j ∉ H ∧ q = .inr (.inl j))))
      (w917848 t.Dc fun j =>
        w764941 V fun q : Q D => q = .inr (.inl j) ∨ (D.w522467 j ∈ H ∧ q = .inr (.inr j)))) := by
  rw [w196536, w917848, w917848, w917848, w203622, w203622]
  refine w497049 (Equiv.refl _) (fun _ => by simp) fun p => Loc.w384789
    (w253085 (w253085 (w670536 _ p) (w670536 _ p))
      (w670536 _ p)) id (w148276 t H p) ?_ (fun h _ y => by rw [w935483, w935483] <;> rfl)
    fun _ _ _ => rfl
  rintro a b ⟨⟨h1, h2⟩, h3⟩
  funext x
  rcases p with v | c | j | j
  · rfl
  · by_cases hA : w579790 H (.inl c)
    · simp only [w148276, w546648 t hA]; rfl
    · simp only [w148276, w519636, h1 (D.node c) (w049142.2 ⟨hA, rfl⟩)]
  · have w694113 := h3 j (w049142.2 (Or.inl rfl))
    by_cases hj : D.w522467 j ∈ H
    · simp only [w148276, if_pos hj, w694113]
    · simp only [w148276, if_neg hj, w519636, w694113,
        h1 (D.w860584 j) (w049142.2 ⟨mt w107285.1 hj, rfl⟩),
        h2 j (w049142.2 (Or.inr ⟨hj, rfl⟩))]
  · have e2 := h2 j (w049142.2 (Or.inl rfl))
    by_cases hj : D.w522467 j ∈ H
    · simp only [w148276, if_pos hj, w519636, e2, h1 (D.w860584 j) (w049142.2 ⟨hj, rfl⟩),
        h3 j (w049142.2 (Or.inr ⟨hj, rfl⟩))]
    · simp only [w148276, if_neg hj, w519636, e2]

theorem w816669 (F : Flat) (y : V → v297605) (H : Finset D.C) :
    F.val (w156992 (v493246 t V H) (D.w357705 y)) ≤
      ∑ b, w772680 (w986322 D '' {q | w746031 H q ∧ v253188 D q = b}) * Real.log (Fintype.card t.w084172) +
        ∑ j, D.v725453 j * Real.log (Fintype.card t.w806956) - ∑ j with D.w522467 j ∈ H,
          D.v725453 j * (Real.log (Fintype.card t.w806956) - Real.log (Fintype.card (t.Dc j))) := by
  refine (F.v163401 (w329422 t H) _).trans_eq ?_
  rw [F.mul _ _ _ (w085598 (w839514 _ _) (w839514 _ _)) (w839514 _ _),
    F.mul _ _ _ (w839514 _ _) (w839514 _ _), w763026, w763026, w763026, sum_filter,
    add_assoc, add_sub_assoc, ← sum_sub_distrib, ← sum_add_distrib]
  simp only [w823426]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : D.w522467 j ∈ H <;>
    simp only [hj, not_true_eq_false, not_false_eq_true, true_and, false_and, or_false, false_or,
      or_comm, w971940, w498748, ↓reduceIte] <;> ring

variable {ε γ₀ : ℝ} (hD : D.w767388 ε γ₀)
include hD

theorem w832524 (F : Flat) (y : V → v297605) :
    F.val (w156992 (v493246 t V ∅) (D.w357705 y)) ≤ ∑ b, t.v125779 b := by
  refine (w816669 t F y ∅).trans ?_
  simp only [w614943, notMem_empty, filter_false, sum_empty, sub_zero, add_le_add_iff_right]
  exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (w378221 hD fun q h => h.2)
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos))

omit [Fintype B] in
theorem w756774 (i : D.C) :
    w772680 (w986322 D '' {q | w746031 {i} q ∧ v253188 D q = D.w120581 i}) ≤
      w772680 (D.v048733 (D.w120581 i)) - D.w476309 i := by
  have hR : (D.w433116 i).Finite := (Set.toFinite _).union (Set.toFinite _)
  refine (w217900 ?_ hR.isBounded).trans (hD.rem i)
  rintro _ ⟨a | j | j, ⟨hk, hn⟩, rfl⟩
  · exact Or.inl ⟨a, ⟨hn, fun h => hk ⟨i, mem_singleton_self i, h⟩⟩, rfl⟩
  · exact Or.inl ⟨D.w392221 j,
      ⟨hn, fun h => hk ⟨i, mem_singleton_self i, (hD.w434994 j).symm.trans h⟩⟩, rfl⟩
  · exact Or.inr ⟨j, mem_singleton.1 hk, rfl⟩

theorem w928467 (F : Flat) (y : V → v297605) (i : D.C) :
    F.val (w156992 (v493246 t V {i}) (D.w357705 y)) ≤ ∑ b, t.v125779 b - t.w542240 i := by
  have hL : 0 ≤ Real.log (Fintype.card t.w084172) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  refine (w816669 t F y {i}).trans ?_
  rw [w614943, w771790.w542240, ← add_sum_erase _ _ (mem_univ (D.w120581 i)),
    ← add_sum_erase _ _ (mem_univ (D.w120581 i))]
  simp only [mem_singleton]
  linarith [mul_le_mul_of_nonneg_right (w756774 hD i) hL,
    sum_le_sum fun b (_ : b ∈ univ.erase (D.w120581 i)) => mul_le_mul_of_nonneg_right
      (w378221 hD (r := fun q => w746031 {i} q ∧ v253188 D q = b) fun q h => h.2) hL]

end w357961.v174784.w891550
