module

public import P.M26108

@[expose] public section

noncomputable section
namespace w357961.w080701.w046331

variable {Γ Δ Θ : Type}

theorem w137082 (I₁ A : Finset v642603) : ∃ (σ : ℕ → w328301) (J : ℕ → Finset v642603),
    (∀ i, w617952 (σ i) I₁ (J i)) ∧ (∀ i, Disjoint (J i) (I₁ ∪ A)) ∧
      Pairwise fun i i' => Disjoint (J i) (J i') := by
  choose σ J w215328 w800454 using w070184 I₁
  let used : ℕ → Finset v642603 := fun n => Nat.rec A (fun _ B => B ∪ J B) n
  have step : ∀ n, used (n + 1) = used n ∪ J (used n) := fun _ => rfl
  have mono : Monotone used := monotone_nat_of_le_succ fun n => step n ▸ Finset.subset_union_left
  have lt : ∀ i i', i < i' → Disjoint (J (used i)) (J (used i')) := fun i i' h =>
    ((w215328 (used i')).mono_right (le_trans (le_trans Finset.subset_union_right (mono h))
      Finset.subset_union_right)).symm
  refine ⟨fun i => σ (used i), fun i => J (used i), fun i => w800454 _, fun i => ?_, fun i i' h => ?_⟩
  · exact (w215328 (used i)).mono_right (Finset.union_subset_union le_rfl (mono i.zero_le))
  · exact (lt_or_gt_of_ne h).elim (lt i i') fun h' => (lt i' i h').symm

private theorem w262259 {A B : w131897 → Prop} (h : ∀ ω, A ω ↔ B ω) : v780494 A = v780494 B :=
  congrArg v780494 (funext fun ω => propext (h ω))

private theorem w206529 {A : w131897 → Prop} (h : ∀ ω, ¬A ω) : v780494 A = 0 := by
  rw [w262259 (B := fun _ => False) fun ω => iff_false_intro (h ω)]
  simp [v780494]

theorem w698472 {V : w131897 → Θ} {Z : w131897 → Γ} {W : w131897 → Δ} (h : Indep W V) (w512847 : w704569 Z V) :
    w917932 V (v908891 Z W) Z := by
  have w391946 : Loc Z := h.2.1.w966344 w512847
  refine ⟨h.2.1, w391946.v908891 h.1, w391946, fun c ⟨z, w⟩ e => ?_⟩
  by_cases hz : z = e
  · subst hz
    have h₁ := (h.mono (Y := W) (Y' := v908891 V Z) (fun _ _ e => e) fun _ _ e => Prod.ext e (w512847 _ _ e)).2.2 w (c, z)
    have h₂ := (h.mono (Y := W) (fun _ _ e => e) w512847).2.2 w z
    simp only [Prod.mk.injEq] at h₁ ⊢
    rw [w262259 (A := fun ω => V ω = c ∧ (Z ω = z ∧ W ω = w) ∧ Z ω = z) (B := fun ω => W ω = w ∧ V ω = c ∧ Z ω = z)
        fun ω => by tauto, h₁,
      w262259 (A := fun ω => (Z ω = z ∧ W ω = w) ∧ Z ω = z) (B := fun ω => W ω = w ∧ Z ω = z) fun ω => by tauto, h₂]
    ring
  · have none : ∀ ω, ¬(v908891 Z W ω = (z, w) ∧ Z ω = e) := fun ω h => hz ((congrArg Prod.fst h.1).symm.trans h.2)
    rw [w206529 none, w206529 fun ω h => none ω h.2, zero_mul, mul_zero]

theorem w010826 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') : w917932 Z Z' fun _ => () :=
  ⟨h.1, h.2.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z _ => by simpa [v780494] using h.2.2 c z⟩

def v926624 (Z : w131897 → Γ) (W : ℕ → w131897 → Δ) (i N : ℕ) : w131897 → Γ × ({l // l < N ∧ l ≠ i} → Δ) :=
  v908891 Z fun ω l => W l ω

theorem w321321 {Z : w131897 → Γ} {W : ℕ → w131897 → Δ} {i N j : ℕ} (hj : j < N) (hi : j ≠ i) :
    w704569 (v908891 Z (W j)) (v926624 Z W i N) :=
  fun _ _ e => Prod.ext (congrArg Prod.fst e :) (congrFun (congrArg Prod.snd e) ⟨j, hj, hi⟩)

theorem w090965 {Z : w131897 → Γ} {W : ℕ → w131897 → Δ} (h : ∀ i, Indep (W i) (v908891 Z fun ω (l : Fin i) => W l ω))
    (i N : ℕ) : Indep (W i) (v926624 Z W i N) := by
  induction N with
  | zero => exact (h i).mono (fun _ _ e => e) fun _ _ e => Prod.ext (congrArg Prod.fst e :) (funext fun l => by omega)
  | succ N ih =>
    by_cases hN : N ≤ i
    · exact (h i).mono (fun _ _ e => e) fun _ _ e => Prod.ext (congrArg Prod.fst e :)
        (funext fun l => congrFun (congrArg Prod.snd e) ⟨l, by omega⟩)
    · have new : Indep (W N) (v908891 (W i) (v926624 Z W i N)) := (h N).mono (fun _ _ e => e) fun _ _ e =>
        Prod.ext (congrFun (congrArg Prod.snd e) ⟨i, by omega⟩) (Prod.ext (congrArg Prod.fst e :)
          (funext fun l => congrFun (congrArg Prod.snd e) ⟨l, l.2.1⟩))
      refine (new.v084743 ih).2.mono (fun _ _ e => e) fun ω ω' e => Prod.ext (congrArg (·.2.1) e) (funext fun l => ?_)
      by_cases hl : l.1 = N
      · have last : W N ω = W N ω' := congrArg Prod.fst e
        exact show W l ω = W l ω' by rw [hl, last]
      · exact congrFun (congrArg (·.2.2) e) ⟨l, by omega, l.2.2⟩

end w357961.w080701.w046331
