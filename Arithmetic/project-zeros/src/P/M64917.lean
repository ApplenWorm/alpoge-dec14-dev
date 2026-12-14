module
public import P.M26108
@[expose] public section
noncomputable section
namespace w357961.w080701.w046331
open w063112
variable {Γ Δ Θ : Type}
theorem w137082 (I₁ A : Finset v642603) : ∃ (σ : ℕ → w328301) (J : ℕ → Finset v642603),
    (∀ i, w617952 (σ i) I₁ (J i)) ∧ (∀ i, Disjoint (J i) (I₁ ∪ A)) ∧
      Pairwise fun i i' => Disjoint (J i) (J i') := by
  choose g J w513829 using w070184 I₁
  let R : ℕ → Finset v642603 := fun n => n.rec A fun _ S => S ∪ J S
  have mono : Monotone R := monotone_nat_of_le_succ fun _ => Finset.subset_union_left
  exact ⟨_, _, fun n => (w513829 (R n)).2, fun n => (w513829 _).1.mono_right (Finset.union_subset_union le_rfl
    (mono n.zero_le)), (pairwise_disjoint_on _).2 fun i j hij => ((w513829 _).1.mono_right
    Finset.subset_union_right).symm.mono_left (Finset.subset_union_right.trans (mono hij))⟩
theorem w698472 {V : w131897 → Θ} {Z : w131897 → Γ} {W : w131897 → Δ} (h : Indep W V) (w512847 : w704569 Z V) :
    w917932 V (v908891 Z W) Z := by
  have hA := w880111 (Indep.mono h.symm (fun ω ω' e => Prod.ext e (w512847 ω ω' e))
    (w656511 W) : Indep (v908891 V Z) W)
  refine ⟨h.2.1, Loc.v908891 (Loc.w966344 h.2.1 w512847) h.1, Loc.w966344 h.2.1 w512847, fun c ⟨z, w⟩ e => ?_⟩
  rcases eq_or_ne z e with rfl | w629826
  · have e1 : (v780494 fun ω => V ω = c ∧ v908891 Z W ω = (z, w) ∧ Z ω = z) = _ := (w262259 fun ω => by
      simp only [v908891, Prod.mk.injEq]; tauto).trans (hA (fun p => p.1 = c ∧ p.2 = z) (· = w))
    have e2 : (v780494 fun ω => v908891 Z W ω = (z, w) ∧ Z ω = z) = _ := (w262259 fun ω => by
      simp only [v908891, Prod.mk.injEq]; tauto).trans
      (w880111 (Indep.mono h.symm w512847 (w656511 W)) (· = z) (· = w))
    rw [e1, e2]; ring
  · have h0 : ∀ {p : w131897 → Prop}, (∀ ω, p ω → v908891 Z W ω = (z, w) ∧ Z ω = e) → v780494 p = 0 := fun hp =>
      w030168 fun ω h => w629826 ((Prod.ext_iff.1 (hp ω h).1).1.symm.trans (hp ω h).2)
    rw [h0 fun _ h => h.2, h0 fun _ h => h, zero_mul, mul_zero]
theorem w010826 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') :
    w917932 Z Z' fun _ => () := by
  refine ⟨h.1, h.2.1, Loc.comp h.1 fun _ => (), fun c z e => ?_⟩
  simp only [and_true]; rw [w147101 fun _ => trivial, mul_one]; exact h.2.2 c z
def v926624 (Z : w131897 → Γ) (W : ℕ → w131897 → Δ) (i N : ℕ) : w131897 → Γ × ({l // l < N ∧ l ≠ i} → Δ) :=
  v908891 Z fun ω l => W l ω
theorem w321321 {Z : w131897 → Γ} {W : ℕ → w131897 → Δ} {i N j : ℕ} (hj : j < N) (hi : j ≠ i) :
    w704569 (v908891 Z (W j)) (v926624 Z W i N) := by
  exact fun ω ω' e => Prod.ext (Prod.ext_iff.1 e).1 (congrFun (Prod.ext_iff.1 e).2 ⟨j, hj, hi⟩)
theorem w090965 {Z : w131897 → Γ} {W : ℕ → w131897 → Δ}
    (h : ∀ i, Indep (W i) (v908891 Z fun ω (l : Fin i) => W l ω)) (i N : ℕ) :
    Indep (W i) (v926624 Z W i N) := by
  have base : ∀ {N}, N ≤ i + 1 → Indep (W i) (v926624 Z W i N) := fun _ =>
    Indep.mono (h i) (w656511 _) fun _ _ e => Prod.ext (Prod.ext_iff.1 e).1 (funext fun l =>
      congrFun (Prod.ext_iff.1 e).2 ⟨l, by omega⟩)
  induction N with | zero => exact base (Nat.zero_le _) | succ N ih => ?_
  by_cases hN : N + 1 ≤ i + 1; · exact base hN
  have hf : Indep (W N) (v908891 (W i) (v926624 Z W i N)) := Indep.mono (h N) (w656511 _)
    fun _ _ e => Prod.ext (congrFun (Prod.ext_iff.1 e).2 ⟨i, by omega⟩)
      (Prod.ext (Prod.ext_iff.1 e).1
      (funext fun l => congrFun (Prod.ext_iff.1 e).2 ⟨l.1, by omega⟩))
  refine Indep.mono (Indep.v084743 hf ih).2 (w656511 _) fun ω ω' e =>
    Prod.ext (Prod.ext_iff.1 (Prod.ext_iff.1 e).2).1 (funext fun l => ?_)
  by_cases hl : l.1 = N
  · exact show W l.1 ω = W l.1 ω' by rw [hl]; exact (Prod.ext_iff.1 e).1
  · exact congrFun (Prod.ext_iff.1 (Prod.ext_iff.1 e).2).2 ⟨l.1, by omega, l.2.2⟩
end w357961.w080701.w046331
