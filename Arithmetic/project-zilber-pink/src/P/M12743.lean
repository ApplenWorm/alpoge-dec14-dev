module

public import P.M44885

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w891550
variable {P H M B : Type} {X : P → Type} [Fintype P] [DecidableEq P]
  [∀ p, Fintype (X p)] [Fintype M]

omit [Fintype P] [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
def v942538 (S : Finset P) (c : ∀ p, X p → M) (x : ∀ p, X p) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)

theorem w336446 (F : Flat) (y : P → v297605) (T : (∀ p, X p) → ℚ) (c : ∀ p, X p → M) {S : Finset P}
    (hS : S.Nonempty)    (hT : ∀ x, T x ≠ 0 → v942538 S c x) (q : P) :
    F.val (w156992 (fun x => v777704 (v942538 (insert q S) c x) * T x) y) ≤
      F.val (w156992 T y) +
        (w772680 (y '' (insert q S : Finset P)) - w772680 (y '' S)) * Real.log (Fintype.card M) := by
  classical
  rw [← w515297 F y, ← w515297 F y]
  refine (F.v163401 (v949032.sub' (fun v a => (a, c v a)) fun x => ?_) y).trans
    (F.w542858 T y S hS c hT q)
  dsimp only
  rw [v777704, ite_mul, one_mul, zero_mul]
  refine if_congr ⟨fun h u hu => h u (mem_insert_of_mem hu) q (mem_insert_self q S),
    fun h u hu v w573381 => ?_⟩ rfl rfl
  have e : ∀ w ∈ insert q S, c w (x w) = c q (x q) := fun w hw =>
    (mem_insert.1 hw).elim (fun h => h ▸ rfl) (h w)
  exact (e u hu).trans (e v w573381).symm

theorem w676902 (F : Flat) (y : P → v297605) (T : (∀ p, X p) → ℚ) (c : ∀ p, X p → M)
    {S : Finset P}
    (hS : S.Nonempty) (hT : ∀ x, T x ≠ 0 → v942538 S c x) (R : Finset P) :
    F.val (w156992 (fun x => v777704 (v942538 (R ∪ S) c x) * T x) y) ≤
      F.val (w156992 T y) +
        (w772680 (y '' (R ∪ S : Finset P)) - w772680 (y '' S)) * Real.log (Fintype.card M) := by
  induction R using Finset.induction_on with
  | empty =>
    have h1 : (fun x => v777704 (v942538 (∅ ∪ S) c x) * T x) = T := funext fun x => by
      by_cases h0 : T x = 0
      · simp [h0]
      · rw [empty_union, w147641 (hT x h0), one_mul]
    rw [h1, empty_union, sub_self, zero_mul, add_zero]
  | @insert a R ha ih =>
    have h1 := w336446 F y (fun x => v777704 (v942538 (R ∪ S) c x) * T x) c
      (hS.mono subset_union_right)
      (fun x hx => w178045 (left_ne_zero_of_mul hx)) a
    have h2 : (fun x => v777704 (v942538 (insert a (R ∪ S)) c x) * (v777704 (v942538 (R ∪ S) c x) * T x)) =
        fun x => v777704 (v942538 (insert a R ∪ S) c x) * T x := funext fun x => by
      rw [← mul_assoc, ← w935483, insert_union, w279204 (and_iff_left_of_imp fun h u hu v w573381 =>
        h u (mem_insert_of_mem hu) v (mem_insert_of_mem w573381))]
    rw [h2, ← insert_union] at h1
    linarith

theorem w896029 (F : Flat) (y : P → v297605) (T : (∀ p, X p) → ℚ) (c : B → ∀ p, X p → M)
    {S S' : B → Finset P} (hS : ∀ b, (S b).Nonempty) (w962639 : ∀ b, S b ⊆ S' b)
    (hT : ∀ x, T x ≠ 0 → ∀ b, v942538 (S b) (c b) x)
    (β : Finset B) :
    F.val (w156992 (fun x => v777704 (∀ b ∈ β, v942538 (S' b) (c b) x) * T x) y) ≤
      F.val (w156992 T y) +
        (∑ b ∈ β, (w772680 (y '' S' b) - w772680 (y '' S b))) * Real.log (Fintype.card M) := by
  classical
  induction β using Finset.induction_on with
  | empty => simp
  | @insert a β ha ih =>
    have h1 := w676902 F y (fun x => v777704 (∀ b ∈ β, v942538 (S' b) (c b) x) * T x) (c a) (hS a)
      (fun x hx => hT x (right_ne_zero_of_mul hx) a) (S' a)
    have h2 : (fun x => v777704 (v942538 (S' a) (c a) x) *
        (v777704 (∀ b ∈ β, v942538 (S' b) (c b) x) * T x)) =
        fun x => v777704 (∀ b ∈ insert a β, v942538 (S' b) (c b) x) * T x := funext fun x => by
      rw [w279204 (forall_mem_insert _ _ _), w935483, mul_assoc]
    rw [union_eq_left.2 (w962639 a), h2] at h1
    rw [sum_insert ha]
    linarith

omit [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
theorem w031733 [Fintype H] (w : H → ℚ) {f : ∀ p, H → X p → ℚ} {c : B → ∀ p, X p → M}
    {S S' : B → Finset P} {ζ : B → H → M} (hS : ∀ b, (S b).Nonempty) (w962639 : ∀ b, S b ⊆ S' b)
    (hf : ∀ b, ∀ u ∈ S b, ∀ h x, f u h x ≠ 0 → c b u x = ζ b h) (x : ∀ p, X p) :
    v840495 w (fun p h x => f p h x * v777704 (∀ b, p ∈ S' b → c b p x = ζ b h)) x =
      v777704 (∀ b, v942538 (S' b) (c b) x) * v840495 w f x := by
  unfold v840495
  dsimp only
  rw [mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [prod_mul_distrib, w781523]
  by_cases h0 : ∏ p, f p h (x p) = 0
  · simp [h0]
  have key : (∀ p b, p ∈ S' b → c b p (x p) = ζ b h) ↔ ∀ b, v942538 (S' b) (c b) x :=
    ⟨fun H b u hu v w573381 => (H u b hu).trans (H v b w573381).symm, fun H p b hp => by
      obtain ⟨u, hu⟩ := hS b
      exact (H b p hp u (w962639 b hu)).trans
        (hf b u hu h (x u) (prod_ne_zero_iff.1 h0 u (mem_univ u)))⟩
  rw [w279204 key]
  ring

theorem w850108 [Fintype H] [Fintype B] (F : Flat) (y : P → v297605) (w : H → ℚ)
    {f : ∀ p, H → X p → ℚ} (c : B → ∀ p, X p → M) {S S' : B → Finset P} (ζ : B → H → M)
    (hS : ∀ b, (S b).Nonempty) (w962639 : ∀ b, S b ⊆ S' b)
    (hf : ∀ b, ∀ u ∈ S b, ∀ h x, f u h x ≠ 0 → c b u x = ζ b h) :
    F.val (w156992 (v840495 w fun p h x => f p h x * v777704 (∀ b, p ∈ S' b → c b p x = ζ b h)) y) ≤
      F.val (w156992 (v840495 w f) y) +
        (∑ b, (w772680 (y '' S' b) - w772680 (y '' S b))) * Real.log (Fintype.card M) := by
  have h1 := w896029 F y (v840495 w f) c hS w962639 (fun x hx b u hu v w573381 => by
    obtain ⟨h, -, hh⟩ := exists_ne_zero_of_sum_ne_zero hx
    have hp := prod_ne_zero_iff.1 (right_ne_zero_of_mul hh)
    exact (hf b u hu h _ (hp u (mem_univ u))).trans (hf b v w573381 h _ (hp v (mem_univ v))).symm) univ
  have h2 : (v840495 w fun p h x => f p h x * v777704 (∀ b, p ∈ S' b → c b p x = ζ b h)) =
      fun x => v777704 (∀ b ∈ univ, v942538 (S' b) (c b) x) * v840495 w f x := funext fun x => by
    simp only [mem_univ, true_implies]
    exact w031733 w hS w962639 hf x
  rwa [h2]

omit [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
theorem w888606 [Fintype H] {w : H → ℚ} {f : ∀ p, H → X p → ℚ}
    {c : B → ∀ p, X p → M} {S S' : B → Finset P} {ζ : B → H → M} (hS : ∀ b, (S b).Nonempty)
    (w962639 : ∀ b, S b ⊆ S' b) (hf : ∀ b, ∀ u ∈ S b, ∀ h x, f u h x ≠ 0 → c b u x = ζ b h)
    (h0 : (v840495 w fun p h x => f p h x * v777704 (∀ b, p ∈ S' b → c b p x = ζ b h)) ≠ 0) :
    v840495 w f ≠ 0 := by
  intro h
  refine h0 (funext fun x => ?_)
  rw [w031733 w hS w962639 hf x, h]
  simp

end w357961.v174784.w891550
