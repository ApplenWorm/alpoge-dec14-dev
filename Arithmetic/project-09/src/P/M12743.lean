module

public import P.M44885

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w891550
variable {P H M B : Type} {X : P → Type} [Fintype P] [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M]

omit [Fintype P] [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
def v942538 (S : Finset P) (c : ∀ p, X p → M) (x : ∀ p, X p) : Prop := ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)

theorem w336446 (F : Flat) (y : P → v297605) (T : (∀ p, X p) → ℚ) (c : ∀ p, X p → M) {S : Finset P} (hS : S.Nonempty)
    (hT : ∀ x, T x ≠ 0 → v942538 S c x) (q : P) :
    F.val (w156992 (fun x => v777704 (v942538 (insert q S) c x) * T x) y) ≤
      F.val (w156992 T y) + (w772680 (y '' (insert q S : Finset P)) - w772680 (y '' S)) * Real.log (Fintype.card M) := by
  classical
  rw [← w515297 F, ← w515297 F]
  refine le_trans (F.v163401 (v949032.sub' (fun v x => (x, c v x)) fun x => ?_) y) (F.w542858 T y S hS c hT q)
  by_cases h0 : T x = 0
  · simp [h0]
  have h : v942538 (insert q S) c x ↔ ∀ u ∈ S, c u (x u) = c q (x q) := by
    refine ⟨fun h u hu => h u (mem_insert_of_mem hu) q (mem_insert_self ..), fun h u hu v w573381 => ?_⟩
    have key : ∀ w ∈ insert q S, c w (x w) = c q (x q) := fun w hw => by
      rcases mem_insert.1 hw with rfl | hw
      exacts [rfl, h w hw]
    rw [key u hu, key v w573381]
  simp only [w279204 h, w744367, ite_mul, one_mul, zero_mul]

theorem w676902 (F : Flat) (y : P → v297605) (T : (∀ p, X p) → ℚ) (c : ∀ p, X p → M) {S : Finset P}
    (hS : S.Nonempty) (hT : ∀ x, T x ≠ 0 → v942538 S c x) (R : Finset P) :
    F.val (w156992 (fun x => v777704 (v942538 (R ∪ S) c x) * T x) y) ≤
      F.val (w156992 T y) + (w772680 (y '' (R ∪ S : Finset P)) - w772680 (y '' S)) * Real.log (Fintype.card M) := by
  induction R using Finset.induction_on with
  | empty =>
    have e : (fun x => v777704 (v942538 (∅ ∪ S) c x) * T x) = T := funext fun x => by
      by_cases h0 : T x = 0
      · simp [h0]
      · rw [empty_union, w147641 (hT x h0), one_mul]
    rw [e, empty_union, sub_self, zero_mul, add_zero]
  | insert q R _ ih =>
    have h := w336446 F y (fun x => v777704 (v942538 (R ∪ S) c x) * T x) c (hS.mono subset_union_right)
      (fun x hx => w178045 (left_ne_zero_of_mul hx)) q
    have e : (fun x => v777704 (v942538 (insert q R ∪ S) c x) * T x) =
        fun x => v777704 (v942538 (insert q (R ∪ S)) c x) * (v777704 (v942538 (R ∪ S) c x) * T x) := funext fun x => by
      rw [← mul_assoc, ← w935483, insert_union]
      congr 1
      exact w279204 ⟨fun h => ⟨h, fun u hu v w573381 => h u (mem_insert_of_mem hu) v (mem_insert_of_mem w573381)⟩, And.left⟩
    rw [e, insert_union]
    linarith

theorem w896029 (F : Flat) (y : P → v297605) (T : (∀ p, X p) → ℚ) (c : B → ∀ p, X p → M) {S S' : B → Finset P}
    (hS : ∀ b, (S b).Nonempty) (w962639 : ∀ b, S b ⊆ S' b) (hT : ∀ x, T x ≠ 0 → ∀ b, v942538 (S b) (c b) x)
    (β : Finset B) :
    F.val (w156992 (fun x => v777704 (∀ b ∈ β, v942538 (S' b) (c b) x) * T x) y) ≤
      F.val (w156992 T y) + (∑ b ∈ β, (w772680 (y '' S' b) - w772680 (y '' S b))) * Real.log (Fintype.card M) := by
  classical
  induction β using Finset.induction_on with
  | empty => simp
  | insert b β hb ih =>
    have h := w676902 F y (fun x => v777704 (∀ b ∈ β, v942538 (S' b) (c b) x) * T x) (c b) (hS b)
      (fun x hx => hT x (right_ne_zero_of_mul hx) b) (S' b)
    rw [union_eq_left.2 (w962639 b)] at h
    simp only [forall_mem_insert, w935483, mul_assoc, sum_insert hb]
    linarith

omit [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
theorem w002753 [Fintype H] {w : H → ℚ} {f : ∀ p, H → X p → ℚ} {c : ∀ p, X p → M} {S : Finset P} {ζ : H → M}
    (hf : ∀ u ∈ S, ∀ h x, f u h x ≠ 0 → c u x = ζ h) (x : ∀ p, X p) (hx : v840495 w f x ≠ 0) : v942538 S c x := by
  obtain ⟨h, -, hh⟩ := exists_ne_zero_of_sum_ne_zero hx
  have key : ∀ u ∈ S, c u (x u) = ζ h := fun u hu =>
    hf u hu h _ (prod_ne_zero_iff.1 (right_ne_zero_of_mul hh) u (mem_univ u))
  exact fun u hu v w573381 => (key u hu).trans (key v w573381).symm

omit [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
theorem w031733 [Fintype H] (w : H → ℚ) {f : ∀ p, H → X p → ℚ} {c : B → ∀ p, X p → M} {S S' : B → Finset P}
    {ζ : B → H → M} (hS : ∀ b, (S b).Nonempty) (w962639 : ∀ b, S b ⊆ S' b)
    (hf : ∀ b, ∀ u ∈ S b, ∀ h x, f u h x ≠ 0 → c b u x = ζ b h) (x : ∀ p, X p) :
    v840495 w (fun p h x => f p h x * v777704 (∀ b, p ∈ S' b → c b p x = ζ b h)) x =
      v777704 (∀ b, v942538 (S' b) (c b) x) * v840495 w f x := by
  simp only [v840495, mul_sum, prod_mul_distrib, w781523]
  refine sum_congr rfl fun h _ => ?_
  by_cases h0 : ∏ p, f p h (x p) = 0
  · simp [h0]
  have key : (∀ p b, p ∈ S' b → c b p (x p) = ζ b h) ↔ ∀ b, v942538 (S' b) (c b) x := by
    refine ⟨fun k b u hu v w573381 => (k u b hu).trans (k v b w573381).symm, fun k p b hp => ?_⟩
    obtain ⟨u, hu⟩ := hS b
    exact (k b p hp u (w962639 b hu)).trans (hf b u hu h _ (prod_ne_zero_iff.1 h0 u (mem_univ u)))
  rw [w279204 key]
  ring

theorem w850108 [Fintype H] [Fintype B] (F : Flat) (y : P → v297605) (w : H → ℚ) {f : ∀ p, H → X p → ℚ}
    (c : B → ∀ p, X p → M) {S S' : B → Finset P} (ζ : B → H → M) (hS : ∀ b, (S b).Nonempty)
    (w962639 : ∀ b, S b ⊆ S' b) (hf : ∀ b, ∀ u ∈ S b, ∀ h x, f u h x ≠ 0 → c b u x = ζ b h) :
    F.val (w156992 (v840495 w fun p h x => f p h x * v777704 (∀ b, p ∈ S' b → c b p x = ζ b h)) y) ≤
      F.val (w156992 (v840495 w f) y) + (∑ b, (w772680 (y '' S' b) - w772680 (y '' S b))) * Real.log (Fintype.card M) := by
  have h := w896029 F y (v840495 w f) c hS w962639 (fun x hx b => w002753 (hf b) x hx) univ
  simp only [mem_univ, forall_true_left] at h
  rwa [funext (w031733 w hS w962639 hf)]

omit [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
theorem w888606 [Fintype H] {w : H → ℚ} {f : ∀ p, H → X p → ℚ} {c : B → ∀ p, X p → M}
    {S S' : B → Finset P} {ζ : B → H → M} (hS : ∀ b, (S b).Nonempty) (w962639 : ∀ b, S b ⊆ S' b)
    (hf : ∀ b, ∀ u ∈ S b, ∀ h x, f u h x ≠ 0 → c b u x = ζ b h)
    (h0 : (v840495 w fun p h x => f p h x * v777704 (∀ b, p ∈ S' b → c b p x = ζ b h)) ≠ 0) : v840495 w f ≠ 0 := fun h =>
  h0 (funext fun x => by rw [w031733 w hS w962639 hf, h]; simp)

end w357961.v174784.w891550
