module

public import P.M78334
public import P.M58584
public import P.M38654

@[expose] public section

open Matrix
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784.w303464

variable {C R : Type} [Preorder C] [Preorder R] [Fintype C] [Fintype R] (r : w141786 C R)
  {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

open Classical in
def w274367 (R : Type) (a : C) : w294455 C R := ⟨fun c => if c = a then 1 else 0, 0⟩
open Classical in
def w327987 (C : Type) (b : R) : w294455 C R := ⟨fun _ => 1, of fun k _ => if k = b then 1 else 0⟩

theorem w459239 : Monotone (w274367 R : C → w294455 C R) := by
  classical
  intro a a' h
  refine ⟨single a' a 1, 0, fun c' c hc => by simp_all [single_apply], fun _ _ hg => by simp at hg,
    ?_, by simp [w274367]⟩
  ext c
  simp [w274367, vecMul, dotProduct, single_apply, ite_and] <;> grind

theorem w874642 : Monotone (w327987 C : R → w294455 C R) := by
  classical
  intro b b' h
  refine ⟨1, single b' b 1, fun c' c hc => by simp_all [one_apply],
    fun e' e he => by simp_all [single_apply], by simp [w327987], ?_⟩
  ext k c
  simp [w327987, mul_apply, single_apply, one_apply] <;> grind

theorem w501131 (a : ι → C) : v929462 r (w274367 R ∘ a) = 0 := by
  have : v748064 (w274367 R ∘ a) = 0 := by ext x y; simp [v748064, w274367]
  rw [v929462, this, r.zero]

section split
variable [DecidableEq ι] [DecidableEq κ] (a : ι → C) (b : κ → R) (t : Matrix κ ι ℚ)

def w802733 : Matrix ((ι ⊕ κ) × R ⊕ κ × R) ((ι ⊕ κ) × C) ℚ :=
  fromRows (v748064 (Sum.elim (w274367 R ∘ a) (w327987 C ∘ b)))
    (v651521 (Sum.elim (w274367 R ∘ a) (w327987 C ∘ b)) (fromCols t 1))
def w560302 : Matrix (κ ⊕ κ × R ⊕ κ × R) (ι ⊕ κ × C) ℚ :=
  fromBlocks t 0 0 (fromRows (v748064 (w327987 C ∘ b)) (v651521 (w327987 C ∘ b) 1))

theorem w232798 : r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (w802733 a b t) ≤
    r.N (Sum.elim b (Sum.elim Prod.snd Prod.snd)) (Sum.elim a Prod.snd)
      (w560302 (C := C) b t) := by
  classical
  refine v904578 r (of fun x y => match x, y with
      | .inl (.inr k, e), .inl l => if l = k ∧ e = b k then -1 else 0
      | .inl (.inr k, e), .inr (.inr (l, f)) => if l = k ∧ e = b k ∧ f = e then 1 else 0
      | .inr (k, e), .inr (.inr (l, f)) => if l = k ∧ f = e then 1 else 0
      | _, _ => 0)
    (of fun x y => match x, y with
      | .inl i, (.inl j, c) => if i = j ∧ c = a j then 1 else 0
      | .inr (k, d), (.inl j, c) => if d = c ∧ c = a j then t k j else 0
      | .inr (k, d), (.inr l, c) => if k = l ∧ d = c then 1 else 0
      | _, _ => 0) ?_ ?_ ?_
  · rintro (⟨_ | k, e⟩ | ⟨k, e⟩) (l | ⟨l, f⟩ | ⟨l, f⟩) h <;> simp_all
  · rintro (i | ⟨k, d⟩) ⟨_ | _, c⟩ h <;> simp_all
  · ext (⟨_ | k, e⟩ | ⟨k, e⟩) ⟨j | l, c⟩ <;>
      simp [w802733, w560302, v748064, v651521, w274367, w327987, mul_apply, Fintype.sum_sum_type,
        Fintype.sum_prod_type, ite_and, one_apply] <;> grind

theorem w012725 : r.N (Sum.elim b (Sum.elim Prod.snd Prod.snd)) (Sum.elim a Prod.snd)
      (w560302 (C := C) b t) ≤
    r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (w802733 a b t) := by
  classical
  refine v904578 r (of fun x y => match x, y with
      | .inl k, .inr (l, e) => if l = k ∧ e = b k then 1 else 0
      | .inl k, .inl (.inr l, e) => if l = k ∧ e = b k then -1 else 0
      | .inr (.inl (k, e)), .inr (l, f) => if l = k ∧ f = e ∧ e = b k then 1 else 0
      | .inr (.inr (k, e)), .inr (l, f) => if l = k ∧ f = e then 1 else 0
      | _, _ => 0)
    (of fun x y => match x, y with
      | (.inl j, c), .inl i => if j = i ∧ c = a i then 1 else 0
      | (.inr k, c), .inl i => if c = a i then -t k i else 0
      | (.inr l, d), .inr (k, c) => if l = k ∧ d = c then 1 else 0
      | _, _ => 0) ?_ ?_ ?_
  · rintro (k | ⟨k, e⟩ | ⟨k, e⟩) (⟨_ | l, f⟩ | ⟨l, f⟩) h <;> simp_all
  · rintro ⟨_ | _, c⟩ (i | ⟨k, d⟩) h <;> simp_all
  · ext (k | ⟨k, e⟩ | ⟨k, e⟩) (i | ⟨l, c⟩) <;>
      simp [w802733, w560302, v748064, v651521, w274367, w327987, mul_apply, Fintype.sum_sum_type,
        Fintype.sum_prod_type, ite_and, one_apply] <;> grind

theorem w767677 : v725453 r (Sum.elim (w274367 R ∘ a) (w327987 C ∘ b)) (fromCols t 1) =
    r.N b a t + v725453 r (w327987 C ∘ b) (1 : Matrix κ κ ℚ) := by
  have e : v034729 r (Sum.elim (w274367 R ∘ a) (w327987 C ∘ b)) (fromCols t 1) =
      r.N b a t + v034729 r (w327987 C ∘ b) 1 :=
    ((w232798 r a b t).antisymm (w012725 r a b t)).trans
      (r.block b _ a _ t _ 0).1
  rw [v725453, v725453, e, w384608, w501131, zero_add, add_tsub_assoc_of_le (w730353 r _ _)]
end split

theorem w468633 : Nonempty (w256928 r) := by
  classical
  obtain ⟨M, U, hU, -, hM⟩ := (w081900 r).w188710
  have w227849 {ι κ : Type} [Fintype ι] [Fintype κ] (τ : ι → w294455 C R) (q : Matrix κ ι ℚ) :
      w322504.w553964 (w270753 q (U ∘ τ)) = v725453 r τ q := by
    rw [w270753, Finset.sup_univ_eq_iSup]
    exact hM τ q
  refine ⟨⟨M.tow961244, U ∘ w274367 R, U ∘ w327987 C, hU.comp w459239, hU.comp w874642,
    fun a b p q => ?_⟩⟩
  simp only [Function.comp_assoc]
  have e : ∀ K : _ → M.Sub Unit, w581994 p K = (w270753 1 K).v663963 p := fun K => by
    rw [w889764, w612125, Matrix.one_mul]
  rw [e, ← w924590.v817723, w120499, ← w924590.w899563,
    ← ENNReal.toReal_eq_toReal_iff' (w322504.w306537 _ _) ENNReal.coe_ne_top, ENNReal.coe_toReal,
    w322504.w462199 le_sup_right, ← w745588, ← Sum.comp_elim, w227849, w227849,
    w767677]
  simp

end w357961.v174784.w303464
