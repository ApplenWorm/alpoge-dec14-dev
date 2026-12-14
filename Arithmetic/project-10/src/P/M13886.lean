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
  refine ⟨single a' a 1, 0, fun c' c e => ?_, by simp, ?_, by simp [w274367]⟩
  · obtain ⟨rfl, rfl⟩ : a' = c' ∧ a = c := by simpa [single_apply] using e
    exact h
  · ext c
    by_cases e : a = c <;> simp [w274367, vecMul, dotProduct, single_apply, e, eq_comm (a := c)]

theorem w874642 : Monotone (w327987 C : R → w294455 C R) := by
  classical
  intro b b' h
  refine ⟨1, single b' b 1, w251793, fun k' k e => ?_, vecMul_one _, ?_⟩
  · obtain ⟨rfl, rfl⟩ : b' = k' ∧ b = k := by simpa [single_apply] using e
    exact h
  · ext k c
    by_cases e : k = b' <;> simp [w327987, mul_apply, single_apply, one_apply, e, eq_comm]

theorem w501131 (a : ι → C) : v929462 r (w274367 R ∘ a) = 0 := by
  have : v748064 (w274367 R ∘ a) = 0 := by
    ext x y
    simp [v748064, w274367]
  rw [v929462, this, r.zero]

section split
variable [DecidableEq ι] [DecidableEq κ] (a : ι → C) (b : κ → R) (t : Matrix κ ι ℚ)

def w802733 : Matrix ((ι ⊕ κ) × R ⊕ κ × R) ((ι ⊕ κ) × C) ℚ :=
  fromRows (v748064 (Sum.elim (w274367 R ∘ a) (w327987 C ∘ b))) (v651521 (Sum.elim (w274367 R ∘ a) (w327987 C ∘ b)) (fromCols t 1))
def w560302 : Matrix (κ ⊕ κ × R ⊕ κ × R) (ι ⊕ κ × C) ℚ :=
  fromBlocks t 0 0 (fromRows (v748064 (w327987 C ∘ b)) (v651521 (w327987 C ∘ b) 1))

theorem w232798 : r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (w802733 a b t) ≤
    r.N (Sum.elim b (Sum.elim Prod.snd Prod.snd)) (Sum.elim a Prod.snd) (w560302 (C := C) b t) := by
  classical
  refine v904578 r
    (of fun x y => match x, y with
      | .inl (.inr k, s), .inl k' => if k = k' ∧ s = b k then -1 else 0
      | .inl (.inr k, s), .inr (.inr z) => if z = (k, s) ∧ s = b k then 1 else 0
      | .inr z, .inr (.inr z') => if z = z' then 1 else 0
      | _, _ => 0)
    (of fun x y => match x, y with
      | .inl i, (.inl i', c) => if i = i' ∧ c = a i then 1 else 0
      | .inr (k, c'), (.inl i, c) => if c' = c ∧ c = a i then t k i else 0
      | .inr z, (.inr k, c) => if z = (k, c) then 1 else 0
      | _, _ => 0) ?_ ?_ ?_
  · rintro (⟨i | k, s⟩ | z) (k' | z' | z') h <;> simp at h ⊢
    · simp [h.1 ▸ h.2]
    · simp [h.1]
    · simp [h]
  · rintro (i | ⟨k, c'⟩) ⟨i' | k', c⟩ h <;> simp at h ⊢
    · exact h.2.le
    · exact h.1.ge
    · exact h.2.ge
  · ext (⟨i | k, s⟩ | ⟨k, s⟩) ⟨i' | k', c⟩ <;>
      simp [w802733, w560302, mul_apply, v748064, v651521, w274367, w327987, Fintype.sum_prod_type, one_apply, ite_and] <;>
      grind

theorem w012725 : r.N (Sum.elim b (Sum.elim Prod.snd Prod.snd)) (Sum.elim a Prod.snd) (w560302 (C := C) b t) ≤
    r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (w802733 a b t) := by
  classical
  refine v904578 r
    (of fun x y => match x, y with
      | .inl k, .inl z => if z = (.inr k, b k) then -1 else 0
      | .inl k, .inr z => if z = (k, b k) then 1 else 0
      | .inr (.inl (k, s)), .inr z => if z = (k, s) ∧ s = b k then 1 else 0
      | .inr (.inr z), .inr z' => if z = z' then 1 else 0
      | _, _ => 0)
    (of fun x y => match x, y with
      | (.inl i, c), .inl i' => if i = i' ∧ c = a i then 1 else 0
      | (.inr k, c), .inl i => if c = a i then -t k i else 0
      | (.inr k, c), .inr z => if z = (k, c) then 1 else 0
      | _, _ => 0) ?_ ?_ ?_
  · rintro (k | ⟨k, s⟩ | z) (z' | z') h <;> simp at h ⊢
    · simp [h]
    · simp [h]
    · simp [h.1]
    · simp [h]
  · rintro ⟨i | k, c⟩ (i' | z) h <;> simp at h ⊢
    · simp [h.2, h.1]
    · exact h.1.ge
    · simp [h]
  · ext (k | ⟨k, s⟩ | ⟨k, s⟩) (i' | ⟨k', c⟩) <;>
      simp [w802733, w560302, mul_apply, v748064, v651521, w274367, w327987, Fintype.sum_prod_type, one_apply, ite_and]
    grind

theorem w767677 : v725453 r (Sum.elim (w274367 R ∘ a) (w327987 C ∘ b)) (fromCols t 1) =
    r.N b a t + v725453 r (w327987 C ∘ b) (1 : Matrix κ κ ℚ) := by
  have h : v034729 r (Sum.elim (w274367 R ∘ a) (w327987 C ∘ b)) (fromCols t 1) =
      r.N b a t + v034729 r (w327987 C ∘ b) (1 : Matrix κ κ ℚ) :=
    (le_antisymm (w232798 r a b t) (w012725 r a b t)).trans (r.block _ _ _ _ _ _ 0).1
  rw [← NNReal.coe_inj]
  simp only [NNReal.coe_add, w076165, h, w384608, w501131, zero_add]
  ring
end split

theorem w468633 : Nonempty (w256928 r) := by
  classical
  obtain ⟨M, U, hU, -, hlg⟩ := (w081900 r).w188710
  have hcols : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (τ : ι → w294455 C R) (t : Matrix κ ι ℚ),
      w322504.w553964 (M := M) (w270753 t (U ∘ τ)) = v725453 r τ t := fun τ t => by
    rw [w270753, Finset.sup_univ_eq_iSup]
    exact hlg τ t
  refine ⟨⟨M.tow961244, U ∘ w274367 R, U ∘ w327987 C, hU.comp w459239, hU.comp w874642, fun a b p q => ?_⟩⟩
  rw [← Matrix.one_mul p, ← w612125, ← w889764, ← M.rel_map, w120499, Matrix.one_mul,
    ← ENNReal.toReal_eq_toReal_iff' (w322504.w306537 _ _) ENNReal.coe_ne_top, w322504.w462199 le_sup_right,
    ← w745588, Function.comp_assoc, Function.comp_assoc, ← Sum.comp_elim, hcols, hcols, w767677]
  simp

end w357961.v174784.w303464
