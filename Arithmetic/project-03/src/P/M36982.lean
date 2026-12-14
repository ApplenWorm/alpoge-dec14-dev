module

public import P.M84136
public import P.M51586
public import P.M38654

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace w357961.v174784.w807322
open v747052.Sub

section w087910
variable {M : v747052.{0} ℚ} {ι ι' κ κ' μ μ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  [Fintype μ] [Fintype μ']

theorem w350990 (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) (i : ι) : v345744 (fun m => q m i) (U i) ≤ w270753 q U :=
  Finset.le_sup (f := fun i => v345744 (fun m => q m i) (U i)) (mem_univ i)

theorem w949634 {q : Matrix μ ι ℚ} {U : ι → M.Sub Unit} {B : M.Sub μ}
    (h : ∀ i, v345744 (fun m => q m i) (U i) ≤ B) : w270753 q U ≤ B := Finset.sup_le fun i _ => h i

theorem w972515 {v : μ → ℚ} {U : M.Sub Unit} {x} :
    x ∈ (v345744 v U).1 ↔ ∃ y, (fun _ => y) ∈ U.1 ∧ x = fun m => v m • y := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y (), hy, funext fun m => Fintype.sum_unique fun i => v m • y i⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, hy, funext fun m => Fintype.sum_unique fun _ : Unit => v m • y⟩

theorem w911515 {q : Matrix μ ι ℚ} {U : ι → M.Sub Unit} {x} :
    x ∈ (w270753 q U).1 ↔ ∃ y : ι → M.W, (∀ i, (fun _ => y i) ∈ (U i).1) ∧ x = v089970 M.W q y := by
  classical
  constructor
  · have h : w270753 q U ≤ (univ.inf fun i => (U i).v663963 (w051120 ℚ fun _ : Unit => i)).map q := by
      refine w949634 fun i x hx => ?_
      obtain ⟨y, hy, rfl⟩ := w972515.1 hx
      refine ⟨Pi.single i y, w942522.2 fun j _ => ?_, ?_⟩
      · rw [v205885, w120907]
        by_cases hj : j = i
        · subst hj; simpa using hy
        · rw [Pi.single_eq_of_ne hj]; exact (U j).1.zero_mem
      · funext m
        simp [w830422, Pi.single_apply]
    intro hx
    obtain ⟨y, hy, rfl⟩ := h hx
    refine ⟨y, fun i => ?_, rfl⟩
    have := w942522.1 hy i (mem_univ i)
    rwa [v205885, w120907] at this
  · rintro ⟨y, hy, rfl⟩
    have : v089970 M.W q y = ∑ i, fun m => q m i • y i := by funext m; simp [w830422]
    rw [this]
    exact (w270753 q U).1.sum_mem fun i _ => w350990 q U i (w972515.2 ⟨_, hy i, rfl⟩)

theorem w538399 {p : Matrix κ μ ℚ} {K : κ → M.Sub Unit} {x} :
    x ∈ (w581994 p K).1 ↔ ∀ k, (fun _ => v089970 M.W p x k) ∈ (K k).1 := by
  simp only [w581994, w942522, mem_univ, forall_true_left]
  rfl

theorem w982551 [DecidableEq μ] (K : M.Sub Unit) : w581994 (1 : Matrix μ μ ℚ) (fun _ => K) = pow μ K :=
  w998530 fun x => by simp only [w538399, v834731, v998217]

theorem w889764 [DecidableEq μ] (U : μ → M.Sub Unit) : w270753 (1 : Matrix μ μ ℚ) U = w581994 1 U :=
  w998530 fun x => by
    simp only [w538399, w911515, v834731]
    exact ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun h => ⟨x, h, rfl⟩⟩

theorem w594939 : pow μ (⊤ : M.Sub Unit) = ⊤ := w998530 fun x => by simp only [v998217, v900321, implies_true]

theorem w671133 {U V : M.Sub Unit} (h : U ≤ V) : pow μ U ≤ pow μ V :=
  fun _ hx => v998217.2 fun i => h (v998217.1 hx i)

theorem w084317 (v : μ → ℚ) (U : M.Sub Unit) : v345744 v U ≤ pow μ U := by
  have h := w458927 (fun i (_ : Unit) => v i) U
  rwa [w972527] at h

theorem w080883 (v : μ → ℚ) (U V : M.Sub Unit) : v345744 v (U ⊔ V) = v345744 v U ⊔ v345744 v V := v747052.Sub.v732127 _ U V

theorem w676852 (q : Matrix μ ι ℚ) {U : ι → M.Sub Unit} {A : M.Sub Unit} (h : ∀ i, U i ≤ A) :
    w270753 q U ≤ pow μ A := w949634 fun i => (w084317 _ _).trans (w671133 (h i))

theorem w745588 (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit) (U' : ι' → M.Sub Unit) :
    w270753 (Matrix.fromCols q q') (Sum.elim U U') = w270753 q U ⊔ w270753 q' U' := by
  refine le_antisymm (w949634 ?_) (sup_le (w949634 fun i => ?_) (w949634 fun i => ?_))
  · rintro (i | i)
    exacts [(w350990 q U i).trans le_sup_left, (w350990 q' U' i).trans le_sup_right]
  · exact w350990 (Matrix.fromCols q q') (Sum.elim U U') (.inl i)
  · exact w350990 (Matrix.fromCols q q') (Sum.elim U U') (.inr i)

theorem w310298 (p : Matrix κ μ ℚ) (p' : Matrix κ' μ ℚ) (K : κ → M.Sub Unit) (K' : κ' → M.Sub Unit) :
    w581994 (Matrix.fromRows p p') (Sum.elim K K') = w581994 p K ⊓ w581994 p' K' :=
  w998530 fun x => by simp only [w538399, v695908, w668979, Sum.forall, Sum.elim_inl, Sum.elim_inr]

theorem w041185 [IsEmpty κ] (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) : w581994 p K = ⊤ :=
  w998530 fun x => by simp only [w538399, v900321, IsEmpty.forall_iff]

theorem w232329 (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) {U : ι → M.Sub Unit} {U' : ι' → M.Sub Unit}
    {K : M.Sub Unit} (h : ∀ i, ∃ (c : ι' → ℚ), (∀ m, q m i = ∑ j, q' m j * c j) ∧ ∀ j, c j ≠ 0 → U i ≤ U' j ⊔ K) :
    w270753 q U ≤ w270753 q' U' ⊔ pow μ K := by
  classical
  refine w949634 fun i x hx => ?_
  obtain ⟨c, hc, hU⟩ := h i
  obtain ⟨y, hy, rfl⟩ := w972515.1 hx
  have : (fun m => q m i • y) = ∑ j, c j • fun m => q' m j • y := by
    funext m; simp [hc, Finset.sum_smul, smul_smul, mul_comm]
  rw [this]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : c j = 0
  · rw [hj, zero_smul]; exact Submodule.zero_mem _
  refine Submodule.smul_mem _ _ ?_
  have h₁ : v345744 (fun m => q' m j) (U i) ≤ w270753 q' U' ⊔ pow μ K :=
    (v146988 _ (hU j hj)).trans ((v747052.Sub.v732127 _ _ _).le.trans (sup_le_sup (w350990 q' U' j) (w084317 _ K)))
  exact h₁ (w972515.2 ⟨y, hy, rfl⟩)

def left (κ : Type) [Fintype κ] (S : M.Sub ι) : M.Sub (ι × κ) :=
  univ.inf fun k : κ => S.v663963 (w051120 ℚ fun i => (i, k))
def right (ι : Type) [Fintype ι] (T : M.Sub κ) : M.Sub (ι × κ) :=
  univ.inf fun i : ι => T.v663963 (w051120 ℚ fun k => (i, k))

theorem w242670 {S : M.Sub ι} {x} : x ∈ (left κ S).1 ↔ ∀ k, (fun i => x (i, k)) ∈ S.1 := by
  simp only [left, w942522, mem_univ, forall_true_left, v205885, w120907]
theorem w527219 {T : M.Sub κ} {x} : x ∈ (right ι T).1 ↔ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  simp only [right, w942522, mem_univ, forall_true_left, v205885, w120907]

theorem w018384 (S : M.Sub ι) (T : M.Sub κ) : S.w668941 T = left κ S ⊓ right ι T := by
  refine w998530 fun x => ?_
  rw [v695908, w242670, w527219]
  refine and_congr v089462 (v205885.trans (v089462.trans (forall_congr' fun i => Iff.of_eq ?_)))
  congr 1
  funext k
  exact congrFun (w216599 Prod.swap _ (by simp) (fun p q h => ite_eq_right fun e => h (by rw [e]; rfl)) x) (k, i)

omit [Fintype μ] in
theorem w541647 [DecidableEq κ] (t : Matrix μ ι ℚ) (x : ι × κ → M.W) (p : μ × κ) :
    v089970 M.W (t ⊗ₖ (1 : Matrix κ κ ℚ)) x p = v089970 M.W t (fun i => x (i, p.2)) p.1 := by
  simp [w830422, Fintype.sum_prod_type, Matrix.one_apply]

omit [Fintype μ] in
theorem w510728 [DecidableEq ι] (t : Matrix μ κ ℚ) (x : ι × κ → M.W) (p : ι × μ) :
    v089970 M.W ((1 : Matrix ι ι ℚ) ⊗ₖ t) x p = v089970 M.W t (fun k => x (p.1, k)) p.2 := by
  simp [w830422, Fintype.sum_prod_type, Matrix.one_apply]

theorem w872896 [DecidableEq μ'] (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) :
    left μ' (w581994 p K) = w581994 (p ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun k => K k.1 :=
  w998530 fun x => by simp only [w242670, w538399, w541647, Prod.forall]; exact forall_comm

theorem w774882 [DecidableEq μ] (p : Matrix κ μ' ℚ) (K : κ → M.Sub Unit) :
    right μ (w581994 p K) = w581994 ((1 : Matrix μ μ ℚ) ⊗ₖ p) fun k => K k.2 :=
  w998530 fun x => by simp only [w527219, w538399, w510728, Prod.forall]

theorem w437181 [DecidableEq μ'] (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) :
    left μ' (w270753 q U) = w270753 (q ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun i => U i.1 := by
  refine w998530 fun x => ?_
  simp only [w242670, w911515]
  constructor
  · intro h
    choose y hy e using h
    exact ⟨fun i => y i.2 i.1, fun i => hy i.2 i.1, funext fun p => by rw [w541647, ← e]⟩
  · rintro ⟨y, hy, rfl⟩ k
    exact ⟨fun i => y (i, k), fun i => hy (i, k), funext fun i => w541647 q y (i, k)⟩

theorem w130232 [DecidableEq μ] (q : Matrix μ' ι ℚ) (U : ι → M.Sub Unit) :
    right μ (w270753 q U) = w270753 ((1 : Matrix μ μ ℚ) ⊗ₖ q) fun i => U i.2 := by
  refine w998530 fun x => ?_
  simp only [w527219, w911515]
  constructor
  · intro h
    choose y hy e using h
    exact ⟨fun i => y i.1 i.2, fun i => hy i.1 i.2, funext fun p => by rw [w510728, ← e]⟩
  · rintro ⟨y, hy, rfl⟩ k
    exact ⟨fun i => y (k, i), fun i => hy (k, i), funext fun i => w510728 q y (k, i)⟩
end w087910

theorem w673323 {M : w322504.{0} ℚ} {B : Set (M.Sub Unit)} {ι : Type} [Fintype ι] {S : M.Sub ι}
    (h : v776857 B ι S) : ∃ (κ : Type) (_ : Fintype κ) (U : κ → M.Sub Unit), (∀ k, U k ∈ B ∨ U k = ⊤ ∨ U k = ⊥) ∧
      ((∃ q, S = w270753 q U) ∨ ∃ p, S = w581994 p U) := by
  induction h with
  | @sum κ _ _ v U hU =>
    exact ⟨κ, inferInstance, U, fun k => (hU k).imp_right .inl, .inl ⟨v, (Finset.sup_univ_eq_iSup _).symm⟩⟩
  | @ker κ _ _ _ v U hU =>
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim U fun _ => ⊥, ?_, .inr ⟨Matrix.fromRows 1 v, ?_⟩⟩
    · rintro (i | k)
      exacts [(hU i).imp_right .inl, .inr (.inr rfl)]
    · rw [w310298, ← w889764]
      congr 1
      · rw [← Finset.sup_univ_eq_iSup, w270753]
        congr 1
        funext i
        congr 1
        funext m
        simp [Matrix.one_apply, Pi.single_apply]
      · exact w998530 fun x => by simp only [w538399, v205885, v860310, funext_iff, Pi.zero_apply, forall_const]

end w357961.v174784.w807322
