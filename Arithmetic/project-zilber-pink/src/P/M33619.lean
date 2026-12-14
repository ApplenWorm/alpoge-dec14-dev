module

public import P.M09732
public import P.M98024
public import P.M19577

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
namespace w305454
universe u
open v747052 v747052.Sub

section PP
variable {R : Type} [CommRing R] {M : v747052.{u} R} {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem w603152 (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (i : κ) :
    (U i).v345744 (fun j => v j i) ≤ v814383 v U := by
  exact Finset.le_sup (f := fun i => (U i).v345744 fun j => v j i) (Finset.mem_univ i)
theorem v011502 {v : Matrix ρ κ R} {U : κ → M.Sub Unit} {B : M.Sub ρ}
    (h : ∀ i, (U i).v345744 (fun j => v j i) ≤ B) : v814383 v U ≤ B := by
  exact Finset.sup_le fun i _ => h i
theorem v199028 (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, U i ≤ V i) :
    v814383 v U ≤ v814383 v V := by
  exact v011502 fun i => (w766337 _ (h i)).trans (w603152 v V i)
theorem w031894 (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ ⊕ κ' → M.Sub Unit) :
    v814383 (Matrix.fromCols v v') U = v814383 v (fun i => U (.inl i)) ⊔ v814383 v' fun i => U (.inr i) := by
  refine le_antisymm (v011502 ?_)
    (sup_le (v011502 fun i => w603152 (Matrix.fromCols v v') U (.inl i))
      (v011502 fun i => w603152 (Matrix.fromCols v v') U (.inr i)))
  rintro (i | i)
  · simp only [Matrix.fromCols_apply_inl]
    exact le_sup_of_le_left (w603152 v (fun i => U (.inl i)) i)
  · simp only [Matrix.fromCols_apply_inr]
    exact le_sup_of_le_right (w603152 v' (fun i => U (.inr i)) i)
theorem w084317 (v : ρ → R) (U : M.Sub Unit) : U.v345744 v ≤ U.pow ρ := by
  intro x hx
  obtain ⟨w, hw, rfl⟩ := v747052.Sub.w972515.1 hx
  exact v747052.Sub.v998217.2 fun i => U.1.smul_mem (v i) hw
theorem w762241 [DecidableEq ρ] {U : ρ → M.Sub Unit} {x : ρ → M.W} :
    x ∈ (v814383 (1 : Matrix ρ ρ R) U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 := by
  rw [v747052.Sub.w579179]
  constructor
  · rintro ⟨y, hy, rfl⟩ j
    convert v747052.Sub.v089462.1 hy j using 1
    funext ⟨⟩
    show (∑ p : Unit × ρ, _) = _
    simp [Fintype.sum_prod_type, Matrix.one_apply]
  · intro h
    refine ⟨fun p => x p.2, v747052.Sub.v089462.2 fun j => h j, funext fun j => ?_⟩
    show (∑ p : Unit × ρ, _) = _
    simp [Fintype.sum_prod_type, Matrix.one_apply]
theorem w512284 [DecidableEq ρ] (U : ρ → M.Sub Unit) (V : M.Sub Unit) :
    v814383 (1 : Matrix ρ ρ R) U ⊓ V.pow ρ = v814383 1 fun j => V ⊓ U j := by
  apply Subtype.ext
  ext x
  simp only [v747052.Sub.v105341, Submodule.mem_inf, w762241, v747052.Sub.v998217]
  exact ⟨fun h j => ⟨h.2 j, h.1 j⟩, fun h => ⟨fun j => (h j).2, fun j => (h j).1⟩⟩
omit [Fintype ρ] in
theorem w191138 [DecidableEq ρ] {v : Matrix ρ κ ℤ} (h : w803745 v) : w446596 v := by
  classical
  choose f hf using h
  refine ⟨Matrix.of fun i j => if i = f j then 1 else 0, fun j j' => ?_⟩
  simp [Matrix.mul_apply, hf] <;> split_ifs <;> rfl
end PP

section Rel
variable {R : Type} [CommRing R] (M : w924590.{u} R) {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem w662142 (A A' B : M.tov747052.Sub ρ) : M.rel (A ⊔ A') B ≤ M.rel A B + M.rel A' B := by
  calc M.rel (A ⊔ A') B ≤ M.rel (A ⊔ A') (B ⊔ A') + M.rel (B ⊔ A') B := M.w668624 _ _ _
    _ ≤ M.rel A B + M.rel A' B :=
      add_le_add (M.w650781 A B A') (by simpa [sup_comm] using M.w650781 A' B B)
theorem w267162 (v : Matrix ρ κ R) (U : κ → M.tov747052.Sub Unit) (B : M.tov747052.Sub ρ) :
    M.rel (v814383 v U) B ≤ ∑ i, M.rel ((U i).v345744 fun j => v j i) B := by
  classical
  suffices H : ∀ s : Finset κ, M.rel (s.sup fun i => (U i).v345744 fun j => v j i) B ≤
      ∑ i ∈ s, M.rel ((U i).v345744 fun j => v j i) B from H Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (M.w644840 (bot_le : ⊥ ≤ B)).le
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    exact (w662142 M _ _ B).trans (add_le_add le_rfl ih)
theorem w474998 {A : ℕ → M.tov747052.Sub ρ} (h : Monotone A) (n : ℕ) :
    ∑ k ∈ Finset.range n, M.rel (A (k + 1)) (A k) = M.rel (A n) (A 0) := by
  induction n with
  | zero => rw [Finset.sum_range_zero, M.w644840 le_rfl]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, M.rel_add (h (Nat.zero_le n)) (h (Nat.le_succ n)), add_comm]
end Rel

section w322504
variable {K : Type} [Field K] {M : w322504.{0} K} {ρ : Type} [Fintype ρ]

theorem w068376 [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    w904492.w264436 U = v814383 (1 : Matrix ρ ρ K) U := by
  refine le_antisymm (fun x hx => w762241.2 fun j => ?_) (le_iInf fun j x hx => ?_)
  · have hj := v747052.Sub.v205885.1 ((iInf_le _ j : w904492.w264436 U ≤ _) hx)
    convert hj using 1
    funext ⟨⟩
    show _ = ∑ i : ρ, _
    simp
  · refine v747052.Sub.v205885.2 ?_
    convert (w762241.1 hx) j using 1
    funext ⟨⟩
    show (∑ i : ρ, _) = _
    simp
theorem w498955 {A B : M.Sub ρ} (h : A ≤ B) (C : M.Sub ρ) :
    w322504.w553964 (B ⊔ C) - w322504.w553964 B ≤ w322504.w553964 (A ⊔ C) - w322504.w553964 A := by
  have h1 := w322504.w863387 B C
  have h2 := w322504.w863387 A C
  have h3 := w322504.w367611.monotone (inf_le_inf_right C h)
  linarith
theorem w457705 (v : ρ → K) {U U' : M.Sub Unit} (h : U ≤ U')
    {B : M.Sub ρ} (hB : U.v345744 v ≤ B) :
    w322504.w553964 (B ⊔ U'.v345744 v) - w322504.w553964 B ≤ w322504.w553964 U' - w322504.w553964 U := by
  have h1 := w498955 hB (U'.v345744 v)
  rw [sup_eq_right.2 (w766337 v h)] at h1
  have h2 : w322504.w553964 U = w322504.w553964 (U.v345744 v) +
      w322504.w553964 (U ⊓ v747052.Sub.v663963 (Matrix.of fun i (_ : Unit) => v i) ⊥) := w322504.w361357 _ U
  have h3 : w322504.w553964 U' = w322504.w553964 (U'.v345744 v) +
      w322504.w553964 (U' ⊓ v747052.Sub.v663963 (Matrix.of fun i (_ : Unit) => v i) ⊥) := w322504.w361357 _ U'
  have h4 := w322504.w367611.monotone
    (inf_le_inf_right (v747052.Sub.v663963 (Matrix.of fun i (_ : Unit) => v i) (⊥ : M.Sub ρ)) h)
  linarith
theorem w249581 [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    w322504.w553964 (M := M) (v814383 (1 : Matrix ρ ρ K) U) = ∑ j, w322504.w553964 (U j) := by
  have e : v814383 (1 : Matrix ρ ρ K) U =
      (v747052.Sub.v361912 U).map (fun j (p : Unit × ρ) => (1 : Matrix ρ ρ K) j p.2) :=
    v747052.Sub.w579179 1 U
  have hp : (v814383 (1 : Matrix ρ ρ K) U).map
      (Matrix.of fun (p : Unit × ρ) j => (1 : Matrix ρ ρ K) p.2 j) = v747052.Sub.v361912 U := by
    rw [e]
    refine (v747052.Sub.v708928 _ _ _).trans ?_
    convert v747052.Sub.v117787 (v747052.Sub.v361912 U) using 2
    ext ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩
    show (∑ k : ρ, _) = _
    simp [Matrix.one_apply]
  rw [← w322504.w476142 U]
  refine le_antisymm ?_ ?_
  · rw [e]
    exact w322504.w300050 _ _
  · rw [← hp]
    exact w322504.w300050 _ _
end w322504

end w305454
end w357961
