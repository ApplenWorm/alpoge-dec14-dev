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
    (U i).v345744 (fun j => v j i) ≤ v814383 v U :=
  Finset.le_sup (f := fun i => (U i).v345744 fun j => v j i) (Finset.mem_univ i)

theorem v011502 {v : Matrix ρ κ R} {U : κ → M.Sub Unit} {B : M.Sub ρ}
    (h : ∀ i, (U i).v345744 (fun j => v j i) ≤ B) : v814383 v U ≤ B := Finset.sup_le fun i _ => h i

theorem v199028 (v : Matrix ρ κ R) {U V : κ → M.Sub Unit} (h : ∀ i, U i ≤ V i) : v814383 v U ≤ v814383 v V :=
  v011502 fun i => (w766337 _ (h i)).trans (w603152 v V i)

theorem w031894 (v : Matrix ρ κ R) (v' : Matrix ρ κ' R) (U : κ ⊕ κ' → M.Sub Unit) :
    v814383 (Matrix.fromCols v v') U = v814383 v (fun i => U (.inl i)) ⊔ v814383 v' fun i => U (.inr i) := by
  refine le_antisymm (v011502 ?_) (sup_le (v011502 fun i => ?_) (v011502 fun i => ?_))
  · rintro (i | i)
    · exact (w603152 v (fun i => U (.inl i)) i).trans le_sup_left
    · exact (w603152 v' (fun i => U (.inr i)) i).trans le_sup_right
  · exact w603152 (Matrix.fromCols v v') U (.inl i)
  · exact w603152 (Matrix.fromCols v v') U (.inr i)

theorem w084317 (v : ρ → R) (U : M.Sub Unit) : U.v345744 v ≤ U.pow ρ := by
  have h := w458927 (Matrix.of fun i (_ : Unit) => v i) U
  rwa [w972527] at h

theorem w762241 [DecidableEq ρ] {U : ρ → M.Sub Unit} {x : ρ → M.W} :
    x ∈ (v814383 (1 : Matrix ρ ρ R) U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 := by
  constructor
  · intro hx j
    have h : v814383 (1 : Matrix ρ ρ R) U ≤ (U j).v663963 (w051120 R fun _ => j) := v011502 fun i y hy => by
      obtain ⟨w, hw, rfl⟩ := w972515.1 hy
      rw [w004256]
      by_cases e : j = i
      · subst e
        simpa only [Matrix.one_apply_eq, one_smul] using hw
      · simp only [Matrix.one_apply_ne e, zero_smul]
        exact (U j).1.zero_mem
    exact w004256.1 (h hx)
  · intro h
    have e : x = ∑ i, fun j => (1 : Matrix ρ ρ R) j i • x i := by
      funext j
      simp [Matrix.one_apply]
    rw [e]
    exact Submodule.sum_mem _ fun i _ => w603152 1 U i (w972515.2 ⟨x i, h i, rfl⟩)

theorem w512284 [DecidableEq ρ] (U : ρ → M.Sub Unit) (V : M.Sub Unit) :
    v814383 (1 : Matrix ρ ρ R) U ⊓ V.pow ρ = v814383 1 fun j => V ⊓ U j :=
  w998530 fun x => by
    simp only [v695908, w762241, v998217]
    exact ⟨fun h j => ⟨h.2 j, h.1 j⟩, fun h => ⟨fun j => (h j).2, fun j => (h j).1⟩⟩

omit [Fintype ρ] in
theorem w191138 [DecidableEq ρ] {v : Matrix ρ κ ℤ} (h : w803745 v) : w446596 v := by
  classical
  choose c hc using h
  refine ⟨Matrix.of fun i j => if i = c j then 1 else 0, fun j j' => ?_⟩
  simp [Matrix.mul_apply, hc]
end PP

section Rel
variable {R : Type} [CommRing R] (M : w924590.{u} R) {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem w662142 (A A' B : M.tov747052.Sub ρ) : M.rel (A ⊔ A') B ≤ M.rel A B + M.rel A' B :=
  le_self_add.trans (M.w025143 A A' B)

theorem w267162 (v : Matrix ρ κ R) (U : κ → M.tov747052.Sub Unit) (B : M.tov747052.Sub ρ) :
    M.rel (v814383 v U) B ≤ ∑ i, M.rel ((U i).v345744 fun j => v j i) B := by
  classical
  unfold v814383
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp [M.w644840 bot_le]
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (w662142 M _ _ _).trans (add_le_add le_rfl ih)

theorem w474998 {A : ℕ → M.tov747052.Sub ρ} (h : Monotone A) (n : ℕ) :
    ∑ k ∈ Finset.range n, M.rel (A (k + 1)) (A k) = M.rel (A n) (A 0) := by
  induction n with
  | zero => rw [Finset.sum_range_zero, M.w616425]
  | succ n ih =>
    have e : M.rel (A (n + 1)) (A 0) = M.rel (A (n + 1)) (A n) + M.rel (A n) (A 0) :=
      M.rel_add (h n.zero_le) (h n.le_succ)
    rw [Finset.sum_range_succ, ih, e, add_comm]
end Rel

section w322504
variable {K : Type} [Field K] {M : w322504.{0} K} {ρ : Type} [Fintype ρ]

theorem w068376 [DecidableEq ρ] (U : ρ → M.Sub Unit) : w904492.w264436 U = v814383 (1 : Matrix ρ ρ K) U := by
  have e : w904492.w264436 U = ⨅ j, (U j).v663963 (w051120 K fun _ : Unit => j) := rfl
  rw [e]
  refine le_antisymm (fun x hx => w762241.2 fun j => ?_) (le_iInf fun j x hx => ?_)
  · exact w004256.1 (iInf_le (fun j => (U j).v663963 (w051120 K fun _ : Unit => j)) j hx)
  · exact w004256.2 (w762241.1 hx j)

theorem w498955 {A B : M.Sub ρ} (h : A ≤ B) (C : M.Sub ρ) :
    w322504.w553964 (B ⊔ C) - w322504.w553964 B ≤ w322504.w553964 (A ⊔ C) - w322504.w553964 A := by
  have h₁ := w919496.w895721 C h
  rwa [w919496.w759258, w919496.w759258, sup_comm C, sup_comm C] at h₁

theorem w457705 (v : ρ → K) {U U' : M.Sub Unit} (h : U ≤ U') {B : M.Sub ρ} (hB : U.v345744 v ≤ B) :
    w322504.w553964 (B ⊔ U'.v345744 v) - w322504.w553964 B ≤ w322504.w553964 U' - w322504.w553964 U := by
  refine (w498955 hB _).trans ?_
  rw [sup_eq_right.2 (w766337 v h), ← w322504.w462199 (w766337 v h), ← w322504.w462199 h]
  exact ENNReal.toReal_mono (w322504.w306537 _ _) (M.tow924590.w112482 _ _ _)

theorem w249581 [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    w322504.w553964 (M := M) (v814383 (1 : Matrix ρ ρ K) U) = ∑ j, w322504.w553964 (U j) := by
  unfold v814383
  induction (Finset.univ : Finset ρ) using Finset.induction_on with
  | empty => simp [w322504.w629957]
  | insert i s hi ih =>
    have hcol : w322504.w553964 (M := M) ((U i).v345744 fun j => (1 : Matrix ρ ρ K) j i) = w322504.w553964 (U i) := by
      have hs : w051120 K (fun _ : Unit => i) * Matrix.of (fun j (_ : Unit) => (1 : Matrix ρ ρ K) j i) = 1 := by
        ext
        simp [w079189]
      have := w322504.w361357 (Matrix.of fun j (_ : Unit) => (1 : Matrix ρ ρ K) j i) (U i)
      rw [v751309 hs, inf_bot_eq, w322504.w629957, add_zero] at this
      exact this.symm
    have w441061 : (s.sup fun k => (U k).v345744 fun j => (1 : Matrix ρ ρ K) j k) ≤
        (⊥ : M.Sub Unit).v663963 (w051120 K fun _ => i) := Finset.sup_le fun k hk y hy => by
      obtain ⟨w, -, rfl⟩ := w972515.1 hy
      have e : i ≠ k := fun e => hi (e ▸ hk)
      refine w004256.2 (Sub.v860310.2 ?_)
      funext
      simp [Matrix.one_apply_ne e]
    have hinf : ((U i).v345744 fun j => (1 : Matrix ρ ρ K) j i) ⊓
        (s.sup fun k => (U k).v345744 fun j => (1 : Matrix ρ ρ K) j k) = ⊥ := bot_unique fun y hy => by
      obtain ⟨w, -, rfl⟩ := w972515.1 hy.1
      have h₀ := congrFun (Sub.v860310.1 (w004256.1 (w441061 hy.2))) ()
      simp only [Matrix.one_apply_eq, one_smul, Pi.zero_apply] at h₀
      refine Sub.v860310.2 ?_
      funext
      simp [h₀]
    have w245098 := w322504.w863387 (M := M) ((U i).v345744 fun j => (1 : Matrix ρ ρ K) j i)
      (s.sup fun k => (U k).v345744 fun j => (1 : Matrix ρ ρ K) j k)
    rw [hinf, w322504.w629957, add_zero, hcol, ih] at w245098
    rw [Finset.sup_insert, Finset.sum_insert hi, w245098]
end w322504

end w305454
end w357961
