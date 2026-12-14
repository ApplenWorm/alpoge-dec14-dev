module

public import P.M24852
public import P.M10269
public import P.M38654

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784.w562864
open v747052 v747052.Sub

section w270753
variable {M : v747052.{0} ℚ} {ι κ σ : Type} [Fintype ι] [Fintype κ] [Fintype σ]

theorem w766337 (v : σ → ℚ) {U U' : M.Sub Unit} (h : U ≤ U') : v345744 v U ≤ v345744 v U' := v146988 _ h

theorem w080883 (v : σ → ℚ) (U U' : M.Sub Unit) : v345744 v (U ⊔ U') = v345744 v U ⊔ v345744 v U' := Sub.v732127 _ _ _

theorem w084317 (v : σ → ℚ) (U : M.Sub Unit) : v345744 v U ≤ pow σ U := by
  simpa only [w972527, v345744] using w458927 (Matrix.of fun i (_ : Unit) => v i) U

theorem w845573 (U : M.Sub Unit) : v345744 (fun _ : σ => (0 : ℚ)) U = ⊥ :=
  le_bot_iff.1 (v750146.2 (le_top.trans (v306500 _).ge))

theorem w671133 {U U' : M.Sub Unit} (h : U ≤ U') : pow σ U ≤ pow σ U' :=
  fun _ hx => Sub.v998217.2 fun i => h (Sub.v998217.1 hx i)

theorem w350990 (q : Matrix σ ι ℚ) (U : ι → M.Sub Unit) (i : ι) : v345744 (fun m => q m i) (U i) ≤ w270753 q U :=
  le_sup (f := fun i => v345744 (fun m => q m i) (U i)) (mem_univ i)

theorem w467749 (q : Matrix σ ι ℚ) {U U' : ι → M.Sub Unit} (h : ∀ i, U i ≤ U' i) : w270753 q U ≤ w270753 q U' :=
  sup_mono_fun fun i _ => w766337 _ (h i)

theorem w676852 (q : Matrix σ ι ℚ) {U : ι → M.Sub Unit} {A : M.Sub Unit} (h : ∀ i, U i ≤ A) :
    w270753 q U ≤ pow σ A :=
  Finset.sup_le fun i _ => (w766337 _ (h i)).trans (w084317 _ _)

theorem w182834 (v : σ → ℚ) (U K : M.Sub Unit) : v345744 v (U ⊔ K) ≤ v345744 v U ⊔ pow σ K := by
  rw [w080883]
  exact sup_le_sup_left (w084317 _ _) _

theorem w702448 {q q' : Matrix σ ι ℚ} {U U' : ι → M.Sub Unit} {T : M.Sub σ}
    (h : ∀ i, v345744 (fun m => q m i) (U i) ⊔ T = v345744 (fun m => q' m i) (U' i) ⊔ T) : w270753 q U ⊔ T = w270753 q' U' ⊔ T := by
  refine le_antisymm (sup_le (Finset.sup_le fun i _ => ?_) le_sup_right)
    (sup_le (Finset.sup_le fun i _ => ?_) le_sup_right)
  · exact le_sup_left.trans ((h i).le.trans (sup_le_sup_right (w350990 q' U' i) T))
  · exact le_sup_left.trans ((h i).ge.trans (sup_le_sup_right (w350990 q U i) T))

theorem w745588 (q : Matrix σ ι ℚ) (q' : Matrix σ κ ℚ) (U : ι → M.Sub Unit) (U' : κ → M.Sub Unit) :
    w270753 (Matrix.fromCols q q') (Sum.elim U U') = w270753 q U ⊔ w270753 q' U' := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (sup_le (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun i _ => ?_))
  · cases i
    exacts [le_sup_of_le_left (w350990 q U _), le_sup_of_le_right (w350990 q' U' _)]
  · exact w350990 (Matrix.fromCols q q') (Sum.elim U U') (.inl i)
  · exact w350990 (Matrix.fromCols q q') (Sum.elim U U') (.inr i)

variable [DecidableEq σ]

theorem w982551 (K : M.Sub Unit) : w581994 (1 : Matrix σ σ ℚ) (fun _ => K) = pow σ K := by
  refine w998530 fun x => ?_
  rw [w581994, w942522, Sub.v998217]
  refine forall_congr' fun k => ?_
  rw [imp_iff_right (mem_univ k), ← w216599 (fun _ => k) (fun (_ : Unit) m => (1 : Matrix σ σ ℚ) k m)
    (fun _ => Matrix.one_apply_eq k) (fun _ _ hm => Matrix.one_apply_ne hm.symm) x]
  exact v205885

theorem w889764 (U : M.Sub Unit) : w270753 (1 : Matrix σ σ ℚ) (fun _ => U) = pow σ U := by
  refine le_antisymm (w676852 _ fun _ => le_rfl) ?_
  rw [← w982551]
  refine w730841 _ (fun j m (_ : Unit) => (1 : Matrix σ σ ℚ) m j) ?_ fun j => w350990 1 (fun _ => U) j
  ext k m
  rw [Matrix.sum_apply]
  refine (sum_congr rfl fun j _ => Matrix.mul_apply).trans ?_
  simp [Matrix.one_apply]

theorem w890520 (U K : M.Sub Unit) : pow σ (U ⊔ K) = pow σ U ⊔ pow σ K := by
  refine le_antisymm ?_ (sup_le (w671133 le_sup_left) (w671133 le_sup_right))
  rw [← w889764, ← w889764 U]
  exact Finset.sup_le fun j _ => (w182834 _ _ _).trans (sup_le_sup_right (w350990 1 (fun _ => U) j) _)
end w270753

section rel
variable (M : w924590.{0} ℚ) {ι σ : Type} [Fintype ι] [Fintype σ]

theorem w662142 (A B C : M.tov747052.Sub σ) : M.rel (A ⊔ B) C ≤ M.rel A C + M.rel B C := by
  refine (M.w668624 _ (C ⊔ B) _).trans (add_le_add (M.w650781 _ _ _) (M.w190774 _ _).le)

theorem w269296 {J : Type} (s : Finset J) (A : J → M.tov747052.Sub σ) (C : M.tov747052.Sub σ) :
    M.rel (s.sup A) C ≤ ∑ j ∈ s, M.rel (A j) C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [M.w644840]
  | insert j s hj ih =>
    rw [sup_insert, sum_insert hj]
    exact (w662142 M _ _ _).trans (add_le_add le_rfl ih)

theorem w743785 (q : Matrix σ ι ℚ) (U X : ι → M.tov747052.Sub Unit) {T : M.tov747052.Sub σ}
    (h : ∀ i, v345744 (fun m => q m i) (X i) ≤ T) : M.rel (w270753 q U) T ≤ ∑ i, M.rel (U i) (X i) :=
  (w269296 M _ _ _).trans
    (sum_le_sum fun i _ => (M.w895721 _ (h i)).trans (M.w112482 _ _ _))
end rel

section w599225
variable {M : w961244.{0} ℚ} {A B : M.tov747052.Sub Unit} (W : v501792 M A B) {ι σ : Type} [Fintype ι] [Fintype σ]

omit [Fintype ι] in
theorem w297213 (hBA : B ≤ A) (q : Matrix σ ι ℚ) {U : ι → M.tov747052.Sub Unit} (hB : ∀ i, B ≤ U i)
    (hA : ∀ i, U i ≤ A) (s : Finset ι) : W.read σ ((s.sup fun i => v345744 (fun m => q m i) (U i)) ⊔ pow σ B) =
      s.sup fun i => v345744 (fun m => q m i) (W.read Unit (U i)) := by
  classical
  have up : ∀ i, v345744 (fun m => q m i) (U i) ≤ pow σ A := fun i => (w766337 _ (hA i)).trans (w084317 _ _)
  induction s using Finset.induction_on with
  | empty => rw [sup_empty, sup_empty, bot_sup_eq, W.w781684]
  | insert j s hj ih =>
    rw [sup_insert, sup_insert, sup_sup_distrib_right, W.w922302 _ _ _ le_sup_right (sup_le (up j) (w671133 hBA))
      le_sup_right (sup_le (Finset.sup_le fun i _ => up i) (w671133 hBA)), ih]
    exact congrArg (· ⊔ _) (W.w517221 _ _ (by rw [w972527]; exact hB j) (by rw [w972527]; exact hA j))

theorem w746086 (hBA : B ≤ A) (v : Matrix σ ι ℤ) {U : ι → M.tov747052.Sub Unit} (hB : ∀ i, B ≤ U i)
    (hA : ∀ i, U i ≤ A) : w322504.w553964 (w104239 v fun i => W.read Unit (U i)) =
      (M.rel (w270753 (v.map (↑)) U ⊔ pow σ B) (pow σ B)).toReal := by
  rw [← W.w662584 _ _ _ le_sup_right (sup_le (w676852 _ hA) (w671133 hBA)) le_rfl (w671133 hBA), w270753,
    w297213 W hBA _ hB hA, W.w781684, w104239, ← Finset.sup_univ_eq_iSup]
  rfl
end w599225

section w061942
variable {C R : Type} [Preorder C] [Preorder R] {r r' : w141786 C R} {ρ : w256928 r} {ρ' : w256928 r'}
  {ι σ : Type} [Fintype ι] [Fintype σ]

theorem w741103 (ρ : w256928 r) (k : R) : ρ.low (fun _ : Unit => k) = ρ.K k := by simp [w256928.low]

theorem w114570 (k : R) : w256928.w003027 ρ ρ' (fun _ : Unit => k) σ (pow σ (ρ.K k)) (pow σ (ρ'.K k)) := by
  have := w256928.w003027.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => k) (μ := σ) (ν := Empty)
    (Empty.elim : Empty → C) (Empty.elim : Empty → R) 0 0 0
  rwa [w791961 (_ ⊓ _) ⊥, w791961 (_ ⊓ _) ⊥, Sub.v985778, Sub.v985778, bot_sup_eq, bot_sup_eq, w741103,
    w741103] at this

theorem w135937 {k : R} (q : Matrix σ ι ℚ) {U : ι → ρ.Sub Unit} {U' : ι → ρ'.Sub Unit}
    (h : ∀ i, w256928.w003027 ρ ρ' (fun _ : Unit => k) Unit (U i) (U' i)) :
    w256928.w003027 ρ ρ' (fun _ : Unit => k) σ (w270753 q U ⊔ pow σ (ρ.K k)) (w270753 q U' ⊔ pow σ (ρ'.K k)) := by
  classical
  rw [w270753, w270753]
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => simpa only [sup_empty, bot_sup_eq] using w114570 k
  | insert j s hj ih =>
    rw [sup_insert, sup_insert, sup_sup_distrib_right, sup_sup_distrib_right (v345744 _ (U' j))]
    refine .sup ?_ ih
    simpa only [w741103, v345744] using (h j).map (Matrix.of fun m _ => q m j)
end w061942

end w357961.v174784.w562864
