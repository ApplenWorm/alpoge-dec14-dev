module

public import P.M05666

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
namespace w959719
open v746865
variable {A : v746865} {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

theorem w177701 {n : ℕ} (h : Fintype.card ι = n + 1) : Nonempty (Option (Fin n) ≃ ι) :=
  ⟨Fintype.equivOfCardEq (by rw [Fintype.card_option, Fintype.card_fin, h])⟩

theorem w986273 (α : ℝ) (n : ℕ) : ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ S : A.M.Sub ι,
    ∃ X, A.w332342 ι S (fun _ => α) 0 X (α * w322504.w553964 S) := by
  induction n with
  | zero =>
    intro ι _ hι S
    have := Fintype.card_eq_zero_iff.1 hι
    refine ⟨0, ?_⟩
    rw [w863124 S, w322504.w629957, mul_zero]
    exact w332342.nil ι _ _ _
  | succ n ih =>
    intro ι _ hι S
    obtain ⟨e⟩ := w177701 hι
    obtain ⟨X, hX⟩ := ih (Fin n) (Fintype.card_fin n) (w373349 (w163880 e 0) S)
    have w424931 := w332342.step e 0 S (fun _ => α) 0 X _ (fun j hj => absurd rfl hj) hX
    refine ⟨A.w752167 (w163880 e 0) S + X, ?_⟩
    convert w424931 using 1
    simp
    ring

def w110606 (g : Matrix κ ι ℤ) (k : κ) : ℕ := ∑ i, if g k i = 0 then 0 else 1

open Classical in
def w914155 {ι κ : Type} (g : Matrix κ ι ℤ) : Matrix κ (ι ⊕ κ) ℤ := Matrix.fromCols g (1 : Matrix κ κ ℤ)

def w888239 {ι ι' : Type} (e : Option ι' ≃ ι) (κ : Type) : Option (ι' ⊕ κ) ≃ ι ⊕ κ where
  toFun o := o.elim (.inl (e none)) (Sum.map (fun i => e (some i)) id)
  invFun := Sum.elim (fun i => (e.symm i).map .inl) fun k => some (.inr k)
  left_inv o := by rcases o with _ | i | k <;> simp
  right_inv j := by
    rcases j with i | k
    · obtain ⟨o, rfl⟩ := e.surjective i
      cases o <;> simp
    · simp

omit [Fintype ι] in
theorem w050019 (e : Option ι' ≃ ι) (g : Matrix κ ι ℤ) :
    w914155 (g.submatrix id fun i => e (some i)) *
      w163880 (w888239 e κ) (Sum.elim 0 fun k => -g k (e none)) = w914155 g := by
  classical
  ext k j
  rcases j with i | k'
  · obtain ⟨o, rfl⟩ := e.surjective i
    cases o <;> simp [Matrix.mul_apply, w914155, w163880, w888239, Matrix.one_apply]
  · simp [Matrix.mul_apply, w914155, w163880, w888239, Matrix.one_apply]

omit [Fintype κ] in
theorem w847132 (e : Option ι' ≃ ι) (g : Matrix κ ι ℤ) (k : κ) :
    w110606 g k = (if g k (e none) = 0 then 0 else 1) + w110606 (g.submatrix id fun i => e (some i)) k := by
  rw [w110606, ← e.sum_comp, Fintype.sum_option]
  rfl

theorem w561921 {b : κ → ℝ} {X : ℝ≥0∞} {y : ℝ} (n : ℕ) :
    ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ (g : Matrix κ ι ℤ) (S : A.M.Sub (ι ⊕ κ)) (a : ι → ℝ)
      (c : κ → ℕ), (∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) →
      w322504.w553964 (w373349 (w914155 g) S) = w322504.w553964 S →
      A.w332342 κ (w373349 (w914155 g) S) b (fun k => c k + w110606 g k) X y →
      ∃ X', X + A.w752167 (w914155 g) S ≤ X' ∧ A.w332342 (ι ⊕ κ) S (Sum.elim a b) (Sum.elim 0 c) X' y := by
  induction n with
  | zero =>
    intro ι _ hι g S a c _ _ h
    have := Fintype.card_eq_zero_iff.1 hι
    have ht : w914155 g = w223589 ℤ (Equiv.emptySum ι κ).symm.symm := by
      ext k j
      rcases j with i | k'
      · exact isEmptyElim i
      · by_cases hk : k = k' <;> simp [w914155, w223589, hk, eq_comm]
    obtain ⟨h0, w907166⟩ := w865079 (Equiv.emptySum ι κ).symm ht h
    refine ⟨X, by simp [h0], ?_⟩
    convert w907166 using 1 <;> funext j <;> rcases j with i | k
    exacts [isEmptyElim i, rfl, isEmptyElim i, by simp [w110606]]
  | succ n ih =>
    intro ι _ hι g S a c hab hlg h
    obtain ⟨e⟩ := w177701 hι
    set p := w163880 (w888239 e κ) (Sum.elim 0 fun k => -g k (e none)) with hp
    set g' := g.submatrix id fun i => e (some i) with hg'
    have hmul : w914155 g' * p = w914155 g := w050019 e g
    have w102701 : w373349 (w914155 g') (w373349 p S) = w373349 (w914155 g) S := by rw [w813250, hmul]
    have w531659 : w322504.w553964 (w373349 p S) = w322504.w553964 S := by
      refine le_antisymm (w300050 _ S) ?_
      rw [← hlg, ← w102701]
      exact w300050 _ _
    obtain ⟨X₁, hX, w907166⟩ := ih (Fin n) (Fintype.card_fin n) g' (w373349 p S) (fun i => a (e (some i)))
      (fun k => c k + if g k (e none) = 0 then 0 else 1) (fun k i => hab k _) (by rw [w102701, hlg, w531659])
      (by
        rw [w102701]
        convert h using 2 with k
        rw [w847132 e g k, add_assoc])
    have w424931 := w332342.step (w888239 e κ) (Sum.elim 0 fun k => -g k (e none)) S (Sum.elim a b)
      (Sum.elim 0 c) X₁ y
      (by rintro (i | k) hj
          · exact absurd rfl hj
          · simpa [w888239] using hab k (e none) (by simpa using hj))
      (by convert w907166 using 1 <;> funext j <;> cases j <;> simp [w888239])
    refine ⟨A.w752167 p S + X₁, ?_, ?_⟩
    · calc X + A.w752167 (w914155 g) S
          ≤ X + (A.w752167 (w914155 g') (w373349 p S) + A.w752167 p S) := by
            rw [← hmul]
            exact add_le_add_right (w854298 _ _ S) _
        _ = A.w752167 p S + (X + A.w752167 (w914155 g') (w373349 p S)) := by ring
        _ ≤ _ := add_le_add_right hX _
    · rw [← hp, w531659] at w424931
      simpa [w888239] using w424931

open Classical in
def w541260 (ι κ μ : Type) : Matrix (ι ⊕ (κ ⊕ μ)) (ι ⊕ μ) ℤ := Matrix.fromBlocks 1 0 0 (w788089 κ μ)

omit [Fintype κ] in
theorem w352538 (x : ι ⊕ μ → A.M.W) : v089970 A.M.W (w837720 ℚ (w541260 ι κ μ)) x =
    Sum.elim (fun i => x (.inl i)) (Sum.elim (fun _ => 0) fun m => x (.inr m)) := by
  classical
  funext j
  rcases j with i | k | m <;> simp [w830422, w541260, w788089, Matrix.one_apply]

theorem w774286 [DecidableEq ι] [DecidableEq μ] : (w541260 ι κ μ).transpose * w541260 ι κ μ = 1 := by
  classical
  ext j j'
  rcases j with i | m <;> rcases j' with i' | m' <;>
    simp [Matrix.mul_apply, w541260, w788089, Matrix.one_apply, eq_comm]

theorem w120313 [DecidableEq μ] (g : Matrix κ ι ℤ) :
    w914155 (Matrix.fromRows g (0 : Matrix μ ι ℤ)) * w541260 ι κ μ = Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ) := by
  classical
  ext j j'
  rcases j with k | m <;> rcases j' with i' | m' <;>
    simp [Matrix.mul_apply, w914155, w541260, w788089, Matrix.one_apply, eq_comm]

theorem w479492 (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    w373349 (w541260 ι κ μ) (w550236 S S') = w550236 S (w550236 (⊥ : A.M.Sub κ) S') := by
  refine w208474 fun z => ?_
  simp only [v501117, w509559, v860310, w352538]
  constructor
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨hx, rfl, hx'⟩
  · rintro ⟨hz, h0, hz'⟩
    refine ⟨Sum.elim (fun i => z (.inl i)) fun m => z (.inr (.inr m)), ⟨hz, hz'⟩, funext fun j => ?_⟩
    rcases j with i | k | m
    exacts [rfl, (congrFun h0 k).symm, rfl]

theorem w554318 [DecidableEq μ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    w373349 (Matrix.fromBlocks g 0 0 1) (w550236 S S') = w550236 (w373349 g S) S' := by
  have hact : ∀ x : ι ⊕ μ → A.M.W, v089970 A.M.W (w837720 ℚ (Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ))) x =
      Sum.elim (v089970 A.M.W (w837720 ℚ g) fun i => x (.inl i)) fun m => x (.inr m) := by
    intro x
    funext j
    cases j <;> simp [w830422, Matrix.one_apply]
  refine w208474 fun z => ?_
  simp only [v501117, w509559, hact]
  constructor
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨⟨_, hx, rfl⟩, hx'⟩
  · rintro ⟨⟨x, hx, e⟩, hz'⟩
    refine ⟨Sum.elim x fun m => z (.inr m), ⟨hx, hz'⟩, funext fun j => ?_⟩
    rcases j with k | m
    exacts [congrFun e k, rfl]

theorem w672240 (S : A.M.Sub ι) (T : A.M.Sub κ) (S' : A.M.Sub μ) :
    v639631 (Equiv.sumAssoc ι κ μ).symm (w550236 S (w550236 T S')) = w550236 (w550236 S T) S' := by
  have hact : ∀ x : ι ⊕ (κ ⊕ μ) → A.M.W, v089970 A.M.W (w223589 ℚ (Equiv.sumAssoc ι κ μ).symm) x =
      fun j => x (Equiv.sumAssoc ι κ μ j) := by
    classical
    intro x
    funext j
    simp only [w830422, w223589, Equiv.symm_apply_eq, ite_smul, one_smul, zero_smul]
    simp
  refine w208474 fun z => ?_
  simp only [v501117, w509559, hact]
  constructor
  · rintro ⟨x, ⟨h₁, h₂, h₃⟩, rfl⟩
    exact ⟨⟨h₁, h₂⟩, h₃⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    exact ⟨fun j => z ((Equiv.sumAssoc ι κ μ).symm j), ⟨h₁, h₂, h₃⟩, funext fun j => by simp⟩

theorem w552221 (g : Matrix κ ι ℤ) :
    ∑ j : κ ⊕ μ, Real.log (1 + w110606 (Matrix.fromRows g (0 : Matrix μ ι ℤ)) j) = w522081 g := by
  simp [w522081, w110606, Fintype.sum_sum_type, Finset.card_filter, ite_not]
  congr!

theorem v388986 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} {S' : A.M.Sub μ}
    {a : ι → ℝ} {b : κ → ℝ} {a' : μ → ℝ} (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) {X y}
    (h : A.w332342 (κ ⊕ μ) (w550236 (w373349 g S) S') (Sum.elim b a') 0 X y) :
    ∃ X' y', X + A.w752167 g S ≤ X' ∧ y - w522081 g ≤ y' ∧
      A.w332342 ((ι ⊕ κ) ⊕ μ) (w550236 (w550236 S ⊥) S') (Sum.elim (Sum.elim a b) a') 0 X' y' := by
  classical
  set t : Matrix (κ ⊕ μ) (ι ⊕ (κ ⊕ μ)) ℤ := w914155 (Matrix.fromRows g 0) with ht
  have hnew : w373349 t (w550236 S (w550236 ⊥ S')) = w550236 (w373349 g S) S' := by
    rw [← w479492, w813250, w120313, w554318]
  have hlg : w322504.w553964 (w373349 t (w550236 S (w550236 ⊥ S'))) = w322504.w553964 (w550236 S (w550236 (⊥ : A.M.Sub κ) S')) := by
    rw [hnew, w322504.w008455, w322504.w008455, w322504.w008455, w322504.w629957, zero_add, w614731 hg]
  have w240723 : A.w752167 g S ≤ A.w752167 t (w550236 S (w550236 ⊥ S')) := by
    calc A.w752167 g S = A.w752167 (t * w541260 ι κ μ) (w550236 S S') := by
          simp [ht, w120313, w752167, w370578, w299091 _ (Matrix.one_mul 1)]
      _ ≤ _ := w854298 _ _ _
      _ = _ := by rw [w107105 w774286, add_zero, w479492]
  obtain ⟨y', hy, w725415⟩ := h.v655071 (w110606 (Matrix.fromRows g 0))
  rw [w552221] at hy
  rw [← hnew] at w725415
  obtain ⟨X', hX, w907166⟩ := w561921 _ ι rfl (Matrix.fromRows g 0) _ a 0
    (by rintro (k | m) i hi
        exacts [hab k i hi, absurd rfl hi]) hlg w725415
  refine ⟨X', y', (add_le_add_right w240723 _).trans hX, hy, ?_⟩
  have := w907166.v639631 (Equiv.sumAssoc ι κ μ).symm
  rw [w672240] at this
  convert this using 1 <;> funext j <;> rcases j with (i | k) | m <;> rfl

end w959719
end w357961
