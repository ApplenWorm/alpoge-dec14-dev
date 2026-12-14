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
  ⟨(finSuccEquiv n).symm.trans (Fintype.equivFinOfCardEq h).symm⟩

private theorem w718138 (n : ℕ) : ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ S : A.M.Sub ι,
    ∃ X, A.w332342 ι S (fun _ => 0) 0 X 0 := by
  induction n with
  | zero =>
    intro ι _ hι S
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hι
    exact ⟨0, w332342.nil ι S _ _⟩
  | succ n ih =>
    intro ι _ hι S
    obtain ⟨e⟩ := w177701 hι
    obtain ⟨X, hX⟩ := ih (Fin n) (Fintype.card_fin n) (w373349 (w163880 e 0) S)
    have hX' : A.w332342 (Fin n) (w373349 (w163880 e 0) S) (fun j => (fun _ => (0 : ℝ)) (e (some j)))
        (fun j => (0 : ι → ℕ) (e (some j)) + if (0 : Fin n → ℤ) j = 0 then 0 else 1) X 0 := by
      convert hX using 1
      funext j
      simp
    have hs := w332342.step e 0 S (fun _ => (0 : ℝ)) 0 X 0 (fun j hj => absurd rfl hj) hX'
    exact ⟨_, by convert hs using 1; simp⟩

theorem w986273 (α : ℝ) (n : ℕ) : ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ S : A.M.Sub ι,
    ∃ X, A.w332342 ι S (fun _ => α) 0 X (α * w322504.w553964 S) := by
  intro ι _ hι S
  obtain ⟨X, hX⟩ := w718138 (A := A) n ι hι S
  exact ⟨X, by simpa using hX.shift α⟩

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
  ext k x
  rcases x with i | k'
  · obtain ⟨o, rfl⟩ := e.surjective i
    cases o <;> simp [w914155, w163880, w888239, Matrix.mul_apply, Matrix.one_apply]
  · simp [w914155, w163880, w888239, Matrix.mul_apply, Matrix.one_apply]

omit [Fintype κ] in
theorem w847132 (e : Option ι' ≃ ι) (g : Matrix κ ι ℤ) (k : κ) :
    w110606 g k = (if g k (e none) = 0 then 0 else 1) + w110606 (g.submatrix id fun i => e (some i)) k := by
  unfold w110606
  rw [← Equiv.sum_comp e, Fintype.sum_option]
  rfl

theorem w561921 {b : κ → ℝ} {X : ℝ≥0∞} {y : ℝ} (n : ℕ) :
    ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ (g : Matrix κ ι ℤ) (S : A.M.Sub (ι ⊕ κ)) (a : ι → ℝ)
      (c : κ → ℕ), (∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) →
      w322504.w553964 (w373349 (w914155 g) S) = w322504.w553964 S →
      A.w332342 κ (w373349 (w914155 g) S) b (fun k => c k + w110606 g k) X y →
      ∃ X', X + A.w752167 (w914155 g) S ≤ X' ∧ A.w332342 (ι ⊕ κ) S (Sum.elim a b) (Sum.elim 0 c) X' y := by
  classical
  induction n with
  | zero =>
    intro ι _ hι g S a c _ _ h
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hι
    have ht : w914155 g = w223589 ℤ (Equiv.emptySum ι κ).symm.symm := by
      ext k j
      rcases j with i | k'
      · exact isEmptyElim i
      · simp [w914155, w223589, Matrix.one_apply, eq_comm]
    obtain ⟨h0, h1⟩ := w865079 (Equiv.emptySum ι κ).symm ht h
    refine ⟨X, by simp [h0], ?_⟩
    convert h1 using 1
    · funext j
      rcases j with i | k
      · exact isEmptyElim i
      · rfl
    · funext j
      rcases j with i | k
      · exact isEmptyElim i
      · simp [w110606]
  | succ n ih =>
    intro ι _ hι g S a c hab hlg h
    obtain ⟨e⟩ := w177701 hι
    have w102701 : w373349 (w914155 (g.submatrix id fun i => e (some i)))
        (w373349 (w163880 (w888239 e κ) (Sum.elim 0 fun k => -g k (e none))) S) = w373349 (w914155 g) S := by
      rw [w813250, w050019]
    have w399561 := w300050 (w837720 ℚ (w914155 (g.submatrix id fun i => e (some i))))
      (w373349 (w163880 (w888239 e κ) (Sum.elim 0 fun k => -g k (e none))) S)
    have w400025 := w300050 (w837720 ℚ (w163880 (w888239 e κ) (Sum.elim 0 fun k => -g k (e none)))) S
    have w290117 : w322504.w553964 (w373349 (w163880 (w888239 e κ) (Sum.elim 0 fun k => -g k (e none))) S) = w322504.w553964 S := by
      change w322504.w553964 (w373349 _ _) ≤ _ at w399561
      rw [w102701, hlg] at w399561
      exact le_antisymm w400025 w399561
    have w907166 : A.w332342 κ (w373349 (w914155 (g.submatrix id fun i => e (some i)))
        (w373349 (w163880 (w888239 e κ) (Sum.elim 0 fun k => -g k (e none))) S)) b
        (fun k => (c k + if g k (e none) = 0 then 0 else 1) + w110606 (g.submatrix id fun i => e (some i)) k) X y := by
      rw [w102701]
      convert h using 1
      funext k
      rw [w847132 e g k]
      ring
    obtain ⟨X₁, hX₁, h₁⟩ := ih (Fin n) (Fintype.card_fin n) (g.submatrix id fun i => e (some i))
      (w373349 (w163880 (w888239 e κ) (Sum.elim 0 fun k => -g k (e none))) S) (fun i => a (e (some i)))
      (fun k => c k + if g k (e none) = 0 then 0 else 1)
      (fun k i hki => hab k _ hki) (by rw [w102701, hlg, w290117]) w907166
    have w500537 : ∀ j, (Sum.elim (0 : Fin n → ℤ) fun k => -g k (e none)) j ≠ 0 →
        Real.log |((Sum.elim (0 : Fin n → ℤ) fun k => -g k (e none)) j : ℝ)| ≤
          Sum.elim a b (w888239 e κ none) - Sum.elim a b (w888239 e κ (some j)) := by
      rintro (i | k) hj
      · simp at hj
      · have hk : g k (e none) ≠ 0 := by simpa using hj
        simpa [w888239, abs_neg] using hab k (e none) hk
    have hsub : A.w332342 (Fin n ⊕ κ) (w373349 (w163880 (w888239 e κ) (Sum.elim 0 fun k => -g k (e none))) S)
        (fun j => Sum.elim a b (w888239 e κ (some j)))
        (fun j => Sum.elim (0 : ι → ℕ) c (w888239 e κ (some j)) +
          if (Sum.elim (0 : Fin n → ℤ) fun k => -g k (e none)) j = 0 then 0 else 1) X₁ y := by
      convert h₁ using 1
      · funext j
        rcases j with i | k <;> simp [w888239]
      · funext j
        rcases j with i | k <;> simp [w888239]
    have hs := w332342.step (w888239 e κ) _ S (Sum.elim a b) (Sum.elim 0 c) X₁ y w500537 hsub
    refine ⟨A.w752167 (w163880 (w888239 e κ) (Sum.elim 0 fun k => -g k (e none))) S + X₁, ?_, ?_⟩
    · calc X + A.w752167 (w914155 g) S
          = X + A.w752167 (w914155 (g.submatrix id fun i => e (some i)) *
              w163880 (w888239 e κ) (Sum.elim 0 fun k => -g k (e none))) S := by rw [w050019]
        _ ≤ X + (A.w752167 (w914155 (g.submatrix id fun i => e (some i)))
              (w373349 (w163880 (w888239 e κ) (Sum.elim 0 fun k => -g k (e none))) S) +
            A.w752167 (w163880 (w888239 e κ) (Sum.elim 0 fun k => -g k (e none))) S) := by
          gcongr
          exact w854298 _ _ _
        _ ≤ X₁ + A.w752167 (w163880 (w888239 e κ) (Sum.elim 0 fun k => -g k (e none))) S := by
          rw [← add_assoc]
          gcongr
        _ = _ := add_comm _ _
    · convert hs using 1
      rw [w290117]
      simp [w888239]

open Classical in
def w541260 (ι κ μ : Type) : Matrix (ι ⊕ (κ ⊕ μ)) (ι ⊕ μ) ℤ := Matrix.fromBlocks 1 0 0 (w788089 κ μ)

omit [Fintype κ] in
theorem w352538 (x : ι ⊕ μ → A.M.W) : v089970 A.M.W (w837720 ℚ (w541260 ι κ μ)) x =
    Sum.elim (fun i => x (.inl i)) (Sum.elim (fun _ => 0) fun m => x (.inr m)) := by
  classical
  funext j
  rcases j with i | k | m <;>
    simp [w357961.w830422, w541260, w837720, w788089, Fintype.sum_sum_type, Matrix.one_apply]

theorem w774286 [DecidableEq ι] [DecidableEq μ] : (w541260 ι κ μ).transpose * w541260 ι κ μ = 1 := by
  ext a b
  rcases a with i | m <;> rcases b with i' | m' <;>
    simp [Matrix.mul_apply, w541260, w788089, Matrix.one_apply, Fintype.sum_sum_type] <;>
    simp [eq_comm]

theorem w120313 [DecidableEq μ] (g : Matrix κ ι ℤ) :
    w914155 (Matrix.fromRows g (0 : Matrix μ ι ℤ)) * w541260 ι κ μ = Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ) := by
  classical
  ext a b
  rcases a with k | m <;> rcases b with i | m' <;>
    simp [w914155, w541260, w788089, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

theorem w479492 (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    w373349 (w541260 ι κ μ) (w550236 S S') = w550236 S (w550236 (⊥ : A.M.Sub κ) S') := by
  apply w208474
  intro x
  simp only [v501117, w509559, v860310, w352538]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, rfl, h2⟩
  · rintro ⟨h1, h0, h2⟩
    refine ⟨Sum.elim (fun i => x (.inl i)) (fun m => x (.inr (.inr m))), ⟨h1, h2⟩, ?_⟩
    funext j
    rcases j with i | k | m
    · rfl
    · exact (congrFun h0 k).symm
    · rfl

omit [Fintype κ] in
private theorem w458368 [DecidableEq μ] (g : Matrix κ ι ℤ) (z : ι ⊕ μ → A.M.W) :
    v089970 A.M.W (w837720 ℚ (Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ))) z =
      Sum.elim (v089970 A.M.W (w837720 ℚ g) fun i => z (.inl i)) fun m => z (.inr m) := by
  funext j
  rcases j with k | m <;> simp [w357961.w830422, Fintype.sum_sum_type, Matrix.one_apply]

theorem w554318 [DecidableEq μ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    w373349 (Matrix.fromBlocks g 0 0 1) (w550236 S S') = w550236 (w373349 g S) S' := by
  apply w208474
  intro x
  simp only [v501117, w509559, w458368]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨_, h1, rfl⟩, h2⟩
  · rintro ⟨⟨w, hw, hwx⟩, h2⟩
    refine ⟨Sum.elim w (fun m => x (.inr m)), ⟨hw, h2⟩, ?_⟩
    funext j
    rcases j with k | m
    · exact congrFun hwx k
    · rfl

private theorem w536719 {ι κ : Type} [Fintype ι] (e : ι ≃ κ) (x : ι → A.M.W) :
    v089970 A.M.W (w223589 ℚ e) x = fun k => x (e.symm k) := by
  funext k
  rw [w357961.w830422, Finset.sum_eq_single (e.symm k)]
  · simp [w223589]
  · intro i _ hi
    have hk : e i ≠ k := fun h => hi (by rw [← h]; simp)
    simp [w223589, hk]
  · simp

theorem w672240 (S : A.M.Sub ι) (T : A.M.Sub κ) (S' : A.M.Sub μ) :
    v639631 (Equiv.sumAssoc ι κ μ).symm (w550236 S (w550236 T S')) = w550236 (w550236 S T) S' := by
  apply w208474
  intro x
  simp only [v501117, w509559, w536719]
  constructor
  · rintro ⟨z, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨⟨h1, h2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun j => x ((Equiv.sumAssoc ι κ μ).symm j), ⟨h1, h2, h3⟩, ?_⟩
    funext j
    simp

theorem w552221 (g : Matrix κ ι ℤ) :
    ∑ j : κ ⊕ μ, Real.log (1 + w110606 (Matrix.fromRows g (0 : Matrix μ ι ℤ)) j) = w522081 g := by
  simp [w522081, w110606, Fintype.sum_sum_type, Finset.card_filter]
  congr!

theorem v388986 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} {S' : A.M.Sub μ}
    {a : ι → ℝ} {b : κ → ℝ} {a' : μ → ℝ} (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) {X y}
    (h : A.w332342 (κ ⊕ μ) (w550236 (w373349 g S) S') (Sum.elim b a') 0 X y) :
    ∃ X' y', X + A.w752167 g S ≤ X' ∧ y - w522081 g ≤ y' ∧
      A.w332342 ((ι ⊕ κ) ⊕ μ) (w550236 (w550236 S ⊥) S') (Sum.elim (Sum.elim a b) a') 0 X' y' := by
  classical
  have hsplit : (w541260 ι κ μ).transpose * w541260 ι κ μ = 1 := w774286
  have w561214 : Function.Injective (w541260 ι κ μ).mulVec := by
    intro x x' hx
    have := congrArg (w541260 ι κ μ).transpose.mulVec hx
    simpa [Matrix.mulVec_mulVec, hsplit] using this
  have hinj : Function.Injective (Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ)).mulVec := by
    intro x x' hx
    have h1 : g.mulVec (fun i => x (.inl i)) = g.mulVec (fun i => x' (.inl i)) := by
      funext k
      have := congrFun hx (.inl k)
      simpa [Matrix.fromBlocks_mulVec, Function.comp_def] using this
    funext j
    rcases j with i | m
    · exact congrFun (hg h1) i
    · have := congrFun hx (.inr m)
      simpa [Matrix.fromBlocks_mulVec, Function.comp_def] using this
  have hA : w373349 (w914155 (Matrix.fromRows g (0 : Matrix μ ι ℤ))) (w550236 S (w550236 (⊥ : A.M.Sub κ) S')) =
      w373349 (Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ)) (w550236 S S') := by
    rw [← w479492, w813250, w120313]
  have hlg : w322504.w553964 (w373349 (w914155 (Matrix.fromRows g (0 : Matrix μ ι ℤ))) (w550236 S (w550236 (⊥ : A.M.Sub κ) S'))) =
      w322504.w553964 (w550236 S (w550236 (⊥ : A.M.Sub κ) S')) := by
    rw [hA, w614731 hinj, ← w479492, w614731 w561214]
  have hfb : A.w752167 (Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ)) (w550236 S S') = A.w752167 g S := by
    unfold v746865.w752167
    congr 1
    funext ℓ
    rw [w370578, w299091 ℓ (s := 1) (Matrix.one_mul (1 : Matrix μ μ ℤ)), add_zero]
  have w240723 : A.w752167 g S ≤
      A.w752167 (w914155 (Matrix.fromRows g (0 : Matrix μ ι ℤ))) (w550236 S (w550236 (⊥ : A.M.Sub κ) S')) := by
    rw [← hfb, ← w120313, ← w479492]
    exact (w854298 _ _ _).trans_eq (by rw [w107105 hsplit, add_zero])
  obtain ⟨y₁, hy₁, h₁⟩ := h.v655071 (w110606 (Matrix.fromRows g (0 : Matrix μ ι ℤ)))
  have hab' : ∀ j i, Matrix.fromRows g (0 : Matrix μ ι ℤ) j i ≠ 0 →
      Real.log |((Matrix.fromRows g (0 : Matrix μ ι ℤ) j i : ℤ) : ℝ)| ≤ a i - Sum.elim b a' j := by
    rintro (k | m) i hki
    · simpa using hab k i (by simpa using hki)
    · simp at hki
  obtain ⟨X', hX', w907166⟩ := w561921 (b := Sum.elim b a') (X := X) (y := y₁) (Fintype.card ι) ι rfl
    (Matrix.fromRows g (0 : Matrix μ ι ℤ)) (w550236 S (w550236 (⊥ : A.M.Sub κ) S')) a 0 hab' hlg
    (by rw [hA, w554318]; exact h₁)
  have hp := w907166.v639631 (Equiv.sumAssoc ι κ μ).symm
  rw [w672240] at hp
  refine ⟨X', y₁, (add_le_add le_rfl w240723).trans hX', ?_, ?_⟩
  · rw [← w552221 g (μ := μ)]
    exact hy₁
  · convert hp using 1
    · funext j
      rcases j with (i | k) | m <;> rfl
    · funext j
      rcases j with (i | k) | m <;> rfl

end w959719
end w357961
