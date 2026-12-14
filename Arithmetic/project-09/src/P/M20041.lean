import P.M38695

noncomputable section

namespace w439130.w824234.w287546

open MvPolynomial V.w052580

section Lists

theorem w874790 {R : Type} [Zero R] (T : List ℕ) (x : ℕ → R) {l : ℕ} (h : l < T.length) :
    v918387 T x l = x (T.get ⟨l, h⟩) := by
  simp [v918387, List.getD_eq_getElem?_getD, h]

theorem w808906 {R : Type} [Zero R] (T : List ℕ) (x : ℕ → R) {l : ℕ} (h : T.length ≤ l) :
    v918387 T x l = 0 := by
  simp [v918387, List.getD_eq_getElem?_getD, h]

theorem w757863 {R : Type} [Zero R] (N : ℕ) (x : ℕ → R) (l : ℕ) :
    v918387 (List.range N) x l = if l < N then x l else 0 := by
  split_ifs with h
  · rw [w874790 _ _ (by simpa using h)]
    simp
  · exact w808906 _ _ (by simpa using h)

theorem w164499 {R S : Type} [Zero R] [Zero S] (f : R → S) (hf : f 0 = 0) (T : List ℕ) (x : ℕ → R) :
    f ∘ v918387 T x = v918387 T (f ∘ x) := by
  funext l
  by_cases h : l < T.length
  · simp only [Function.comp_apply, w874790 _ _ h]
  · simp only [Function.comp_apply, w808906 _ _ (not_lt.1 h), hf]

theorem w406568 {R : Type} [Zero R] {N : ℕ} {T : List ℕ} (hT : ∀ i ∈ T, i < N) (x : ℕ → R) :
    v918387 T (v918387 (List.range N) x) = v918387 T x := by
  funext l
  by_cases h : l < T.length
  · rw [w874790 _ _ h, w874790 _ _ h, w757863]
    simp only [hT _ (List.get_mem _ _), ↓reduceIte]
  · rw [w808906 _ _ (not_lt.1 h), w808906 _ _ (not_lt.1 h)]

theorem v715171 {R S : Type} (f : R → S) (a : R) (x : ℕ → R) : f ∘ v189870 a x = v189870 (f a) (f ∘ x) := by
  funext i
  cases i <;> rfl

@[simp] theorem w613001 {R : Type} [CommRing R] (x : ℕ → R) : v107705.val x [] = 0 := rfl

@[simp] theorem w384294 (l : ℕ) : v107705.v187407 l [] = [] := rfl

theorem w510790 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (S : Subalgebra R A) (x : ℕ → A)
    (hx : ∀ i, x i ∈ S) (p : v107705) : p.val x ∈ S := by
  have h := w820787 (S.val : S →+* A) (fun i => ⟨x i, hx i⟩) p
  have e : (S.val : S →+* A) ∘ (fun i => (⟨x i, hx i⟩ : S)) = x := rfl
  rw [e] at h
  rw [← h]
  exact SetLike.coe_mem _

end Lists

variable (c : w838412) (N : ℕ) (T : List ℕ) (η : ℕ → ℂ)

theorem w634062 {j : ℕ} (h : c.2.1.length ≤ j) : c.v724479 N T η j = 0 := by
  simp [w838412.v724479, List.getElem?_eq_none h]

def w397363 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range (c.v724479 N T η))

def v602423 : w397363 c N T η →+* ℂ := (w397363 c N T η).val

theorem w624309 : Function.Injective (v602423 c N T η) := Subtype.val_injective

def w074208 (j : ℕ) : w397363 c N T η := ⟨c.v724479 N T η j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩

@[simp] theorem w605053 (j : ℕ) : v602423 c N T η (w074208 c N T η j) = c.v724479 N T η j := rfl

theorem w217491 : v602423 c N T η ∘ w074208 c N T η = c.v724479 N T η := rfl

def w796404 (i : ℕ) : w397363 c N T η :=
  (c.2.2.2.2.1.getD i ([], [])).1.val (w074208 c N T η) / (c.2.2.2.2.1.getD i ([], [])).2.val (w074208 c N T η)

theorem w228108 (i : ℕ) : v602423 c N T η (w796404 c N T η i) = c.v489398 N T η i := by
  rw [w796404, map_div₀, w820787, w820787, w217491]
  rfl

theorem w473345 {j : ℕ} (h : c.2.1.length ≤ j) : w074208 c N T η j = 0 :=
  Subtype.ext (w634062 c N T η h)

theorem w438671 : IntermediateField.adjoin ℚ (Set.range (w074208 c N T η)) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  rfl

theorem w641317 {M : ℕ} (hM : M + 1 = c.2.1.length) :
    IntermediateField.adjoin ℚ (Set.range fun j : Fin (M + 1) => w074208 c N T η j) = ⊤ := by
  rw [eq_top_iff, ← w438671 c N T η, IntermediateField.adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  by_cases h : j < M + 1
  · exact IntermediateField.subset_adjoin _ _ ⟨⟨j, h⟩, rfl⟩
  · rw [w473345 c N T η (by omega)]
    exact zero_mem _

variable {c N T η} (w573381 : c.v225906 N T η) (hT : ∀ i ∈ T, i < N)

include w573381 in
theorem w684300 {i : ℕ} (hi : i < N) : η i ∈ w397363 c N T η := by
  rcases w573381.2.2.2.2.1 i hi with h | ⟨j, -, h⟩
  · rw [h]
    exact zero_mem _
  · rw [h]
    exact IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩

def w975244 (l : Fin T.length) : w397363 c N T η := ⟨η (T.get l), w684300 w573381 (hT _ (List.get_mem _ _))⟩

def w975862 (l : ℕ) : w397363 c N T η := if h : l < T.length then w975244 w573381 hT ⟨l, h⟩ else 0

theorem w573604 : v602423 c N T η ∘ w975862 w573381 hT = v918387 T η := by
  funext l
  unfold w975862
  by_cases h : l < T.length
  · simp only [Function.comp_apply, h, ↓reduceDIte, w874790 _ _ h]
    rfl
  · simp only [Function.comp_apply, h, ↓reduceDIte, map_zero, w808906 _ _ (not_lt.1 h)]

theorem w850278 (p : v107705) (a : w397363 c N T η) :
    v602423 c N T η (p.val (v189870 a (w975862 w573381 hT))) = p.val (v189870 (v602423 c N T η a) (v918387 T η)) := by
  rw [w820787, v715171, w573604]

theorem w087130 (hg : w597018 T η) : AlgebraicIndependent ℚ (w975244 w573381 hT) :=
  AlgebraicIndependent.of_comp (w397363 c N T η).val hg

theorem w800200 (hL : w173926) (j : ℕ) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range (w975244 w573381 hT))) (w074208 c N T η j) := by
  by_cases hj : j < c.2.1.length
  · obtain ⟨-, hs0, hs1⟩ := w573381.2.2.2.1 j hj
    refine w648905 hL _ (c.2.2.1.getD j []) _ (w975862 w573381 hT) (fun i => ?_) ?_ ?_
    · unfold w975862
      split_ifs
      · exact Algebra.subset_adjoin ⟨_, rfl⟩
      · exact zero_mem _
    · exact w624309 c N T η ((w850278 w573381 hT _ _).trans (hs0.trans (map_zero _).symm))
    · intro h
      apply hs1
      rw [← w605053, ← w850278 w573381 hT, h, map_zero]
  · rw [w473345 c N T η (not_lt.1 hj)]
    exact isAlgebraic_zero

theorem w491253 (hL : w173926) :
    Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range (w975244 w573381 hT))) (w397363 c N T η) := by
  let S := Algebra.adjoin ℚ (Set.range (w975244 w573381 hT))
  let C : IntermediateField ℚ (w397363 c N T η) :=
    { (Subalgebra.algebraicClosure S (w397363 c N T η)).restrictScalars ℚ with
      inv_mem' := fun x hx => (IsAlgebraic.inv_iff (R := S)).2 hx }
  have h : ⊤ ≤ C := by
    rw [← w438671 c N T η, IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact w800200 w573381 hT hL j
  exact ⟨fun x => h trivial⟩

theorem w847446 (hL : w173926) (hg : w597018 T η) : IsTranscendenceBasis ℚ (w975244 w573381 hT) :=
  (w087130 w573381 hT hg).isTranscendenceBasis_iff_isAlgebraic.2 (w491253 w573381 hT hL)

end w439130.w824234.w287546
