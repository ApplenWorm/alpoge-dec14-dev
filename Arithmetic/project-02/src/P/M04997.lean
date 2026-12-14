import P.M53953
import P.M13607

noncomputable section

namespace w439130.v917244.w831621

open w351061 Matrix w439130.V w439130.V.w618655 w439130.V.w564828 w439130.V.w214750 w439130.v262029.w374723

variable {X : w289150} (A : w571033 X)

def v761929 (X : w289150) (k : Fin X.m) (f : X.K) (I : Fin X.s → X.K) : Fin (X.m + X.s) → X.K :=
  Fin.append (Function.update (X.c ∘ X.j) k f) I

@[simp] theorem w217708 (k : Fin X.m) (f : X.K) (I : Fin X.s → X.K) :
    v761929 X k f I (Fin.castAdd X.s k) = f := by
  simp [v761929]

theorem w707867 {k i : Fin X.m} (h : i ≠ k) (f : X.K) (I : Fin X.s → X.K) :
    v761929 X k f I (Fin.castAdd X.s i) = X.c (X.j i) := by
  simp [v761929, h]

@[simp] theorem w155348 (k : Fin X.m) (f : X.K) (I : Fin X.s → X.K) (b : Fin X.s) :
    v761929 X k f I (Fin.natAdd X.m b) = I b := by
  simp [v761929]

theorem w632689 (r : Fin (X.m + X.s)) (i : Fin X.m) :
    A.w107538 r (X.c (X.j i)) = if r = Fin.castAdd X.s i then 1 else 0 := by
  simpa [v724479, w289150.y] using A.dual r (Fin.castAdd X.s i)

theorem w499509 (r : Fin (X.m + X.s)) (i : Fin X.m ⊕ Fin X.s) :
    A.w107538 r (X.y i) = if r = finSumFinEquiv i then 1 else 0 := by
  simpa [v724479] using A.dual r (finSumFinEquiv i)

include A in
theorem w165235 (a : Fin X.s) (i : Fin X.m) : X.D a (X.c (X.j i)) = 0 := by
  rw [← A.vertical a, w632689, if_neg]
  intro h
  have hi := i.isLt
  have h' := congrArg Fin.val h
  simp only [Fin.coe_natAdd, Fin.coe_castAdd] at h'
  omega

def w073278 (u : Fin (X.m + X.s) → X.K) : Matrix (Fin (X.m + X.s)) (Fin (X.m + X.s)) ℚ :=
  Matrix.of fun r i => X.z.val (A.w107538 r (u i) / u i)

def w759531 (X : w289150) (I : Fin X.s → X.K) : Matrix (Fin X.s) (Fin X.s) ℚ := Matrix.of fun a b => X.row X.D (I b) a

theorem w135321 {u : Fin (X.m + X.s) → X.K} (hu : ∀ r i, A.w107538 r (u i) / u i ∈ X.z.A) :
    X.z.val (w693344 (⇑A.w107538) u) = (w073278 A u).det := by
  unfold w693344
  rw [w374404.w722807 X.z (Matrix.of fun r i => A.w107538 r (u i) / u i) fun r i => hu r i]
  rfl

theorem w568965 {I : Fin X.s → X.K} (hI : ∀ a b, X.D a (I b) / I b ∈ X.z.A) :
    X.z.val (w693344 X.D I) = (w759531 X I).det := by
  unfold w693344
  rw [w374404.w722807 X.z (Matrix.of fun a b => X.D a (I b) / I b) fun a b => hI a b]
  rfl

theorem w477326 (hS : v516805) (k : Fin X.m) (f : X.K) (I : Fin X.s → X.K) (c : Fin X.s → ℚ)
    (hc : ∀ b, X.row A.w107538 (I b) (Fin.castAdd X.s k) + ∑ a, c a * X.row X.D (I b) a = 0) :
    (w073278 A (v761929 X k f I)).det = (∏ i ∈ Finset.univ.erase k, X.z.val (X.c (X.j i))⁻¹) * (w759531 X I).det *
      (X.row A.w107538 f (Fin.castAdd X.s k) + ∑ a, c a * X.row X.D f a) := by
  have h1 : ∀ i ≠ k, ∀ r, w073278 A (v761929 X k f I) r (Fin.castAdd X.s i) =
      if r = Fin.castAdd X.s i then X.z.val (X.c (X.j i))⁻¹ else 0 := by
    intro i hi r
    simp only [w073278, Matrix.of_apply, w707867 hi, w632689]
    split_ifs <;> simp [w374404.v767216]
  have h2 : ∀ b, w073278 A (v761929 X k f I) (Fin.castAdd X.s k) (Fin.natAdd X.m b) +
      ∑ a, c a * w073278 A (v761929 X k f I) (Fin.natAdd X.m a) (Fin.natAdd X.m b) = 0 := by
    intro b
    simpa [w073278, w289150.row, A.vertical] using hc b
  have hsub : (w073278 A (v761929 X k f I)).submatrix (Fin.natAdd X.m) (Fin.natAdd X.m) = w759531 X I := by
    ext a b
    simp [w073278, w759531, w289150.row, A.vertical]
  rw [hS ℚ X.m X.s k _ _ c h1 h2, hsub]
  congr 1
  simp [w073278, w289150.row, A.vertical]

include A in
theorem w147000 (v : Fin X.s → X.K) (b : Fin X.s) (i : Fin X.m) (w573381 : v b = X.c (X.j i)) :
    w693344 X.D v = 0 := by
  unfold w693344
  exact Matrix.det_eq_zero_of_column_eq_zero b fun a => by simp [w573381, w165235 A]

theorem w254493 (hT : ∀ b, X.T b ≠ 0) : w693344 X.D X.T ≠ 0 := by
  have h : (Matrix.of fun a b => X.D a (X.T b) / X.T b) = Matrix.diagonal fun b => (X.T b)⁻¹ := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [X.dual]
    · simp [X.dual, hab]
  unfold w693344
  rw [h, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun b _ => inv_ne_zero (hT b)

end w439130.v917244.w831621
